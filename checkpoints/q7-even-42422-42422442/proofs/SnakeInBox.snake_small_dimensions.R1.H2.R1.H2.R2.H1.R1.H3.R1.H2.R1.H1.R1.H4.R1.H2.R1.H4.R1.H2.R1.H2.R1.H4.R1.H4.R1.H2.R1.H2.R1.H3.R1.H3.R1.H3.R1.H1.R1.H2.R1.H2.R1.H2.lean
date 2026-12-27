import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 1107963581578018830) (lf 57349)) (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 117659287601196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925315) (lf 1130485979371716622) (lf 1925315) (lf 1925315))) (node (node (lf 11342520455) (lf 3506497) (lf 9002893895968383074326) (lf 11342520455)) (node (lf 103915728511141) (lf 864783497901375516) (lf 103915728511141) (lf 103915728511141)) (node (lf 127557309112456) (lf 9298023803242437673012) (lf 127557309112456) (lf 127557309112456)) (node (lf 1117020815994978472) (lf 1130500274633703462) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5436219401) (lf 3473791) (lf 9002947953457562779696) (lf 5436219401)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 1130537662458789992) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 237595) (lf 136350717468792) (lf 237595) (lf 237595)) (node (lf 499755) (lf 12215189558) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 8121032761) (lf 6493929530858903093260) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335435) (lf 3440925) (lf 6493992585651732906004) (lf 1335435)) (node (lf 6715398561535624495238) (lf 13423108168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940561512800755716) (lf 8264961095818015064110) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 1044920335231418382) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3539277) (lf 8781442902787499622436) (lf 1155085)) (node (lf 26941189316623) (lf 8264952078723155656732) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 136351522422836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 96767425577008) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 918841536836894748) (lf 1108015258624950328) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9150449838557864919070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9150539933640156676168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 8559919828922833928200) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 1144026466813460556) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 738675560167014408) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 7674638245168773726220) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9002803822876323872788) (lf 9463472261)) (node (lf 1044931881915957412) (lf 963886881576763476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1468229559387799624) (lf 109962840309806) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 7047274535) (lf 882790749048438804) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3539291) (lf 9003056033251550101540) (lf 918828891447050372)) (node (lf 131403519221927) (lf 109961632350236) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 107762541953080) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295408773) (lf 900809546275553310) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930791) (lf 7896161313535881281566) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272597) (lf 9150593979034708475980) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672215) (lf 792708304966385672) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15100797085) (lf 13087653934) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 1135043456814514296) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 1098963530357309448) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388959) (lf 7674512145478718750734) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 8781388851895389683734) (lf 1543626759)) (node (lf 26941055131685) (lf 1144037463741677664) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416069) (lf 9150548926545760272430) (lf 5436416069) (lf 5436416069)) (node (lf 1621353597059760200) (lf 1130531059885998102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 3342703) (lf 9002893904764476096550) (lf 96217938911367)) (node (lf 35737416622125) (lf 9298275991627431346204) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 112163071557696) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1071964473856475204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 98967322124340) (lf 10671546503) (lf 10671546503)) (node (lf 855784546461073558) (lf 918828893258481708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 117661971955796) (lf 761931) (lf 761931)) (node (lf 9372063017957162926262) (lf 9076680864566774104072) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 918834390481076278) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7896071249239915102252) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 137998104985612) (lf 843877) (lf 843877)) (node (lf 8120967233) (lf 8781388847497343172622) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 8707800029585975410702) (lf 286739)) (node (lf 10846928735012479320070) (lf 1116999922857476160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575601) (lf 138550008840236) (lf 12953575601) (lf 12953575601)) (node (lf 1597603) (lf 747682759824424974) (lf 1597603) (lf 1597603))) (node (node (lf 13490004101) (lf 3260741) (lf 9076861016248450646038) (lf 13490004101)) (node (lf 130304007577741) (lf 1116985077034582044) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 8265060178308352278580) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1130511269750145062) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023082331226120) (lf 734173611149213724) (lf 936856480001851448) (lf 1225023082331226120)) (node (lf 8929043885775664726162) (lf 9297942726354516951070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933397) (lf 139650862661696) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028053) (lf 1099008061853302892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1135012670488936512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 137997836312584) (lf 6510321749) (lf 6510321749)) (node (lf 136905708437736) (lf 9076473701182937939980) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 8560027921910960783380) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 112163272900684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 9371765740242601426990) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1071941932995690510) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167620109) (lf 3539279) (lf 936838887815708708) (lf 5167620109)) (node (lf 61026049810471) (lf 7896026204447548293148) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 9372062981116543303732) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1130511270421233712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 10940022812) (lf 9003074065242245660740) (lf 46732801187861)) (node (lf 134702322573461) (lf 109961766567966) (lf 134702322573461) (lf 134702322573461)) (node (lf 712787) (lf 136352864600136) (lf 712787) (lf 712787)) (node (lf 69827109511223) (lf 639585917635510280) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551816850382935736334) (lf 1135001675037114412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 14228455508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130500272620437512) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 936825693676175372) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 8560172037099036901396) (lf 10000375941)) (node (lf 1044931881915941000) (lf 14228676692) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1468229559387799558) (lf 112161863598126) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7986798631) (lf 1062934734143586324) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3195235) (lf 9076861023945032040484) (lf 1171471)) (node (lf 131403384971431) (lf 112160655638556) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 1116992771199713334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 138004279394360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 89620801503262) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 117658348077086) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 9298276018015710412876) (lf 8120967255) (lf 8120967255)) (node (lf 136905775308983) (lf 9002803816279254106120) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1581213) (lf 1144009973803499566) (lf 1581213) (lf 1581213)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 698136016963354636) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 6493929531958414721038) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 188423) (lf 3211577) (lf 7231871356900223533078) (lf 188423)) (node (lf 59926672416805) (lf 16913031292) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 9298167915131978907694) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 1130538756467507222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95668115988618) (lf 3277173) (lf 9003056034351061729318) (lf 95668115988618)) (node (lf 97318524526761) (lf 11275583518) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 1008911876090347584) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 1130538759554515012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 112161461657676) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220062870) (lf 864786797241565230) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 138552693194836) (lf 1827037) (lf 1827037)) (node (lf 991351) (lf 9003056017858387312648) (lf 991351) (lf 991351))) (node (node (lf 10773348927599370608674) (lf 1008906383028650038) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 900814488709169196) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130517865075179532) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 7674593210272011567118) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9076861011850404134926) (lf 1204357)) (node (lf 100617059377319) (lf 109962102161480) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 810743595673223214) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130500273023090702) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3211591) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 94568469331996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1008905279020580916) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1130531060959739942) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 1098986069003108408) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 9150395795362336374814) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 7896125307828606435400) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 1108015258960576620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478020865789331144716) (lf 900814494413422636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 963880282695057480) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 698134917183275016) (lf 6241820749) (lf 6241820749)) (node (lf 16712106216) (lf 7674584201973245181964) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 747678905762365460) (lf 2483101701)) (node (lf 97318121824393) (lf 13691543628) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 8265006131814288850990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1130485979774369812) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3277145) (lf 7674728330355460833316) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1130531061630828592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537312403) (lf 92369916772382) (lf 9076861048134287851600) (lf 10537312403)) (node (lf 846776247694688404) (lf 9371864810638310735902) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667543) (lf 13690847308) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 8781289765007005958152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572064459407374) (lf 864786796906020910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 1117010366607327318) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 7674728317161321299980) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 9076861015148939018260) (lf 13221666949)) (node (lf 7181033515) (lf 14362632278) (lf 7181033515) (lf 7181033515)) (node (lf 7047028805) (lf 11677581358) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 1130538756333289492) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239495) (lf 3260777) (lf 8707655927592038826022) (lf 3154239495)) (node (lf 131404458745999) (lf 116558702215196) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 9150593966940080570422) (lf 7449862223) (lf 7449862223)) (node (lf 139654017663150) (lf 138005084799032) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10256632915856606773254) (lf 10940039198) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855638) (lf 9371954882630858309662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868937) (lf 1008923970718318670) (lf 8120868937) (lf 8120868937)) (node (lf 140204310323415) (lf 1071931485487300616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 98966985883700) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 698140415009931276) (lf 17114587295) (lf 17114587295)) (node (lf 8523849825) (lf 8559964868217642598414) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8560081966206000955414) (lf 11208302727)) (node (lf 90673421184014633310388236) (lf 1144050655733727352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028745) (lf 139649654702126) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 90170355810340) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288457229) (lf 3449251) (lf 936845484885475376) (lf 3288457229)) (node (lf 97318457409704) (lf 8264916051025648255006) (lf 97318457409704) (lf 97318457409704)) (node (lf 123159329734856) (lf 7896161332227578953792) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 1130533262801600592) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 116559507521571) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023607) (lf 900818892795478068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 136353804124246) (lf 1810587) (lf 1810587)) (node (lf 8121147449) (lf 639588116658765836) (lf 8121147449) (lf 8121147449))) (node (node (lf 95119098552453) (lf 1116999922186387510) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 918828887218683948) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1130533258238197772) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7674638246268285353998) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 7231799298206673846292) (lf 1204359)) (node (lf 127005875314855) (lf 963880282359513160) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 7379517380278345973806) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 882790748645785614) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3342663) (lf 7231916400593078714404) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7895990175650529263644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9150539922645040398388) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130534359494672422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 1071971067906097208) (lf 12013723795)) (node (lf 64325255864341) (lf 9371765731446508404766) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1135017065582280776) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 5239505895649074839560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312397) (lf 94568939372588) (lf 10537312397) (lf 10537312397)) (node (lf 1564827) (lf 954875282463555660) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 698139315229851656) (lf 6241755165) (lf 6241755165)) (node (lf 1007731) (lf 6494001588452941152268) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 7231916391796985692180) (lf 4630618117)) (node (lf 128104984289445) (lf 117658683621454) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 9371810776238875213870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 792718756500865044) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3391835) (lf 8707800041680603316260) (lf 112711552835717)) (node (lf 97318524510375) (lf 9298023790048298139676) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 9298059833138968330294) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 783715955963707422) (lf 9076897093423981297774) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 10603839518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 116561923440716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672243) (lf 6124994647185017716744) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 105014031999119) (lf 107214061289518) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 1144037461929738336) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1062934733338279944) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 9076861010750892507148) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 7231862349700968775702) (lf 1006706695)) (node (lf 11745452171) (lf 1117015865977405536) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 8265096203806836424750) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365787996326) (lf 1130500273559961622) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5301985295) (lf 3244397) (lf 1044926379994841126) (lf 5301985295)) (node (lf 8781505959783715651726) (lf 9371954881531346681884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 109964048269376) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546408279781031942) (lf 1144003926154002462) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968418967) (lf 783720904437121068) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549304248285167688) (lf 16643981390) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363734) (lf 8560172030501967134728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 819749695416352812) (lf 4362592311) (lf 4362592311)) (node (lf 794705) (lf 1130494775330652172) (lf 794705) (lf 794705)) (node (lf 8523620417) (lf 738668407972724750) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 747680011046158471) (lf 3375425) (lf 1044917583901818902) (lf 747680011046158471)) (node (lf 97318390292621) (lf 86871887822876) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 7822284277342989189172) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 1044925283906158628) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5436219407) (lf 3416479) (lf 1107982273275691056) (lf 5436219407)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8265105220901695832128) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 1062977065811017832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237129) (lf 117660831776854) (lf 1237129) (lf 1237129)) (node (lf 1405189058732695606) (lf 864791195288076342) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826971) (lf 136354475212896) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 666609714423037964) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 9150503889449974857772) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1130538755796418572) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 882783596854050830) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 7674728318260832927758) (lf 90117)) (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 738668406630473742) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3547567) (lf 9076680872263355498518) (lf 13490004103)) (node (lf 97318390243469) (lf 918826693429919772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 109963242962996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 91269867438118) (lf 1925227) (lf 1925227))) (node (node (lf 1225005487863463944) (lf 3506559) (lf 9076734929752535203888) (lf 1225005487863463944)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 9371954901322555981888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1130538761970434152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 138549740724348) (lf 253979) (lf 253979)) (node (lf 516147) (lf 918839888374759488) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 138555109113976) (lf 1663131) (lf 1663131)) (node (lf 991289) (lf 7674521151578461880332) (lf 991289) (lf 991289)))) (node (node (node (lf 1597579) (lf 3473693) (lf 738671706507608084) (lf 1597579)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940565910847266820) (lf 100067235512366) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946263563) (lf 3359055) (lf 9002803831672416895012) (lf 1946263563)) (node (lf 61026184060967) (lf 98966515908636) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 138550545711156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 96765278093360) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 89620667285532) (lf 8560226106682844512324) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 9371810767442782191646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040562678857908) (lf 5534662808028219293704) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572181645) (lf 11544059948) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 117659019165774) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 747682759421771784) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 882786895388934164) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 1008922875703066708) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762757857286) (lf 9298059828740921819182) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 909415) (lf 1130511268542185492) (lf 909415) (lf 909415))) (node (node (lf 918828892453707914) (lf 3318163) (lf 9076843009546522525732) (lf 918828892453707914)) (node (lf 105015240155279) (lf 9298059818845317169180) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 954863182198456374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 138001863180344) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295670933) (lf 900827138461597726) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930775) (lf 116558836432926) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167561) (lf 136353133035596) (lf 5839167561) (lf 5839167561)) (node (lf 140204444672183) (lf 7231916385199915925512) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581215) (lf 1116988376039227438) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 1144050656069271672) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1130537656016338952) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388927) (lf 8559955861018387841038) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 9002749780780306956310) (lf 2617368583)) (node (lf 26941055131661) (lf 16644333688) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 9298122879135705120814) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 1062934734277804054) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 783713206178758790) (lf 3482023) (lf 8707800042780114944038) (lf 783713206178758790)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9371864829330008408128) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 100066833752118) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 954857690277511212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 9150548947436481200212) (lf 1007709) (lf 1007709)) (node (lf 9372058511608756486326) (lf 8560226073697495678984) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078338053) (lf 100066497511478) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 882790748511567884) (lf 876645) (lf 876645)) (node (lf 1729451534196670528) (lf 9002749776382260445198) (lf 1729451534196670528) (lf 1729451534196670528))))) (node (node (node (node (lf 9518673074317735018500) (lf 3457297) (lf 8781587005880947834894) (lf 9518673074317735018500)) (node (lf 10847144907794593103878) (lf 1135012670153392192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559217) (lf 139649520484396) (lf 12953559217) (lf 12953559217)) (node (lf 8929278100447367282850) (lf 1130494775464869902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490266249) (lf 3293509) (lf 6494001601647080685604) (lf 13490266249)) (node (lf 103915460010125) (lf 1144006674798854172) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 936839992360697894) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331209736) (lf 92369916755996) (lf 1044942872669356088) (lf 1225023082331209736)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 9298276011418640646208) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 918844286421270600) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 85221278965768) (lf 6510321741) (lf 6510321741)) (node (lf 16712122612) (lf 6125057699778824273932) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 1089541) (lf 3408159) (lf 8707601874500905631764) (lf 1089541)) (node (lf 97318121824421) (lf 954875282128011340) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 7379562416274619760686) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1130534357884059662) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3178841) (lf 1044925280483213348) (lf 5167751181)) (node (lf 61027123585063) (lf 8264961085922410414108) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 864791189248278582) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 936845489918836784) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645553156114) (lf 13087506460) (lf 9076861041537218084932) (lf 10182981059645553156114)) (node (lf 103915996881045) (lf 918821190637289502) (lf 103915996881045) (lf 103915996881045)) (node (lf 974935) (lf 138551887888456) (lf 974935) (lf 974935)) (node (lf 66528440148023) (lf 7231763262812585050120) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960965571011592206) (lf 1144008874291871788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 1117009267095699540) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 85221278416904) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 1062926485121597452) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 9002893894868871446548) (lf 11074117765)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 954858784151945262) (lf 1646665) (lf 1646665)) (node (lf 843815) (lf 1130533258775068692) (lf 843815) (lf 843815))) (node (node (lf 2080497675) (lf 3309923) (lf 792724797640802342) (lf 2080497675)) (node (lf 131403384971407) (lf 9150503880653881835548) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747535) (lf 116560447045686) (lf 7449747535) (lf 7449747535)) (node (lf 139654017663206) (lf 129752774836280) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47830836371475) (lf 954852741804097566) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 9150548917749667250206) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885321) (lf 9372081008709192351820) (lf 8120885321) (lf 8120885321)) (node (lf 140204310421719) (lf 882780298319167496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843357) (lf 819754099167117364) (lf 1843357) (lf 1843357)) (node (lf 12685058205) (lf 9297942734051098345516) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 698139315498287116) (lf 15101321375) (lf 15101321375)) (node (lf 1148555359906676926) (lf 675618013189423118) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 319495) (lf 3277113) (lf 792716001547780118) (lf 319495)) (node (lf 59926672416781) (lf 17046986878) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 9371954891426951331886) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 747687708499165220) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95668115988614) (lf 3252619) (lf 9076861025044543668262) (lf 95668115988614)) (node (lf 106114751783085) (lf 1116985077168799774) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027423944) (lf 12885540928) (lf 14027423944) (lf 14027423944)) (node (lf 2007157) (lf 1044949473161969744) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 112163273637964) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 95668786544686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 139652204838996) (lf 1810643) (lf 1810643)) (node (lf 8121147449) (lf 9076861008551869251592) (lf 8121147449) (lf 8121147449))) (node (node (lf 10773348923200854310916) (lf 12215148598) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341855) (lf 7822320301741961707564) (lf 8523341855) (lf 8523341855)) (node (lf 13060808272824844976162) (lf 1044920335097200652) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3219847) (lf 8560036925811680657422) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 6051207677487115059220) (lf 1335429)) (node (lf 96218610196615) (lf 109964249645128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 8264952088618760306734) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 85221681070094) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3227975) (lf 8560036937906308562980) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 12080234548) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1062940781927301158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 1107993268392067128) (lf 10134659219)) (node (lf 64324987412517) (lf 7896026205547059920926) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 954873077803106376) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130538762238869612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 13423149128) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1130480481410842632) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 8707601870102859120652) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 128104984289447) (lf 13691805772) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 105564793733166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 738675560972320788) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 3293529) (lf 8560172045895129923620) (lf 112711552835723)) (node (lf 91277957880799342247591950) (lf 8265006121918684200988) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 9371810780636921724982) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 1062946279485440048) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147925139) (lf 107213659291678) (lf 9076861061328427384936) (lf 12147925139)) (node (lf 1098981675319574692) (lf 954849988058923038) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164759) (lf 1117004865827618892) (lf 135804116164759) (lf 135804116164759)) (node (lf 113039213253971786519461942) (lf 6493920521460625080328) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 1144031964371599446) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 936833943771676680) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703804) (lf 8560172032700990390284) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 6125057705276382412822) (lf 13221798021)) (node (lf 11745468587) (lf 15033172003) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 1116988373153202222) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301723143) (lf 3309929) (lf 9076590809066900946982) (lf 5301723143)) (node (lf 7010555477762724118670) (lf 117658213859356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6375989263) (lf 136351656640566) (lf 6375989263) (lf 6375989263)) (node (lf 139654017630382) (lf 138005219033144) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10256777031044682629126) (lf 13087522846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730988573316399126) (lf 136350046027806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449786155080) (lf 14362001486) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204310323383) (lf 1098953083654176776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 98967589650476) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 8523849793) (lf 9076473702282449567758) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 8707655918795945803798) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 1144052854756982908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 819754093462863924) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 882795697320525860) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5435940877) (lf 3187075) (lf 1062946276330897456) (lf 5435940877)) (node (lf 105564995961004) (lf 94568603549726) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 1130534362313244752) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7896026205551422750854) (lf 116559508168788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 954862088324022324) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827027) (lf 138552827412566) (lf 1827027) (lf 1827027)) (node (lf 8121131113) (lf 7674485122781442850828) (lf 8121131113) (lf 8121131113))) (node (node (lf 125905692598437) (lf 1135007172595253302) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 7822338316140471222316) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1071941932861472780) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8560081961807954444302) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 8559964871516177481748) (lf 1335431)) (node (lf 100617059360903) (lf 963880284506996808) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 819750794927980590) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1130511268139532302) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3375437) (lf 7674638258362913259556) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 8264925057125391384604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 117659824472116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 1130537658029604902) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161207443) (lf 900809546141335580) (lf 1098992666072973368) (lf 14161207443)) (node (lf 64324987297813) (lf 7896071241543333707806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1144024264971239496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513076) (lf 6493884492663606050824) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345237) (lf 107213927071788) (lf 14832345237) (lf 14832345237)) (node (lf 2056383) (lf 13691584588) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1130484879457419272) (lf 8389369885) (lf 8389369885)) (node (lf 1007723) (lf 7674593209172499939340) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 7674638249566820237332) (lf 2483200005)) (node (lf 128104447385737) (lf 1335374) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839118409) (lf 900815588220796974) (lf 5839118409) (lf 5839118409)) (node (lf 7449944167) (lf 792714906532446228) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 3440987) (lf 8781587017975575740452) (lf 112711552966797)) (node (lf 131403519221931) (lf 9371810766343270563868) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324303) (lf 1098975076504469552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12147990677) (lf 810737553727979550) (lf 12147990677) (lf 12147990677)) (node (lf 1098981675319459988) (lf 1116979577060179998) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135254360342678) (lf 9371900864724097204300) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775538391) (lf 8707538817509052563464) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122606218043535) (lf 954858789453594670) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094009373) (lf 16644374648) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1130533257969762312) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 6051198666989325418510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 7674584207470803320854) (lf 1543577607)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 860233) (lf 116559910174766) (lf 860233) (lf 860233)) (node (lf 1908841) (lf 137998776074262) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3244399) (lf 7674728331454972461094) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 136349911810076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 9150485886046581620800) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395719213236274) (lf 1130531062973005892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546515) (lf 94569275613228) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 810742502201393196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956272712) (lf 16912449614) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372063017957968363702) (lf 8707745983091911983112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7896026213243641315372) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 792718755963994124) (lf 15101321425) (lf 15101321425)) (node (lf 8389599329) (lf 7231862345302922264590) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1107967979624529942) (lf 1122313)) (node (lf 130304007577771) (lf 9297870667660967264284) (lf 130304007577771) (lf 130304007577771)) (node (lf 127557309112516) (lf 7896071253637961613364) (lf 127557309112516) (lf 127557309112516)) (node (lf 1049465172316979368) (lf 1062939682415673380) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288440841) (lf 3539325) (lf 7674728336952530599984) (lf 3288440841)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 117660629778496) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187076642734132) (lf 1130533264412213352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220745) (lf 123156577935456) (lf 1220745) (lf 1220745)) (node (lf 1405189058732695604) (lf 918834390816620598) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1728715) (lf 138553498501216) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 7674512144379207122956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 11543363628) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 698139315632504846) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 936826793187803150) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 8560172033800502018062) (lf 155653)) (node (lf 30239724199943) (lf 12886237248) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362543153) (lf 9371954890327439704108) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3178821) (lf 9003056025554968707094) (lf 110512261111943)) (node (lf 130304007577765) (lf 954855490448949276) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9371846808334429126708) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 137999849816102) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080049508360) (lf 3244417) (lf 9076861030542101807152) (lf 1225023080049508360)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 136352327729216) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 221203) (lf 139649252352126) (lf 221203) (lf 221203)) (node (lf 516139) (lf 105564391194688) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 139654620758136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121032761) (lf 8707538819708075819020) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335443) (lf 3490077) (lf 7231862348601457147924) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1144024269602144328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565911115702276) (lf 9150404811357684154414) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 1062934733740933134) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 3408207) (lf 9076590807967389319204) (lf 5167489035)) (node (lf 61026184060943) (lf 9150395794262824747036) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 139650057355316) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 138000520904752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 954852741669879836) (lf 8707800059272789360708) (lf 46731190509587)) (node (lf 99517816152213) (lf 7822320294045380313118) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 117661166649416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 6124958618387998687240) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 13087637548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 1376334) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130494775062216712) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 9002803818478277361676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 1044916484390191124) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1468229558850879494) (lf 9371846805035894243374) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7449927719) (lf 1130517865612050452) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 8781713118765142343716) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 9371846795140289593372) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1008906378532208694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361574202983892762670) (lf 138002668585016) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136348821) (lf 918823944785068062) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 9150539910550412492830) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885333) (lf 138552156323916) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440087) (lf 7674638242969750470664) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843359) (lf 1135002774548742190) (lf 1843359) (lf 1843359)) (node (lf 12953559197) (lf 7822203208151649861676) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 1107970729612066824) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678942) (lf 6051207674188580175886) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 122887) (lf 3424567) (lf 9076536757075279380502) (lf 122887)) (node (lf 24741897609229) (lf 16644595832) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598311496) (lf 1130534358420930582) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 86871016292486) (lf 3424627) (lf 8781587019075087368230) (lf 86871016292486)) (node (lf 4362477615) (lf 819747501761806366) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 954868679756595264) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1098986071620747332) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 105564391891008) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220161174) (lf 11544100908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007699) (lf 123159530176596) (lf 1007699) (lf 1007699)) (node (lf 2039929) (lf 8707800026287440527368) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 954863187500105782) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1130511268005314572) (lf 942181) (lf 942181)) (node (lf 1729450434685042752) (lf 9076536752677232869390) (lf 1729450434685042752) (lf 1729450434685042752))))) (node (node (node (node (lf 1106053) (lf 3358995) (lf 9002947934765865107470) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1144019869408149568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304816) (lf 9298276000423524368428) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 792718756098211854) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3342661) (lf 747687701855387684) (lf 900812293645844612)) (node (lf 130304812884133) (lf 7527046286976412385308) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 9150503893848021368884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 1130517866820010022) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1062957271447273528) (lf 1204243)) (node (lf 31339638579237) (lf 8264952079822667284510) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704818709) (lf 9372081002112122585152) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205973) (lf 1108015258624950299) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 109962437705800) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 96767426125872) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437736) (lf 6493992581253686394892) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 872488965) (lf 3440927) (lf 9002749779680795328532) (lf 872488965)) (node (lf 92919941079177) (lf 1008918477656555596) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 7822284274044454305838) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1130538755930636302) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3211609) (lf 1062939679261130788) (lf 42334217805837)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 1130517867491098672) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182981059645083369476) (lf 1116982328255512604) (lf 9003056057440805912656) (lf 10182981059645083369476)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 712727) (lf 139651399532616) (lf 712727) (lf 712727)) (node (lf 69826975260727) (lf 7674485120582419595272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399830) (lf 810743601377476654) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 1135023665605214292) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 137997836550152) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527037) (lf 1098955282677432332) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 8781695095570539806740) (lf 13221601413)) (node (lf 3154485291) (lf 1144030864524427348) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 963865983540903982) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 1130534358286712852) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239499) (lf 3178857) (lf 7231916401692590342182) (lf 3154239499)) (node (lf 105015105872015) (lf 10469621788) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465167) (lf 117659958689846) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696983726) (lf 138004547862584) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 963859941058854942) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 14227767374) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421687) (lf 936823494652919816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 900827139937992756) (lf 1843393) (lf 1843393)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 666609718919331852) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 7231799294908138962958) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3309881) (lf 7231916392896497319958) (lf 9597689991)) (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 136351119769646) (lf 7047094345) (lf 7047094345)) (node (lf 128108608430249) (lf 792723704772952100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206178758790) (lf 3277175) (lf 9076897053841562697766) (lf 783713206178758790)) (node (lf 106114751783081) (lf 7379472335485979164702) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034097868) (lf 1116998268757852224) (lf 15034097868) (lf 15034097868)) (node (lf 68727329415221) (lf 1130531063778312272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 11275624526) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 11678318638) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 123159664394326) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 6051171644292049518604) (lf 8121147497) (lf 8121147497))) (node (node (lf 10773348927598900822020) (lf 13087719478) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130531059214909452) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 792711603501269006) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 6124994653782087483412) (lf 1597573)) (node (lf 127005338443943) (lf 954873085252239432) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 78073580421134) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3260743) (lf 8707610890496253411364) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9297933718055750565916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1116991671688085556) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130533259983028262) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 1044949469739221048) (lf 12013707411)) (node (lf 31339638464533) (lf 8264961087021922041886) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 963880277192065096) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1135017068535447624) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 698136016694919176) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 8781388846397831544844) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8560036929110215540756) (lf 1409392645)) (node (lf 128104447402121) (lf 1144026466477916236) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 9150449847353957941294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 747682760227078164) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3342681) (lf 8707745998485074772004) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 105563585773596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 7896107283534492270646) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 1130533260654116912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408787) (lf 774708756708950046) (lf 9076870070726705397868) (lf 14295408787)) (node (lf 1098981675319574676) (lf 963857187447881758) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135254830145746) (lf 1144026463994495052) (lf 135254830145746) (lf 135254830145746)) (node (lf 113038991888536552793096246) (lf 8559955857719852957704) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095695) (lf 918829992434565166) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 15033761888) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 1044920334828765192) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054572732) (lf 8560226075896518934540) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 6493992586751244533782) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 15033720928) (lf 11611234443) (lf 11611234443)) (node (lf 663625) (lf 1144009971320078382) (lf 663625) (lf 663625)) (node (lf 16040911015) (lf 1130494776001740822) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 3342697) (lf 882796790993584166) (lf 3154370575)) (node (lf 8781505959783715651750) (lf 123155772080156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731087) (lf 138550679928886) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044238822162438) (lf 1116982328389730334) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145634376) (lf 15033172046) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310192311) (lf 1107960283043135496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 9298023808193998979228) (lf 9150395803058917769260) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338129) (lf 738675560435449868) (lf 6510338129) (lf 6510338129)) (node (lf 8523817057) (lf 6125057700878335901710) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 9076590800270807924758) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 7526983236581629083676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 936838892849070116) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3288457225) (lf 3219847) (lf 1071953475719856176) (lf 3288457225)) (node (lf 105564995961000) (lf 9150359766565317345310) (lf 105564995961000) (lf 105564995961000)) (node (lf 7718232147) (lf 116561118134336) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 1130537660848177232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237141) (lf 116561320149076) (lf 1237141) (lf 1237141)) (node (lf 11511308769138242404404) (lf 12080971828) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827019) (lf 139652339056726) (lf 1827019) (lf 1827019)) (node (lf 991349) (lf 6051198665889813790732) (lf 991349) (lf 991349))) (node (node (lf 125906229469349) (lf 1144014371850010678) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 8265060173910305767468) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130537656284774412) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8781442890692871716878) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 9002686729286012026900) (lf 1597575)) (node (lf 127005875364007) (lf 1008916278633300040) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726917) (lf 7822239238048180518958) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564549) (lf 936833944174329870) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3391821) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 123157382692916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1130538757541249062) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 1107999865461932088) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 8265006123018195828766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 7896161336625625464904) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618382004) (lf 7231754255613330292744) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12684861581) (lf 954857689941966892) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 1117004869049188428) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 698140414741495816) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 8707610877302113878028) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 8560081965106489327636) (lf 4630683653)) (node (lf 128104984289417) (lf 1597518) (lf 128104984289417) (lf 128104984289417)) (node (lf 6912925775) (lf 7822320302841473335342) (lf 6912925775) (lf 6912925775)) (node (lf 7986815079) (lf 85222083723284) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 3473755) (lf 9002947946860493013028) (lf 774704907278172292)) (node (lf 105015240155303) (lf 900805692616146972) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 7896125297933001785398) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 1107982275759226928) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14295474325) (lf 819744752982736926) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1134993975838097438) (lf 1499191) (lf 1499191)) (node (lf 135254830145686) (lf 117661435084876) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775538359) (lf 6493992579054663139336) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140077751713934) (lf 1008901984982138926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 16912810108) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1071941932593037320) (lf 8523604055) (lf 8523604055)) (node (lf 8523800687) (lf 6493920524759159963662) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 8560027923010472411158) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 598025) (lf 8265105211006091182126) (lf 598025) (lf 598025)) (node (lf 13282196222757368004680) (lf 1130511268676403222) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 8560172046994641551398) (lf 81605370723245044522893318)) (node (lf 8781505959233624260750) (lf 138548935098396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 7822338327135587500096) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 1062957274601717828) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 95668787241006) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 864785697729937452) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956256328) (lf 17046683726) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9372063017957968232630) (lf 8781532959386884407304) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 100067101294636) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 792710508485935116) (lf 15101305041) (lf 15101305041)) (node (lf 8389599297) (lf 7674584203072756809742) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4899020805) (lf 3440961) (lf 7674728322658879438870) (lf 4899020805)) (node (lf 95119232770189) (lf 9371657643955939688476) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699776136) (lf 8265006135112823734324) (lf 114362699776136) (lf 114362699776136)) (node (lf 9150634525732254580904) (lf 1071946881670430756) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435924489) (lf 3359103) (lf 8560172052492199690288) (lf 5435924489)) (node (lf 7717953587) (lf 783713201815928862) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 9150548936441364922432) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10067542152) (lf 1376419) (lf 10067542152) (lf 10067542152)) (node (lf 516157) (lf 100066833055798) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 139653010145376) (lf 2056403) (lf 2056403)) (node (lf 8121131065) (lf 8707529812508821061644) (lf 8121131065) (lf 8121131065))) (node (node (lf 8412490009117514285188) (lf 918839888039215168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 8265096202707324796972) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1130484879860072462) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1044913185855307790) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 8560226076996030562318) (lf 155655)) (node (lf 56628540203047) (lf 13087801408) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 136350985551916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 738668412469018638) (lf 1990819) (lf 1990819))) (node (node (lf 11342520453) (lf 3195205) (lf 9076843001849941131286) (lf 11342520453)) (node (lf 103915728511117) (lf 11275567132) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 7822338320538517733428) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 882796796832153638) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023082331226124) (lf 3277185) (lf 9076897059339120836656) (lf 1225023082331226124)) (node (lf 16308953267) (lf 9150368773764572102686) (lf 16308953267) (lf 16308953267)) (node (lf 5704933445) (lf 138551351017536) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 1130534364192292972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 12886278208) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 139654889193596) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 9002686724887965515788) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597587) (lf 3522845) (lf 7674584206371291693076) (lf 1597587)) (node (lf 8486322021408760414342) (lf 112161125417036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 9297978763947629002798) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020136461) (lf 3457359) (lf 882795691481956388) (lf 3020136461)) (node (lf 25841409253391) (lf 819740899323330588) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 9298276004821570879540) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 882802294390292528) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 1008895937198424092) (lf 9002947964452679057476) (lf 29139004465157)) (node (lf 134702322573477) (lf 7896107270340352737310) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 6493893499862860808200) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 963886879764824148) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 792718755695558664) (lf 16980353237) (lf 16980353237)) (node (lf 8389566573) (lf 882782497342423052) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 1044931881915957384) (lf 14228414548) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1468229559387750406) (lf 8265060175009817395246) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 974951) (lf 1130531059751780372) (lf 974951) (lf 974951))) (node (node (lf 918828892453707908) (lf 3162467) (lf 9003074047650059616292) (lf 918828892453707908)) (node (lf 96218744414351) (lf 918820091125661724) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 12214452278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 127553751547960) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 918841536971112478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 9371900839435329765406) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 139651667968076) (lf 6510272585) (lf 6510272585)) (node (lf 136905775440055) (lf 8560081958509419560968) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075615) (lf 1135014320159031342) (lf 15101075615) (lf 15101075615)) (node (lf 16980123837) (lf 8264925065921484406828) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1130538755527983112) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678910) (lf 6124994650483552600078) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617434119) (lf 3178809) (lf 6494001593950499291158) (lf 2617434119)) (node (lf 26941055082509) (lf 16912769148) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 9150593962542034059310) (lf 7047028805) (lf 7047028805)) (node (lf 1621361843598295112) (lf 1130537656955863062) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 95667109314694) (lf 3195253) (lf 9002947947960004640806) (lf 95667109314694)) (node (lf 4362477613) (lf 864783498035593246) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 963875879145553984) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 1130537660042870852) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 109964250382408) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 819750800967778350) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 136353669906516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147509) (lf 9002947931467330224136) (lf 8121147509) (lf 8121147509))) (node (node (lf 10773132750418740527108) (lf 963877534855512118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 936833944040112140) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 6494001589552452780046) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3522835) (lf 9076734911060837531662) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 918844286085726280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7379508373079091216430) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 792711607997562894) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3162439) (lf 7231871364596804927524) (lf 1138699)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 954862082686828596) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1044926383417786406) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1071964470836232248) (lf 1543675923)) (node (lf 31339638579221) (lf 98966650126366) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433429) (lf 7822338331533634011208) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205941) (lf 1108015261108060268) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286173) (lf 864785697394393132) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 954873083440300104) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 129752774959212) (lf 6510321693) (lf 6510321693)) (node (lf 16712122600) (lf 738667308461096972) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 9076536755975767752724) (lf 1409359877)) (node (lf 128104447402149) (lf 1008918479804039244) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 7896071250339426730030) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 698140415546802196) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3227993) (lf 1107975676205924388) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 7822284264148849655836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 105565330604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 1044931880975925296) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981059645553156100) (lf 1144003926019784732) (lf 9003074071839315427408) (lf 10182981059645553156100)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 9298276015816687157320) (lf 7986667543) (lf 7986667543)) (node (lf 69826975162423) (lf 8559928836122088685576) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399822) (lf 819750800632234030) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 14362673238) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 882790748243132424) (lf 16980353181) (lf 16980353181)) (node (lf 139104127525053) (lf 1107962482066391052) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 9003056024455457079316) (lf 11074183301)) (node (lf 3154468875) (lf 1008923977362178134) (lf 3154468875) (lf 3154468875)) (node (lf 598085) (lf 1008901980485697582) (lf 598085) (lf 598085)) (node (lf 16577798375) (lf 1130537656821645332) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080497671) (lf 3211625) (lf 7674638259462424887334) (lf 2080497671)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731147) (lf 123157516910646) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877742) (lf 138004682096696) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 9298167906335885885470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967253) (lf 1117009263874179150) (lf 8120967253) (lf 8120967253)) (node (lf 135805995245751) (lf 1062924286098341896) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 123158188507292) (lf 918833290969448500) (lf 123158188507292) (lf 123158188507292)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1130484879725854732) (lf 14967038111) (lf 14967038111)) (node (lf 8523849849) (lf 7674521152677973508110) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 7674638250666331865110) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 1135043456478969976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416009) (lf 138550143057966) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 1130500274499485732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739465) (lf 3309943) (lf 882802288551723056) (lf 1006739465)) (node (lf 106114751766697) (lf 7527046288075924013086) (lf 106114751766697) (lf 106114751766697)) (node (lf 15034097864) (lf 1144019866924728384) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867061) (lf 1062963871671484496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985488007) (lf 13087604814) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524279136309) (lf 1116988376374771758) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056413) (lf 9371954913417183887446) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 6493893502061884063756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99517413531813) (lf 1116992774085738550) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1062934733606715404) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7231916388498450808846) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 6493929535256949604372) (lf 1138823)) (node (lf 100616656707719) (lf 963880277192015907) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 9297969756748374245422) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 137998239203342) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3293511) (lf 792723698129174564) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 7822203199355556839452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 116560312827956) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1071947981182058534) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 1062963868517138488) (lf 14161191059)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 13422411848) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1130538762775740532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 918841537910636588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 1144024267790205000) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1130481580922486792) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 9002749775282748817420) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 792714902036152340) (lf 2483134469)) (node (lf 97318121808009) (lf 116559171977294) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 9298023799943902789678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130494775867523092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093893) (lf 3359067) (lf 8560226089090658467876) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 9150449837458353291292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 109963377180726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1071953478740197424) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339626131) (lf 878296495940796446) (lf 9076897092324469669996) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1008893184392675358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060220809366) (lf 8265096220299510841420) (lf 122060220809366) (lf 122060220809366)) (node (lf 113039213253971785714155574) (lf 6051207670890045292552) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 14966579343) (lf 918841538044854318) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 1117015864165466208) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130531058946473992) (lf 8523620447) (lf 8523620447)) (node (lf 1139548160517701820) (lf 9002947933666353479692) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1105927) (lf 3408175) (lf 738672806019235862) (lf 1105927)) (node (lf 15772000427) (lf 15033983072) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 7896161322331974303790) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 792718756635082774) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 3195245) (lf 936839987327336486) (lf 5301854223)) (node (lf 8781442908838841073806) (lf 9150593952646429409308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 139650191573046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1130517868833275972) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044239291965446) (lf 1134996726899245086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968418983) (lf 139648580960286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272724) (lf 1117015860944044110) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 135805189939383) (lf 7674728314962298044424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 417827) (lf 1116991674574110772) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 747682759690207244) (lf 6510321745) (lf 6510321745)) (node (lf 8523817025) (lf 6493992582353198022670) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 882787994900561942) (lf 11208417415)) (node (lf 97318390292645) (lf 8264852999531353325596) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 100067638165556) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 1130517866685792292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435940873) (lf 3391869) (lf 1098975073886732336) (lf 5435940873)) (node (lf 105564995944616) (lf 9297933719155262193694) (lf 105564995944616) (lf 105564995944616)) (node (lf 5839151123) (lf 9150539929242110165056) (lf 5839151123) (lf 5839151123)) (node (lf 112434676557187077582258228) (lf 1130538760359821392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659209) (lf 117659019165731) (lf 10134659209) (lf 10134659209)) (node (lf 1405189058262908980) (lf 1116991674909655092) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056415) (lf 9372062999808240975958) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 6493920523659648335884) (lf 8121131065) (lf 8121131065))) (node (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 112161729380396) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1107970729880502284) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 9002803819577788989454) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 6125057704176870785044) (lf 1204363)) (node (lf 127005338427527) (lf 13422362659) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953868503918762827780) (lf 7896026214343152943150) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564517) (lf 1130517865209397262) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 8707655926492527198244) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 9297942725255005323292) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 9150593965840568942644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 96760781733915) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 918823944650850332) (lf 1099005860212703288) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 105563719991326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 116561655005256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150688575524852891828) (lf 7674476113383164837896) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14832345229) (lf 963864889196724268) (lf 14832345229) (lf 14832345229)) (node (lf 1466523) (lf 1135019267558703180) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 792710503989641228) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 8707655917696434176020) (lf 4630814725)) (node (lf 792726454291169416) (lf 139648916504654) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839118343) (lf 7896107279136445759534) (lf 5839118343) (lf 5839118343)) (node (lf 860263) (lf 137998641856532) (lf 860263) (lf 860263))) (node (node (lf 918820095354028164) (lf 3490139) (lf 9076734923155465437220) (lf 918820095354028164)) (node (lf 97318524477583) (lf 7822320292945868685340) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 1130538758212337712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147925125) (lf 864780749256523806) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 1144001175227056158) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 123158993305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672231) (lf 7674584199774221926408) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1302685) (lf 11678277678) (lf 1302685) (lf 1302685)) (node (lf 8389107741) (lf 17047027838) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1130534357481406472) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 666610813934665742) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 73735) (lf 3424565) (lf 8707601875600417259542) (lf 73735)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 117659421818926) (lf 7047028745) (lf 7047028745)) (node (lf 1621361843598311524) (lf 1130517865746268182) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 96217938911371) (lf 3309935) (lf 8707745999584586399782) (lf 96217938911371)) (node (lf 1450033) (lf 139648446742556) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 7896125303430559924288) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 1130533261996294212) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 107214062026798) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 900814494748966956) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1144052852273938510) (lf 778333) (lf 778333)) (node (lf 9150697582724241866934) (lf 9002893888271801679880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 7822284272944942678060) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 85221546852364) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389402689) (lf 8560027918612425900046) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1188989884648439812) (lf 3473729) (lf 8560172038198548529174) (lf 1188989884648439812)) (node (lf 130303739125925) (lf 774711505353801756) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839309448) (lf 105565196386356) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117020816129196200) (lf 792724804284579878) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5436219405) (lf 3383707) (lf 8781587024572645507120) (lf 5436219405)) (node (lf 12282405043) (lf 7822203200455068467230) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 123158187999296) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 1597608) (lf 1269787) (lf 1269787)) (node (lf 499763) (lf 963870387090407478) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 9372063005305799114848) (lf 1728667) (lf 1728667)) (node (lf 991337) (lf 6051207673089068548108) (lf 991337) (lf 991337))) (node (node (lf 8412526037914533249156) (lf 105564055650368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 116559775957036) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 698140415144149006) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 1098956382189060110) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d41198f3f08964a7c85d864300be426c4098447111e23cc3fd807f000a4a2407a8fdd2532069c0d9928720b5204e02f909b0a4e14b4295905b217e1d7c36e90bd102601fc94480f51fba06cc94c48138c86017c3fe880311ea21dc4098899088a13547ee81b302e605d408690270a1e00bc18c812ca53f3cfc84d82cf01ea3f7294ec175204d4a6684d80f525314a6e0d388950ffe110c03f80d725124a669248fdc8a7b0c2c38f453b8a7615cc29e529789f214e294ac6dd0c62182a949c17b204d4a462868422a51f4a0c9428154a29f103c8a7405b80b60554002807ea51b0124945c199249d49e61a69278a51300c40168f90a50f111c0a9928586762252941c6470a62111a940d26700be49fe469927d80fe0da6461880086cf0d9c1ca8368a4f7010492c521b83a2486a93cc1d324dd49de0e98347041a48bc33252758f921b52939c1d324e3082c91bd23700fd49be3208067041949b60e9810f068a0834935c1551903211c19dc8dd10310cde19d838d066d2f5e23986270ced2f3e5eb8c81077a2f3a5ebc3b3075a0ebc5eb47238ade15a41fc87c88e3b1d0c28b46b78e4617c438e46b38d6e17bc35947cb87260e2c3e5526989d2167c264485191c62142933c63f0cc52106420888f0416036491f5265849a0ad2931c6350401498604a80bca4bf1b7438d4137881e18d41008137028a00a40588438a25b0fd41b0511b8c0e00a288ad11b225a446c88a512d8efa44b292ed175005107ae0e8803704da07aa88dc7850ef2446a92dc09501c5496604a80c08ec31b7438f475d8eba17e43b0525783b6495632b822889470fbc251525381ce095404a829890cb23c443252518eb61d641af8536a49f025405f524d831a061c05f524b9122239e47a88e6a4930254072524783ba09540145245868e0832921c29d0d9d490600d860aa47f192c222523d80d6111a474c83b11ba23a291dc2ff075148e60ed86550c1548de36987fa906f20dc91ac8f50ff948ce3309231841648be36988cca45b223c47987faa3b300648ec522b8c9a19e2914c4e11aa5489e479888ea44b15c42c184c0a44707440f5521d8f424872231c61308c61082910c6cf04a60ea290fc27b0751487636f8584a4370c5430a803b03d9486630984670cc5485e0e98067068a082c90ac377108223cc43352138e2e1ed2908c4870b161272907c1650b9e06f2906c5d107fe1f2a061c0c3001e031a905c4e5020d48262d284270981481e3cf85cd0eaa1f22902c18307ce036c0d752038e261c0c30547b78f3e0fcc2e487c90ca60f1c2d087b70d1247e22b0c5c92401128e12982eb05b1127e24f8561094548063cf83f30f9547fe6bc87cf1af947f667f8d7d0fa635ea8fdc5ab0f6d47e63ce87b50f6e1b74315860aa3ef014421951f58ffa1fae00587eb0fd147ce347848ca3e314cc2c251ef8f3e1ce43e485730dd147b61fe87cca3d7189c21851e98c5208bc33d51e78c2a07aa28bc3f90f8d144e28985170b0947962e981cea3c7194411351e18cae1e3a8efc1db0ca208cc11251dd8c7619928edc09b058e038a8ecc01f01c9475e18383a8a3ab0bfc1b15143a39221a2458c5eb228619923f7c7ef116215625fcc25f05e52b2e5fc8acb01562a4a3e6c79f0f9921ae46e886aa3a7103c0ec80530051474627c8584865b0c9c19683a8a39f14142ac5189800e00048c44e2b91ea204a714ce2b1c5216128e6d1c9119d472e31a80530869222e461888aa31304b48c48558a39323d441b51c7836603a241fc5d30ab51fd63fa883e813f063404f42bd857a0ae41d451c5815202ac54851c391a2470646e88b0813b027407251bf8fa230228dec01f02e546ee1f7840ca3731fdc41751b78b9a1f2a8dac79f0f9546ce34486caa3631e7c11486550cae1f328d7c657044d46b60ed8228a3570f0c177840ca35304d40a08028a34f094c16c51a58b4a14728d1c5a50a4946860e48a78a33f167c27484c0914723fc451481591ba205246cc8eb11b1467636e8718a337167c2605189a312204a482c8eb120946662d083cd232f1e743db48a791ea221a3fbc7f7114d213e47c884ea32b0bb420651939116230c41e51918b56131a8c7c675090546362ac918b910e462647a88aca30f217c4788820a30b19d43c747c78f3e1f1a8c1c88711ea233a8c0c189031a03928bfc6530d9545f612982d48d03193c33b467f8cfe17b4340517b8bf217fc36551798bda17bc3655177873a0b728bac1dd03be0ea28b9c253052d45c642088f3110945be1738beca2db122c2c2516b8f3a0f4435587b8a2d301b4046800f01c9459e1ec9150a2cb1fdc4058106a2c721ec40fc8f9103d45861e4825305d207bc8af84b70525457e0f7915d87920a428adc87b10bb23e442e51598822104c2c2515785fe4552561c3b307622b0a8aac25307920ea28a9c1810b36064a60cc3db07b230628a8c2fb06a1453e3188436918f20d4369c8f310811b4636885f70da503a6074801701d51f9e3f388c70bd5240615a890110b3238c42c485591fe21528a6c1130051452e27c851e91ef23e447b514990f220a647f88289063231441848fd91fe23f28a3c38d06c545161e48292a287233447988c68ff31fe441251418302029c0ca913f820e44f640f88f9101144ee30085ff0bde144c281801108712fe605380a917f1) (ReplayFast.packedGroup 6 0xd249714003800642a2004c1d30c91000e44381b700be0b0c85f800311be4242001c009036e221c16190bf00be1d940ed86512516089c8ef80c71f220cf414e930725ae3f7444b888f1126230c47988eb10da1fec455880500be0de403f8403000600bc06e9027034e0664295883f039d0b0e02f930d2122192c1618f91251203bc9398fdd053a4c6a161c64b00be4c2c325805f1cee39d404a92ed236e0b0c03f802b000a00cc017929b2162409c82d840f02264a8c92e530d8c9e017c0ed822723be0cf41af930720b6223c44a852d11e623743fd881900b5221e0db823321220174325888726173f7442088f30ff64c2a443c2332122192c02e888725124c3498d48df868e237c96a531b8c96017403f880310ee2264223852d25cb471c82d488784664244325805d03a64bb414e820b109621dc44c8447249214b4166c1b320b508a6443850d11ea22b42ae41b780120b3436b90bf2152426c07d8f9101ea3f7402f81b7045242448d1d2e5112d1b5e854909b01f63e4407a8fdd012a1e1c85e8405170e4c7c1f7840d033a0f041e180c3017a013402490b1204e142c18c91a316e50b360048675213603ec7c880f51fba01ec854823f26364c7403d823f0cea1e1c85e931f21520254166840d033a0f041e18c83017a0c6436b531f8386496a98ec1b7217d4c6e2028cd88d3b1a1434e48df91be212a6bbc7691aed4c66425887711324c5e2968446a62b066405f53138cf219fc313847ca623043c0aa530f834e492297fc1b301c94a2e07d80ef21363f74063c2bf23bd0026004928b005600cc0179289102642c4813909b097a066414480c68d8b17ec2fe80288013017c00490bf21721b1484892f520b64a7494551b783a620044618849236d4a2e004805f251601fa97ac34d25064b54958d2b1112d4a2e85f880311bf21dc44c92f88d8b002485f864700be06dc8ef92c7053a4b5c98390bb112e1a1446188df0f7a1b120dbc1db00be39dc73a909b01ea03ec7ee8f91012a08a444788f30ff623240158033005e42c4813840f251600a425d84ad022e16140db92989193017c03f4229a506416c0d99248801308a432780090c4642a497a909100ba232498552dd80ba01fa464c7fd1006200447a88771186232444c884925ba48fa114c22921354b7e44388f525971ff403f46c1897a10d2114c009102608a4360481381f63e44019802f2162409c25e928a8d834c3c8484229a152076c02f80fb1f2203d47ee80090c46193c03d8e771cea01fc3fe880311ea21dc44388990d824b7c85882270452204c97f40098012424402e90b9259642a4985c05d26154c3e854927181f63e4407a8fdd261249c2986c29d24e54c2e03f9309800a4a6c971d29d20b54a6e325805d068a14b40aa92871032237494d52cb90024b2c461833d25c549c6325805d03a64bb414e9270a36f082c470c29d01cd1b5e02490268d8300cc07d8f910842108c247850d2516409a004c1db2172193c02f91b7044a089c19e835f20b6002403f80050a5a055440c88dd112a4c1c223909b0c8603d485d82cf1fb9002614e805f0c9e1ff440187fb11ea21dc47988c91132238440b9307213603d407d8fdd1f220b3c85d86850c861b0422387bb0a4e49243ac81a70dae054400485eaa60f4b1c96b90bb0c861112945c04901ea4a2c7ee51b78466426c07a80fb1fba46dc7c853058332012405f52ff812a076c207804d086a10dc01484bb095a13f497f530180be193c03d9301216211f4019867700fe18943fe90bd260723d4443929ea6030254854864f0c4e19dc40980e6a5ff16140db80e4a36f08cc84d90a92172193c73b91b70dba42f43bb84050f4e34146c183c70f6546de0ed8e7725fe08a43ad875f07fa0b3c8db52ff812a084407352fd8ca219e297dc7390c154be602f92c8a5ef1b841d452f5846619e2979c35706ba0ea290fc8f5119217aa3d6c6ad0d621eb490f52f18c9e19e2977c1db044d4bb604a80e684f301240cc809704f202f2922c1d300ba19263249244a5d71a2435852e9880a0dea973c6890d9d4b961a388c325c7212496a52e18c9a1b3a96ec64b03a6082c14e92dca5bf4b2485f86510c460d7c82d852d088e190c85d86892456084436752dd8c9e4b442ff86d70bd61af436790baa5b7207c415523584b60ea239bd235110d1cce0d081468bd3156c3ec87370bd21cca96cc033253d4b5e96382bf217613547ee52d583a6192c10652cb8c9e4b2a969c2a104154b460e9864b041a111c19e85270ebd4b3e14e80eca597192c0e987fd1006200447a88771186232444c8849088e082c293829d25961d7a966c8972562082a965c5ff0dae1b3c2f5868521754b26323852b088d4b1e16091dea58b01440be52b980ae4ae479f806f20b618fc22d92c49083074c42052c58a5a111c961c8971186234c960c77f0cc54ae623892b8a56b4ad403f52b980ae4ae495fc07f0c7e4ad295ec88f11e64aee3fd807ea57300bc813863f00ae42a43c29267119a23cc44784470a5a4ade0ba905aa56b200c43b88d50cc14ace4538890a563230c42452af8aea12fa956c00d002e183c85c8613051242c425e80c0a557183c33152a98ca61d8c2ff86d4a54f198c22292a5a44e233294ec02f25394a8e14381a124c14a86151820aa53f187428584229027085410982110902)) (q (ReplayFast.packedGroup 6 0x1a4001429b80e2076c11882bf04490a5614a838f0535231694f918b0ab922fe2b38389118a22fa640c06703a64c44640926ea163119c85d50a9807a42ea848c01f0179409e34486ac8d8318b436048f387ea455a412c825071223164628874911f06cc071484b90ee212a001cf3f02f6000a40cc1d323ba0a8c918422783a60a8c9194003a04e000c31f90a9044e424495c926c886f100c1bd4227800642a43c2845b204e18fc79f81db00e24ae482d810f0a5a497422390bf111e225432b88f311ba22ac40c855926221414287850d067a42f485882270c62103c023808b086d4ae60bc8f3ea4db416c296926ca56f194c956c6890c154a4e20786dd252a1b1c3b15289807a48648c190baa4ff1dbc00491afa45e198a8b1c1db06be46ba40dc81b02a93cfe79f800308e2201285dc613252142e6019807e900b20148544fdd834e073a402cf3f00061e1440285270cb6120431f805f088e3f7444b888f2162230c47988d30ff6198c955807f0c1a42e43609288a137458c2034fdd806649fc90c411ba43a161408d850291ab045c2c248059e7e42a4001878500be201482d92930006204e31f88d4900b3cfc02f80030cb61204409909b102e14b48488805187e0afc1608fdd2176135468a52a38a22108a8dec1d3041903760e9864101b9201614e80030c7e3cfc02f8447111e23cc3fd807f000a4a2494391bd034e035440252a1879a0ea294ec1d3095a0ab4966529b8ca64b9a92ac07703b60d7c92a51bd9026426c00192ad2571204e79f91bd0a4e000c238863f00be204c2235299805e01fa949d29d00fd46f679f805f000618fc32d848108e20b7c85482490f0a2e44296905b02ea46f4813528f83a64a82945c641107d49ae309863b0cc146f6017807f11ab200c43b88d50cc946de308877324cd42de3d38d829027000c22f863f112e223c46188f311a61fec03f881321723e4630786609cef019c93648f5889619da437c64d0cf51fa611e867a8007000c79f90a90fd201c4848806f10de416a001c45d0005235e47a88d68fd342a485b8003089e42c4225845d1e7e39d43f490909ceb011c11a808c91d70d1c90a800891b723ac46d4d2f869a14c493592d48fd31fa4437c64b00d614b4936929284f323fc43783888007000c13c90b69623043c477c50d007a04b2436c2bb075120fe0e992d28cfb1b743ac427984f201c4848864b215201bc82d834500ae46da2f4c62325d512b632184d5088909e679f90a900ae09e403b807302c205a40b390911fba0b3485f84ad0f0e05d485e864b2152409c19b802f063249cc03f880310ee226491f80db161d12b68548f3f1fba0b3485f864f0ebe1b7485e877d02ea42f432590a9204e0cdc01783191622035493943758bfe1b3a13ccf3f2152015c0068019002e39dc73a905b0cfa20fc0be847d0a5a189c8de909100ea34bc7ee876501ea03bc84d8f91033209e405e80bf050e0a2421384ad028e0c2c94590bf25f20d2444b888f118623cc43688ef115617a41ba528b8ca2006c00e878725e60ccc11186e505821a4c305525d8a620d249474d2f8ca24c4a65ac3cd066119f682d8f3f2152015c41f817d0a5a497482d852d00ae003400b865100ea3f7407a80ef21363e440cc80bf017a0a1c144867d1a5e42fc29d92f90692225465a88dd0436206461f80d502ad34be85c8e770f0e47ec85e87a7172919f685c8e770cfa1e0c31291fb217a1e9c697483fa0b63cfc85480570a5a20fc92ed091237b192c4438524907f01d41198fdd01ea426a292c34525a9000e0018f3f216e05e4854883f0116416c292852d00d211dc85892992525149619e83450a4920fe3f490a900d220fc0468013008e010c858902725161d948de90910a5a1944113833d24b94a2e41f808d0086409c02390b1002601a4296928b21220d1494cc78324b94a2e32882270cfa0cf43068616907f01a441f51e38e920d9a292d09103b6478a290c5210ad61492166c06b059949c61e18290a4bb043c28681550ab2206e40d8877116946f685483450c9601a48dbc52d088e225446e881902aa043c94951a38e9214ea46fc40f086d221e9588446908317bc367483f846a424440bc1d30c960d1498c820c900b496c7ee4801808202323f4c17920b51b5e1c782d28c2f00f4286810f0846055444282c391e6205a001c003216d05368de80e281d714bc39a40dd868a0832001c0031f224a240a64003a152000c2f285e101d6037485f40eba15203ac001860d0f0e42f430b861d217242c4360867505861b5a0a6c0fb029a426a360c40f009a1b02324c4d50d8506de19e815481d706dc07590a8829b017c00185e70bc201fc3fe880310021fec47a8877118623cc3f488991092111c3249091108208341058fdd053a46dc047800b029a4b92324d30723bd03ae32480030c1a03ac002802f204e4bf4848929b256d03ae02f80030bce178403f80eb1006424443b91df11324c1a324c0030bce1784119909121524c2407542cda3464b22075c05f00fe49cc40087fb053a230c4798849108208347ee8345059a03aa0dbd0a90006426c07a8fdd01f63e4404a805f0c1a17942f0807b01ba42fc32792712122076c98082270cfa0d7c23e905b081e013429692990052069c086928681bb017c964852b0ee2225c44788c311e623bc3fd873500fe) (q (ReplayFast.packedGroup 6 0x18949a1c64f0f0e19e299fc59f0bbd4cf61fc83a89f17024c2258f8b1faa3f7c325923102f23f1429684471132212c06e8fd8a657470444a51cfa59214ac99e517ba2f61d8a7c5c09308f6011c22580032656424c26680650c7e111444a92272382233495590950c5a05e4829852d01e63e2c25e91cf0871431e2d087b0a057141421c862d0c6240ac28790c6a657024c2258003267e42ac93788950676018c0bc817b20ba40a4296932aa67f024c0bc844b00064cfc82b926f0a5a22548e093418bb2156a99fc44b267e2334996533fa44e49ba99ec8952382156a99dc06701b908a61148876a67341641a290a6a66f022c04953358f063f62999c783212d4cc62ce851ca513018c944532f919a4b5a996c44b26454ca624780c0a64f167c25f53078c261e1410652d18c221dec33152b980724b42942c61d0845221e44391bc8bab011c313843481274c1c049804102f2175495c8fc50a5a01a40bd8fbb1c063f647ea83450c964c449428446a57317549838093008205e40018e03099a4c9c99492b8a6570d14988532980ca13342968443113203e442590970a4a422a993c5d5047a000c98384cd17194c96313862520b2418c98fc03d253d4ae60329053257241522ead30702f217547e28fdf0c7e14b40348447244e23349918fd88bab17540389307012601040bc8003011a08c42668065263e0194266852d088603e4913909d212e2334991c7850ccd4c7e82b905d0c7e1e142228fe3a54a199a640c52b20c91756983809302f205ec2ea8fc51f763f647ef8c811fa939d62968e768bab000c73a85d520ad39d62ea8e749edb225419d93109ceb404c82e90530f0a1904937905b244e416446686c12556417a703c34525a9306e626814f1835380e11a8071011934762b985de9a23193c3c3867c942f0c1408f4093812605e40018455263e3db47ed8fc5092a14b4688817b1f76143450b8d1c9a2b4acc2234a178b4a14742bd84c08baf08c403892768bab13341a1c52d1a29024e0bc931f1f8a3db4983800301263f7c296817b1f763f6473a8fd502a7192c73b40939f8a380c703804700d214b431f8a17088e224444a833b23823f8c2ea85d702f63eec7ec810f006a4c443c281530fd60d0c2ac8093035e142628488330acd3f8e2ad85550ef214147f1531fa60e05e400184cd263e345273ac0711ce94c8611a867a8ccf199c2f08664a63f03cc98ec52d1efd32061a2852d19014a4e28c914ea15f4a4c857876d21554c6e3b791aea63317642ae53138ba206f2986c5c90bbd4c2e3c38676a613122c04f400b8676002a983c45500054c06311867aa5f303e40798f8ca5eb460c96b47738ee634a2972c63f08894a2e031928aa5c7190410552d78c26198296ad23f25a74ac49365147a28e1032968c49508c54b363c886dd0f1d4ae632582a1253b4a0491f52958c5a10d2949c7710f0a430a944d26f0c960a849404fe391be18c47f15287867a1d8a940c89924ff212c1055277858249ce32a8224a4a31e1482d521380d64b423d6c62b0f59046e8ac811aa423195c92851e78ca64a4a8d8c069250d46be3209276a2cf0174939514188be4a0209bc1d9026d42a61dd9140844f190411348198c822062697c64124fd241e321929c8c93190c32448eb80ba23aa47fc06b1a5d205e035881691f3076c8d848f1881e46ba476c45b236d239632687e891c7017441f48dd881e4a52465c06b25e914960358524918707448f348c18f3a484a3dbc7b70ac122f626d9210832706040c941a9830606a20d7c183035d1ea63ca87a883d307440f441e783a2079a0f6c1d103d906560c08194832f06040cb419183020642441c36d22cd06c60c181b0835b060c0d641ab830606aa107c1d3041d08260e982088417074c10547bf8f2e1efa43bc46721511fb644187ec9067220c41948279106209a3f9c8770fe5200e43b88028fe3230c3f848b3918622ca44bc8c3112d227e471889e9017238c40546db91e21b6a42fc8f110bd21c647c8870901b23e4406489d91f22272439c8ff10e5044647f811090c323fc43048bb91ba241a45cc8dd11d91b6e47286da8bd7232c2f545679182159a45bc8bb0acd21d645e856690e722dc2b348719172159a1c4c8750711203e4398388901b21c41c44111901a04423f6c80f0221002e3f6800a8fe31fc400547f38fe6002a937c64b00d6133422244ad80ca12b2936c06b25a9498e22e92f8a4bb076493141eb8c3607aa91fc06b247d1f2e2e487caa41f062490751f3882247ca8fdc79d23f548162e19204a3ef103c8fb51eb881e47aa8f4c65123d1476e03a91da823f062c08f46e98f421ba212ec1dd04b91f163cf87c48f931e7c3e4422583b60892111c1db04451236208848c834b061c0d2420183b208020ffc1d903fd07ee0ec81fa83fb07640fe422183b60882219c40f086510e620784388d271e8c34947b58f3a1ed23d9c79d0f651ec63ce87b08613077c18445038826140a0dec18903791ee63ce87b8886b103c21a4431881e10c28b1c07722c5031e03a80c6a40f0fe4903520d8f3e48328e5c40f239545ae2d5916aa467190482d523180ca01ac7ea51af896610d28abc39d072e0d8a85fc0290bf6089279fc4f90a69000e79f8179000542f60ad8028a17708c4046505b88ce4a22106c64103a646bc1064003a0b6) (ReplayFast.packedGroup 6 0x40aa90bc04702b2441412f826705c64324116823b24ba43ac899830b0c821e1490b473596be05648828039089e49cc13390c9045a08ec39a9120a4e705ec89090510a1a3454864822d04761cd687587352265345631092232326108a5afc06d01420564882808d008e011489590c9052a099c2278b5e85374224937901100da022c2258159220a03fc898829b08f205ec895913320a201a429680390c7e3454858526f82b203c488250c58ca218a4861d2ef044a07fc47981fc8c9318d40ff45d7872e0a5a14dc04708ea02320acc29b21d6056480885d7226a13540bc90890a761922857c63503f90556087800b80160552832c28303f90a6e0bc908902f6414414d81592022018c32585e30a5a225419d9311068a4482830c5e30a5a1fbe3f78894a0af19047f2d1c9119e4b0214dc29b1fb7116c899429b8536113c895429b88aa44c411e844b02b2404403181d302f641440238627203e23c4472867b00de3ee489a86392112024401a84d5021e14b43f98899089108860bd905082b3056411e9133044244ac23382211fb644aa110c1590116011c0ac8237219208f489982211f7200dc30a9121046243ac14d9051252605dc89b9089062e019c0f688c701b90a6e0ac9121047a44cc11b90c90536486c8e488cf08b63f92588c81510750566036817b20a20564899901f225600f4830804521921884890831503da20ec40a8b1120ad4186036808d08963f6a80fc04708ee02320acd12102f20a6c0bd90510f0a416c895806d008e023422582211f7200d4844853b021e178c034852d203e224444a897721d61fac19d82bf011e05627edcfdb2266031c815d01f21d52dfe1b3834516fd407e325817902f644848448e7520a10a6e31c8641053643aa7edc63f20551cd60338345260d088604a901f22620884118823721d6432423686150c8201b43308f951199088604a804100da02342259061219218547ed912b081e18fc33088cd244e3e542f190eb2112076c15f873504413f6e83090c900da0104046844b1fb641948758639053541860368041011a112c04a8283018207f42f68429053644ac7ed90eaa03f0254036901f226a18ec0209061011a08dc86490af225612cc93d924f05d206fc92d50af88ce419601f86150cc2233c45391c90842488c247825f24f5418604a806d203e44d431d844b08ea44ac815d02b244e178c82bc179211140ae30988cd24ce408e3c29120a03f0b140734fe5846e448486487850c2a198a7f0d2230842097c9944fdf858a4bb27edc64125ae233c46688a70da621dc828817722424cec84444c980ba4a62261c4c30ada13227ecc64b00d60a8c265929c9f7700f49a54f958c9601ac3698f8b91c2082a7b6c2cf190319548d648db859e49ca449c52d19011cd6014816d01c5056611080e3067a069c0ac465da5ea4ae230bc63f119e2334453922708c613742224157821e0542049c1571f16024c225808b0c2e3f8432181791f8a01a429685e3112a0cec038817b1f763f64988833d06924bbc32b8fe48c2f022c038844b0caa4bbc19e817b02f23eec7e280690a5a4c4419d88950bc6178431f86171fbe11dc7ed45e380d24c5a221c6fd0c15055e7c58157046a01c432892ef067a089414e809308ee112c001817b02f203e4266806508864b1c82a865d2041110e2258003099a0194221844b24de224444988a711b6178c324c52d1aa5178e83090130c9200f428685e308451b0e29690568887416481284430a5a416204bc68d012d1566428880e82af055c0328003099a024c225847b008e03e497c909d203e18fc2228895244e470446692ab213e18b425e84390a0a05e42ac852d20a9197629684439eda110a0abcf8b00e208c40bd92770006024c225847b008e05e40ab41b78cae08920abc065099a49bc44a833b02ae42ac82e90290a5a4c4419e834925de195c8614157899a49bc44a833b01e601947ca8157215e1e1432b902320ae4bbc087852d036d055e266863f24de489c46688951172470419d889311b64aac32e85e30bca055c14e86c320c2431429684bd2055055e03282250442195c19e87350a5a055c06a8c4c8e6b419464087349f2b18fc9379227119a224c46d8f8f263a3dfc7ca8f750f0a043c32e91b10bc60354361531984b6182a953c7110e1e10e2937c065095a110c2969060a11b489c99750538a3210e2817c63f0c264a9a815d02b0ab140b62fb86ac84bb1a4404bc09704b9407e3c290969fab193431186789f173e2c99a8f8b0126112c0018fd508ee40b484784cd00ca05e4829852d0886224444a8e2b067605ec846901f16220dbc988502d9faa3e2c99b80630126112c001926f11222254453833b2382024c23b844b02f205ec99c876500064c6491485550a161434811902d0ee21894978902ea63314b464090130c9e4c9433c52318c96018c0e9810f007a1fac06591b09fab3e2c3bf878321553e2e049844b1f1611dc98c8fd51fb648c432581791f8a14b42238895238205ec2ac850d1f754c660498f8b08ee112c0019319211e1334032817920a614b42218895238205ec2ac850d203d4c660498f8b0896000c9a4817902f649bc44a91c1263214b49a05319a026143498c534b8a1a107a9a4c0930896000c93788950676018c23b933982f205ec99c9059204a4d1e2969310a68b)))) (q (q (ReplayFast.packedGroup 6 0x3ee29b0c28121d601847b5901100b24d7e325820aa6bb0bd4179823904be488c86452b3a56648fa9a6c63526994d6e808806101ea3daa9acc6e106111cce0248732a6af4a8c8e690c8a6ab18d402990c2a547183431a8633254644aa9a9c04f0c660cbc0ff5351809a10ca9a7c77f0ccd0a060308f6b0502441407a9010a587185490b51f38c6a014c21c5135813247ca7edd2270bc50a0614382c10caa404414091330466088c8118fdb0ffe21ac89a922b0eca448419e837908060bd289ac841050d408e0308f6b0896114c961867a850340440308f6b0502117c7edc0611ed601640778fb91fb64324018807e9fb701847b5822b0506012c0fe8635217244aa140c287058219547898f0f1fb6432411582250446003436886cf07f217bc34881fd03fe0a0491d4fdb8c2a19948904117822e140a332c36911a601847b5845f0f0a499a268c5ff0bde1c7a143c28700c23dac02f8fdb00c23dac2688fb9005a01fa143c36911a63f6c89a8287226618ec8118664a69b014c46f52bd88e244ca7edc2871fb54ad6252858489a30a1c89980611ed611c42684b11962207b2268c0611ed6017c89a8287226618ec268802b009a44ac30992b489a301847b5805f226a134480884ad1132225c40188d300fe40440308f6b257a4d2607b9130a62b184c9a452bd850e44cc0308f6b006200cc01790c92256414431a84b3087249ce28c88ed226d134604a80611ed613440188033005e4324895905103324c5493084b3050644c48c1c1012209134604a80611ed6017c89a8287226618ec268912b230644c4259931520a24a643fd9227265e178c875908900ea4bfa8c1c0611ed6017c89a8287226618ec26592bd08893f8631d84cb24e5134689a8287226618ec3099183050e44cc30980611ed6017c05091350c763c34788807f0ff6489c2228447099e13442659348850f01847b58287220a040489880fb1f724d2c895803310ce3f84025804921924144310929100c23dac01988672673017c96f4fe180c23dac1439105020244c407d8fb9269644ac019886700be3f8403f50c58c421084911848f04be49627f0c0611ed60a1c8828101226203ec7dc934b225600cc99c886700be025489a8f131e1e1ff43fd88a723921b4c94790eb00ea431486486211fc14d2e313847311e14a4e028929291e301344785349884610842c884f3094221d644f8874a18b08bc862528f8c8a4a3a99cd33920214d0602480bca67301847b58287266f03d4882531d862e4c72994d32925754cd63108420a6531b4c105902b26514c7630f81ec850f4a040308f6b050e3ee4016931d226a190c0779011018e43ac95d932f8da6489c10585e326530a748e39088a64b11cc33d52f982860cd293dc4890d250a1e0308f6b25f20a1c015803124f64322143d31d00c23dac99290eb050e1fec433807e850f44d4322912125f24c74369902b0416422414e82ad05e24044141828700e6494a992d31d226a01847b580c72022219c03f87fb244e12b28a1d14306ed4c760308f6b00ba016487580c720212c46588812ca62f01fc987d22d0bc54be689a823321d619140308f6b00ba08e4864912125f24c3c105902b053a0ab4844901100e64bb2987c0611ed600c4424836900fe112c39ac4692256013439a486780c23dac4338453009a44aa5fccbf903cd4be689892f921d6031c983d01100c203dc7b552f980c23dac97c80f720214be6890809508aa44d432280611ed6017426584451c0e2264844884b036601cc967820aa5eb06cc0399248a58f0a7494e52c38c4e44aa960c46922554a8e9519136a503018422e8f6a90cf01847b5844b08b2114c433527b85060562939d2c30889460e8c18660a4df1e048995217806e099c91151cd807a0c540f6502b80ce0d148de4f8b8c6607fa701c03f08a207b48e6926696bf0bfc1fa836491c315a429c4815879245ca14dc143229508860af811e82b318a40fe410d907e48bc90c40dd807e18849488315111a1fd40f6406182f2422406e901100c20a6c7dc80410a5a04340ac90eb00e2380c0469133045a18fc22d91212192111c3c286151029056629680610082056488282a10c96088489988e11132212c292912091c314b42238151089e219e898912b0e6b189c47842218c96116c9408446821b112c844852d2022018408691330c7e111c44888a70e6a44c423a912b10ee088239ad01102b203e4882410da0220564882847901f244c206ec0dd211214b429d8bae81bb0a6c7dc908901ba4324086844b0e6a43ac11a912122661e1430a80690a5a18fc2238815a54a499a39ac44b00ce0254036852d0c96111c44c884b1f15043614d8fb922421e0c08641518a5a1154223410d80da010484480dd21920254086886910ce21ac8e486d311a21cd40a89133046a43ac03388e1041105460a890c88e6b01b419e834521d6380c7b69133226a185431d865e821b4324086833d0e6a0d14899823521d51cd6864806d02b2196c30a82411eda44d431d865f119e47240a8d21b044104361bb83150441037604a806d045a08ec89090eb2266019c32080dd068a1e1442386d30676233490c912b23a60434987815085374224937901105362d7c39a912b008e05ec8909051021e00d490b902b21920c540f3883b102a04b4282850f11be18c489b502b845a) (q (ReplayFast.packedGroup 6 0x9f404d90c9224201847b58281045e43ac325886720ae4ca2433c28104fa026c0308f6b005600c4019802f005a432489590511f7244840ec822f081e025443390eb102e4224039914c8a7b112c82b80611ed63c4c03f827d0a7a11cc898809b00c23dac01890c90472460a789c27d0a7a026c14080611ed61fec3698f13006200bc01690c920a23ee4890822f012a43ac292908900e6044c8e94f138ff61b4c8998f13224144ce82b8281050e0a74167935f21d53c4e13e92850ff6489c369809b0896415c143864d05021b3c36885ff0d223c4c864822f226643aa789c06104fa14f43ff886b0ffa472404d86750ce60a041438f131e1e078498e823f226e3db419e83f92542146482883150f060dda950c71f0e320bfc95052858ff6489c369827d0896415c1408287018e0b1487591212267192c292926d088e44cc844453d84fa026c33a867308960a1c326828100c23dac8958033250a441416282392242432431086cf0bfe49bc3fe88a72392108c98e81ed0a0a14f489b528580c23dac895803308960a04942807500e643ac844864b261e4aea942d12b00c23dac019828101f63ee404a92bb0ff60a049428286a577112c937d05724dd4a167ca80e7059e43aa939c29d22670cf429392a2a0af018402f8f6a84fb01847b5805f04f9199608a830884fb1994864913300c23dac942802b006600bc016912b20a23ee431a827d24e6237c8f984b3090109f6899863f00c23dac22f9285005a3ee413e829d0502025446980e700e6415c844427d850201847b59285005a3ee404a80332256103c0179051005644cc22f863f0cca43240ec828704fa111c44a88990676212c40192e321d601d47b68029067a044c02d908884fb01847b59285005a3ee40179051006644ac015866521920a041438f131e1e09f4039852d211109f604a8635081e0764014811502660804145827d07520b44073528580c23dac899845f0c7e49bc3fd92270bc64a127b6c0751ed94a16899863f00c23dac22f926f0ff6489c22385270da60a04844928521d649b4971833d053a4a8e0d9814d80e60532942c281050e0b3c8e38280a4df018403f8f6a8ccb44cc0308f6b08be00c489088c90c2a19928d8c2cf01cd408e41e83691191404642b82b4901f0ad442c880e911f0ffc2e887c881370a1c140888f00c23dac04d90c90062236c875805d25760a1c14088db21d6192c44780611ed601749974bf98b921f22447c0611ed6117c89982870c9a408a04dc28700c23dac04d844b08be44cc32686290cf5221e96f929e865b00bc94c87372161026e0308f6b0136414401782870502236c875864b17f240448b3829d065a007c447432d850e0a0446d90eb0c9601847b5805d01364144017807f0ff6489c22385270da649b419e901117f20cae0d9817283731444942409b813644cc31482870c9a2fe40308f6b0502236c875805d009e07fc80883250656044c0dc87fb236201fa0ddc527067a221a0dcc113050e0a0446d90eb0c9601847b5805d1e263c3c369922724da082c223833d053a149c0b981b903760ea4348927481370a1c14088db21d6192c5fc80611ed601747898f0f224240449379051005e01fc8b387fd0ff60da414e88a70da6489c46992a324da111c19e852725a244dc196801f013606e40b9432d911e0a0204dc00f01360cb40ff526f97f20a040308f6b26a6044c89b877b0c2245048d8c033005a44ac7dc809523a52fe6143828111b643ac32580611ed60174039908917f244cc22f90571092082c14e80e9034e49bc002852d236149be0308f6b08be192c02e9316a0af225c2f15011850e0a0446d901121d52fe6143828111b643ac0399089001a18a40ff830b224214941a2884710d60ddc3b2922a91b701d446d47358c821e1490c42818e6a2fe414090eb02ea4046890881721112fe60308f6b25822fe47dc901100c23dac82b913326964d2282bcbf91f721cd414090eb00c23dac808847124de03d407b91052262066425980c304be0a0c864803120ae230a937cbf91f721cd4028901100c23dac30686150c22432489b832f04020a0c99b43758bf20dd25fcd01100c203bc7b5483b805e11a494847358e6a4c1c898473590762fe482880611ed64484017901100b24d6c88280ef1f7249bc03f8735257949be3fe91c900c23dac017926f21920c5490d81ed226618849a5912aa4df1ff471580611ed600bc025926f225618d4259925d018610e4185818f0a0a04ba937c7fd2392229c0308f6b005e49bc306862926ae11ac899526f80961ffc4358403040207f4185823924de0dea41dcbf920a24484808930722624d6c882825f080601847b5802f01de3ee414190c9062a079c41d883d10d60da41bd873524dd2fe60308f6b20224d249ae85e120a201847b59121050243ac017901100b24d6c8828bf900fe459c3fe829d23920bcc12f81e721920a0c0778fb883cf0c540f34bf9a6b64414828935d0c1a01847b59121005e4044143844b08b644cc32687350cf61ff43fd823923921b4c8649361062a0a745fc535da0a201847b5802f202201649ae913326c611c403f5363850243ac9ae91330c8201847b5836911a6117c330535da60e44c49ad910520a201847b5802f20221cd43fe87fb23921b4c9ae829d26c11cd60308f6b00b201fc077844b0e6a) (ReplayFast.packedGroup 6 0x3a5e714818d03124e7449b8f05054a038c7124937a73a06340c480ed031606344e381db0052103c49b4e299c524e6c6f7499f8486125c1c883a3052e160c0c583990ae20634263840f0052076c16a8997138e4e74714899f1bdd38a6133826b1cf5271e4e382a505423a5a4e3c5830af215c42bf8e09054638a24cbc18d031203b2121c49707220e8c14b858303160e642b8818d03123acc6ed8eb71cda090c13684c7081e00a40ed82d51cfe4e74156883f81da383224bc39107460a5c2c1818b0ae206340c4883f1d66376c4908e6d04da090c263840f0052076c49a8e7f03d620d4325806b0da6082c14e80ed1332036c70642439cda09b40c5818d2516125c24c8eab1d4e103c01481db0bea10d423a84730486256a490cddb1d660e441d182970b06062c0c38571031a07648e98029098e3a9c24c8997014e24824cfcdd71b92375415082692739266e0c5818d133d20fe41f839107460a5c9cf818b031a266c134826b1baa0764014826b031a062c1348dd523a615c42c184c71bae0e8c1cc918105a637244e382a10d3226da4e3cdd707460e441cc857105a637241509197138d267e0fe81d90be600a24cdc39107460a5c9cf883f133e15c42c184c72302266a945c18b031a26544cb80289b1f363c24b84931bc5363e6f384991da9266e1d1818b073206340c482d3273a24dc0148999126a363c4ca49378312266c4cb89371b1f036c70c84991b91267e0c6818b081e00a430185fd073246049c586ce914b0e8c1cc86cf23020b4a41fc39107460a5c9cf818b0af20e640c68def1d26229401481d90bea17f43018e7b04ce256c6c78edd13324a2c4c8843b107e267c42191c925863be433b86cb0e821f22945c1d91bde0e441d182970b0615c49458995098a11cc23a8242a517061c054890c9b1f0e441d1829703b239ec6f78267030e24342c18571082a131c4c4c0a9132920fe0c681890c9601ac41f48a587220e8c14b939f1d2637bc35c818d0312103c76e80390c9601ac4528e7b04ce18849118989106922962f981fd114a3be411d93a293131b4c41fc83f259d2296749806b0c96103c76e80391b1e0e8c0bf818707321144309928b1116225c2118421257211142238591092213cc2dd8871114a135c06482a105a6244c0568988a51701ac325818d0312212494592cf84164b3c712539f8b06062c2b8818d03b600a420785f3098e4e846f7939f1cf607f49d2c22d274703ec6dc539f830e099c9cf53a18ae2160c20784c7257e09a44d252bf8be6103c0c392bf04d64e7e4cb80a9121d4afe6f18dd50c3207f4116822f1b2237ac019846b00be4afa9cec18b031a26244c38028a73709a46ea5399831a062407a80e51b9123062d383cd11811fbe29587ef25914e5e0568194a72b08441235393882614da9c3c4db0b1602b40ca8f11270d4e46316862b0a3521f6432887ca71f1e8c9c6c68f0b094e2e0ee81db05a54e261979374a70f162c25053858e0a1c5430553838bf217b438f53818b1e4dfa1c0c6312526237c05b81a484eb15ec2ba853884e309d41c08270a6ff0eec0538194a6fb448c2298f62a6f716a4384937987a61ed289ad1350b094a562d79294a6ef04ec19b536d875e0b849b653758c6608029b9c217047d4dc61fe936f8e820b6e2e687c885af0b6c1cb82d6a6db0934139533784220d9a3aac755266d4dae09e851ca6d318a41005367a5e609129b2c5c926c70ff48da53618d7e0ad29aec89f105d240635f89010f7d4d6e37a8320a6af140408f5349878e465a99bc16b06c94cbe2e69200a653028413753178c5e07f2983c26106394b8e37286648363036c0d852c1a5760ad295ec7430f914aee418885aa52b0f4c8cb44a1890e1282942c70b0f694a0631592ea8bd71fc42f551838b420f442e483f9232e1f248da86a1230549be3849216a45b15ec262521787a2482e2d087b4a373050c28f41b187c616fc0a7872b036246c61a8918d90ca20b28c1c65323f145ee27e811ea29b04ec19a513783de0cca899c4f90a6d44c624384d6a25701d40145121a372135a882c65322f543ae3298758a1930e74149508989f2146a82bc3970525414605082949f731cc40a7835086270c4c13c4f6b85f609e279cc3b50b2202b40cbc129032d3c4e8bc886e9e23227c4114f0d80a24a52433caf3015a29e2407c21105a514f606d8b6c868302ac06a82e3035e482c143c80b105d0a0602f806b00d23ce213ec05d08ba192c03f922d088d079e31092168347143401e918d0845031e98e83172285026e0248147030e068c2c24061813609f4063864b21d608cc882853d00c1031e0f38061850201847b58f132112031c88280fb1f7202540f0809b050e08fc03a91b0818f0a0413e80c7219243ac89087fb0da614920f3c1e71e26219c143828120ae09f406486b91e1a3c4403990c90ffa1fec8e486d3244607b429e83b5220a031c7ef90eb22423ee4936820b061a09941a0880e8a7b0a1c14090c90ff61b4c89980731e26078404d80611ed60b7c07d8fb9012a03b40b18f6d047d079e0f390511e2614f4310861f22564a4c89b50c9a502219c93741e7a2424a047898867050e14f482b827d00c23dac18a807f0ffa1fec3ff91c90da621ac0f381ed2266097c30690c9080610141799104a19319341bd87650ced3c4e0308f6b08ba))) (q (ReplayFast.packedGroup 6 0x4ae695c80549d773aec02a8deb01f636d29c4c04f27114e8632686caa5ff0e6497f48a58c9a22929cfc50b12e928263c1840514113aee22d8ebaa737119c6d752ad8c5a4ab29ccd1811c094d3e8c08e18844f01ac11352ff8f921b2a75dc0550316063475d92ff1b2236bc8e98da125864724467934ea5ff1dfc02a939910262322956c4b125d5232601688c89d7701543bf8ebaa047017c2234ebb8c26062c0c3863f0cc6416c46788d3114e47241b48be71b22366401c81e708464a7c6d085051b82013c197814697cf00cc4644a8b8d1248e202ac2431bb601547578ea10f0a2a2c6d3802d08e223243fe8369114e47244698be7081e3a9c714c63f24312f9e3c28be71d4e184c94f8735243238a475d8e7f0c7218ec75e862b0dba076c9568eb697cf062c0c691d317ce39b4014861503b6198c3208e7e951701547578ea10f0a090c81192ff03b2076c7368e7f0c2a19043318a8b11994bfe02a8eaf1d42090c81192ff0f0a062c0c68029081e3a9c309817b02f238e472b852d03454bfe023804500863a9c73680dd1c71408e233902325fd4c862968a1a9433062c0c68a19143600a297fc44b08ce11b4967cea71d56446e316883ea047011c7534e298c7a1db43314d8f8c26185475380531cd92f9e02980511cda486c71c4a2f83160634302911a907f12c421a40559bb6160c0c58571031a01545f38029081e3a9c41f8eab0982125475585790ae2177c2ec8a2e907f376c0c6818b00aa2f9c014840f1d4e00e430086c50486188c1d18391089e20fc1488e6d0d6218842478421111a200c6c788c91b4d363e0c38479123a029c4c9483f881e3a9c01c883f08f2369c0c6818901de0394706483f889e19ec33b91e9047639fc6d3806b107e01fa5f3cddb03b239b401b839107460a4430180550d8a090c3118be70d62123c6c78eab244a11dc07e8da69b1f112c0ec8e6d08e63a9c3108a8b110a10825f3c1db1cfe0764736839107460a4430186230316061c1cc8571073e1abc33b87b50f0e1c243858ea106c63af40a383471c720c544e54bd18e121ed2545c1db1cfe01ac325818b03121b4c91385e3088e395c2938173067a49b2362c18b031a1b1241fc4690ffa1fec453922725b2498c75d87871d79186e2fb86b480ab186c753802b0486188c1d1839100aa1a2441f8da7008a010c1488e6d1c721ac4310850d091e109444687f5239a3a8241fc0550c9a090c3118013002a1a24305861b1d4e00ac23488c900be11a43fe87fb114e489c96c92c91d761b7475e40558c363a9c5e88da708d23adc01582430c46376c1d18391030e15e41cc8055009e0a44736862111921ff445391c925b21084211922303da3aec24780ad0a0a0c2c35885ff0e3e46d43c38ebd0f7a2a2c33a8ac480ab186c7538bd11b4e11a40158ddb07460e642b8857f1c72015428e850d11921ff44538fbb17ce08bc16a883e97cf061c0548a8497a3186c75382430c46376c1d183910ae215fc0228043052238e428e850d17a211e45f3865126412f9e75b83a3030e0e6473f82d5132e38341568bc5014e2a5a5e8c61b1d4e010c71c850d0afe15c428e8ddb1d56489424a8bd1173120fe0c6818901de20fa5e8c3a3073206340c4823505aa038c0798e0c8c37090c6ed83a30722014c14880471b4e00ac30d8bd10ca2193c73f8ebd0a5609f230dc0471b4e11cc30d4bd1808e369c02885710afe186c2588bd723d61acc546c7090a3d186e07e8eaa8487090c30d8eb31bb62a3475380471b4e11740238da700a639b4015902303d52a3630d8ddb1d66090c0158619151a09b47368045009e369c71c8469267220ea546c5710b061054263861b1bb63acc24c824307220e8c14b8a8d009e38e420a939a951b15c42c18415098e186c6ed8eb30932090c015839107460a5c5468da71cda126430c81eb107a222c2298420951b39b40218e39151a0c547504a8d87220e7c5e8461b8c3637bc07891811c49238e0c681890c96238c967461b84860e441d182970b0615c42bf92b91b1e4bfc02380450086131c28e8be7151a24dc71484790c363b62546c26b09322fcc54680f1230237ea5f3c571008e160c2638d8f04d64e7c24c8be6951b061c5468391073e04a45e8c33117a14e7e02384eb1c51186e30d863f08b64e7a5f3c5830ae2105422784c717cd4e7e7f281eaa5ff090c95c839107460a5c6c79181257f03c46ca50b1831a01940348d9525fe3672714c0ff1da9363e01585830ae2364402380450086131c6f18e291baa372c8588deb257e363c6e58de3273715c42bf851d0a1a2fca95fcdcb1bc615c42bf84790a3a113c2868d1ea163230c41e888b21614ae607d93989be71f4c605499f831a062416780ec9337039416c4937926e014c0238da0926f36bc0228e729243460416c44978ca20892121c39107460a5c2c1818b073215c40c68497048607640f091d31336248401484c7126e267c13592bf1be6375c16a8e97854627024cfc5710b06131c1d18187073237bc78293a505aa3a4c15189b7015a244a49bc39107460a5c121818d0316076401485710b06474c26381872516243c95c839107460a5c2b88583031a062c12191d3098e0764014892103c2125c1cc92bf05aa24da121c49707220e8c14b818b07320634121899f1c523a5c16a81db134a00a295cc0a91bdd) (q (ReplayFast.packedGroup 6 0x28460428eef1c6636e4508805526963b742298b8c942302147778e331b72062c0c6918109d613bc738934b1dba114c5088a13005202e40e682f69ce3160c1d1818b07220e642b8818d098e474c31393250532193432882dd05e138ce2c185711c66200480f8e41898e13aa719c3a30722061c0c6823b047a01541498de7808202f2042c18b031a38cc6f78e871c4a39c4207804d1dfa133472080851cf200a40468a11047a379a73cc0851dfa39047438e25099a39c41d1839900e23a4c73c8ef90c4e239478282dd055a115461d4e799dfa01bc73180711d263a1c71284cd08ae381c76540859d0e389426685791dfa39c42bf8e79274a01bc0428e630a6e14b45d14e7988963a1c71284cd00ca3bf473884771df218fc2228899109606240ed89491d2603541054e4189b238cc6f78e4107460e4473c4efd9b723a1c07b8e249db3010405f4e7189b215c42c184bf1d0e38947198def249a01047384e87a30201d47498e871d66062476c8ee1858a03a276cc64b00d646040368db908b2062478284cb258e03a2747c2e912f93a1e7208e331bde13641d1839105be39e61498583030e15c40c680c3017a013425f4e419c6637bc26c8583031615c40c6804b1c8238cc6f78e791c4a3a1c07c8eb29d0f012c0c3818d1d0d39e67198def0096061c0c68e791d663a1e14180bc9cf301b40808db89ce303dc6dc4e41a3a612fc9264cbd857e32f2719ce3301fa36e2719c0f317b638926ffc18b031a4e9a6f3c4571df137462e281ae997b06340c4807501d92f6e036918096cf15e41cc91b496c7132c7554b5b90f6101a554c85110fd2a165428aa901de03cc6d94aa99b2203dc6f34a859b2a372407e8e1c945f061c50cc189039d285620181ce939b0d841a28b66936f195497349938d120e641cf86231faa48e439e836492271d0429a48a5914a244c4c980f101ea36424c9c91300aa264c6c88dc900ea01cc6eb8dd11bbe26ce22e88169327244c45280fb1b2a015403a80730af215fc29b88a501f6244c6ce852d1b46192c07f8db300aa015c1d18391030e0e641cf8dab06c20d142928aa91092029c054889717b632f42238297089e12c46d74913914a0154037807100da244c296817b132603c47098e0902a637ea4c9cddf1bae054c6e549139ba203c46ff48a580aa0e8c2bc83990afe376c4528e0d01de369c03780711cae0b4c29b852d1225247658080d91669244e73f8e5707320e7c0c48ea106c20d14487cb1301aa307a452c06d00ea01cc6d38e7f1cae079e016810d8a5a09f202ad2bf114a0154121883f01162a1202ac243114a4afc41f8a8507220e8c02a829103e21b140f981d9145e0434351860b047608b40f781870af20e641cf857f031205e40bd91a5121e0d8429b8a15123a250c4e689df143204a40a78e2e80ab090c45292bf107e2a140c5818d00aa0764022822d047600a40c3857907320e7c2bf818902f2243c1b08537132624744a189df1432029c0a78dd080ab244c086848f0486229495f883f00aa03c44d99399269e00fc31093b103cd26ce489805501e2229495f8243107e46042278e189227090c45292bf107e378c6ea844f1bc605ec6ef80dd1b95043612188a5257e20fc54280870219243e227845b1db104360c5818d021a17cc2fa8028821b090c45292bf107e2a141d1818b072206345ad80290c02043411d93a2821b04340c6818b16b600a412188a5257e20fc542805507220e644d992eb122608b4206890f2752099c73c8e7108a2265e20289fa921f061c48780a92515244e1d1818707320b544cb89c712264e7405689b6936706340c58b5b00521b1412188a5257e20fc542805507460e441cc8291045a2d8c4d98e871c660b5477089970546390470c4b6387460e645b18e8f07460e6416a8efd132e0a8c7108e4189aa26e24d9c3a30732390416a8997138e11444d94e418d8a38ce1d1839916c7460416992e6821b06340c58b5b0052180412188a5257e20fc542805507460e446f186b1052208b411d8dd71bd6377c320806b230237243c2810c96b7090c1d1839103b2180c9d1483f8c5a011c23a883e950b01541d18391150a0764148895b16b6099c8c081db1bae0e649c58dc9054225725adc187121607640538dd4950b0e441d188a5276e011414893b300aa2a14021802b030e2d6c6e58e4104ce4b0c2338a7f107a02a4445933496b715fc2b880430a3a01145ad93a908ce14340448b8e96b70e440c3839f16c629fc094833116b52a16021804500f6061c2b8857f126e3754719851d0a1a2d8c0538a84a76f062c0c6897f005129062968a40a76b035c6e453b3a76637ac02a918101e238829d9d2bf114a015412183a30732188c23c867b0c9a194416a8997138e2db29d8d19308414ebe30a8fe4a7534ea46f153ad82d61d241b253ab8d124b829d2c18b031a103c0238028a57f4e9402a9181257e03e46e452bfa57e4e925ebc3a307322f5a9d4c2671ce54e9e0ec804500514e966f3805501e2460470e53a385221ac295fc0ff00a94ae637e86e89e1b177c20681ce9d771bf43da4bd785aa265a452d2b91149248631185710afe12c42398f0d08621ac435985f7151a2f5a452c055114a36441d183991242265c95f499f9b560e441cc840d080a30ca452c05504861a2475d88a525723644078899f1b29) (ReplayFast.packedGroup 6 0x37ba6dcc28f0179363e0048e031b1e123c6dc88a717d604046f74e038096003412f8db92392230c07a93989b73017c9654d8f830e030a445c187031a36e2231c05f0012061c0c68db90012061c0c6888b017e264405e848f097a3aac12f828f1d4e118c736888d1b1b1fd4461488b8c7e3634050817f030e01340258d8f1d4e39b470180c304be230c41a883d244e222c22284470842121c2dd84dd2629380e0268ea70c7e002425b8eab0c2e4b5a6ffd24d1bdf12dc25e8ed49b7300ac01980311d4e39b425e828f018935de8fc857907321f22687c63f0bc52fae309842097cf38142568e7c964f12c48e54a11809628424c9c52b0f7a35da0fdc64d0d12188c1c8839f03b2010c142804f002a07ec35793850669088e32892770582007403b899304452c46029804295fb32f46ca4abf99d635743eb8d589483195416092e6942318bc14781fc932312dc92648e38d960b7239bc2ad09aa306c57e41558c461ac2042c3910ae21acc358862b0f6901f60c5818d0c02180c01440618ca61b3a021c285262d002600480851dde1cdc6dc84791df2055476e80611cf618842258043114e233c03e9266808700240428eef0e6e36e423c8ef902aa3b740308e7b0c4200fc225818b030e108c94885051c92010c0a3830b1d961e14701473780be055476e80611cf600fc004844b00fe002403d815508fe3b740308e7b0c4200fc22583910ae21ff43fd88a7244e4b6421192631e12141478786250dba1e1c4c8424380e646020f3c7372531018603080451b7200340258e8680c3055476e80090896021477781e71df211e46dc803300be090c0309353047208bc03f8eb31d261fec55f86d311c50186004844b03ce3be40428eef08f236e402f82431c92055476e850d00c215fc2b8851d0c520e4476587ef1e1e1b744c8d1970e311fbe3b887ee80c31d943c387ef00c1090e0f38ef90012021477784791b72112c0aa8edd1e124b64446880317cd079e0ec81551dba00240c585790ae215fc0c681e71b72090c784851b0a16264404181770052398c9c98a409323090c784877902aa3b7431f8990848700240f38db90c7e055476e8ecb0f0a090c4c8d05b1c91090e045935283cf055403d865b08fe00220aac0851dde343c0428eef001211d46dc81551cf606340c591d3005a017c2398ef90c7e112c03f87fb244e178c73180731c8105560428eef001211d46dc802d010a3bbc00484751b7211cc77c8615228201f63c28eca8013090c0f380091c4a01b450840358c3e0c6c588400983ce090c0048e6300de2842004c15503ce002476e80851dde01f47198db91bde00d44c8415584862c9c6dc8beb1d26074c0048edd00ae02147778e331bde02440bd8ecb1c9214b41a281549a1f38cc6f74beb83ce090c0388a1188ba36e20f3c24303ce01d45f58e2483cf28446dc80091dba090c0428eef1d262fac71280731c66398c0f38dee97d728446dc8b2780123b740428eef1c6603bc6f74a118312090c02b85790afe01b4038806f1c4a3a4c73185370c9614b42f18b271132035493f4009848628440388db900123acc03a8e70942300241218a111b7200cc7598e931b722afe0868e6300e639c2508ce9300123acc2278243074615e41cc857f00da01bc71282d31cc614dc150852d187d00262278243001236e4036807100de38947498e630c9614b42f18891246226460bd8e488013090c0048e930066113c02b807f0ff6489c12180771cc615e42bf852d0bc614dc31f8b9104663be2004c033089e090c02b8ecb00fe1ff43fd8369114e1b4c91388d325b2002439a8f091e1e3be432786dd0f0e484a48dc30b028d090e5088ef912363b742338dff1bde4604712824301de36e2121c24312363b742b885831bfe131c6f783a30722061c2bf8043008a147472482990a1a2afc68780ad17d5090e8c0891b1dba284477c8e2508a2246c76e8dff048637bc0778db9011a08dc0bd8ecb1cf60374724491b9bfe37bc5088ef90746062c1c88187031a103c8e982991cf200a422d891b014e264273cc0471b723a1c6ffca111df202147778e331dba184c0c3818d1bfe39e477e848f1e0a02f412f82831cf6407e01f8fd5a66a22343fa92229e0b39e40428eef1c663b74309802b0082108499c8db89dfb39e40428eef1c663b740c3818d017e01040248db91c92017c1964e33809a38ca73cc0851dde117c2288db91dba0104719c4b3249937fe5088ef9010a3bbc5f484b31dba114475983a30722061c2bc857f031a39e46dc8041017a05e41498e630a6e4c846ff4be987460e440c3818d017e030c0258292942302147778e331b72284477e934b1dba114c01991811c4a13ac2478be901ea3aca5f4c0851dde4d2c76e82391cf63b2c99a919317d13bf60428eef1c6636e4743cdef230239060778e24942302147778a11031a06247438e411dba189c992864d1e0a13540728e249c83021477785830ae210547204e87810a3bbc5088e331b7215c42bf934b1dba114c8c08e2509aa3c14326867b0c4a3c2428d850b171d2fa63108187031a488c8e6825f26823922508c0851dde0e8c1c881871c6636e45088e87046608e47498e7b1dfa37bc14c845d157a029c5f44efd80620214777934b09d63b74247845325664cd2743c0851dde38cc6dc8eb31cf34604738c0f51c49))))) (q (q (q (ReplayFast.packedGroup 6 0x6e60dc8d98810b1124111844b00121a240fd8db5042629049738da3058a090c6bb8d95099a20d44428db3006e4ab404283439b5e123c25b8beb0072364201bc1fb1b6a084c004825f05120a146c88da1006e230a121c213053a0b046dc8da2844707ec6da845b044607ec6da824303120024344862b0dba232c8c08d9521620d0c4a180d714250d0e0c4860b247225046d180d701aa3922121c7731b81088e3b28009048618b4111424380121a240fd8db5042636bc9cd861324ce23346bb8a411b45088e20780090d1207ec6da821307220e642b8839f08b628845c991f911ba182c35791ef05d21b320fdc009072215c431182430d12193448381fb089619dc3c387b5089e11543568daf096236ca0fdc1fb0012090c32686890446368c03592431c9107ee0048213048607ec6d0864d0446368c035862325ce0a74162935f1b2a210c26691c91b660d0c12f82e911164c946d743438486084c004864d25ce0b146ca84cd1b66088c6d1806b053a4d7c421890703f636843448623072215c449086af1b5e1ed41a1878711e9241e121864d08930024344857925fd090e1118449048636ac6d1857907320e7c2bf8d9d06c214dc1a2852d1999118e2988ccc889336f41118da30c9601ac00482130c460e8c2bc83991b2a0b74156890709aa2dac9af844b0472212444b844908c6267c33b8c530c9e37143e6872718a9267e3c389918a563712231cdab1b420e441cf8dc106660c5c60842238012084c1198cbd044636546de84d5174907ee11c81fa868700fc45391c9266a222c247825f02a9084e4cf8ddb08c626446d98bd71b2a369c4528009031615e42bf818d0312133422a92891b46076c4e38da1068636bc207804d005201dc6ce85370a5a2cd45d18217042637fc60d43439b6611542bc857f082a11f46d580dd1b3205d46ce85370685267e6ed8463132236cc5eb8d95114a00246da846d09021334032863f0d8211148468dae9323118c6ed899f1b6a0024452845b0c7e26440268d8c933f00245eb83a30732267c16c868927160b4c70184631bb6229425b8da7074e160c0c583910af215fc0c68623138e4d2c2f486ad1b4236bc12f803f089e3454282850b0a1a37046cc8049013636ac20680290e1628224cfcbd708c6376c45280091c1a26dc328899f1c6626424cfcd951b4e36f4152899e936f38340ed8e0308c6376c5eb8d951b4e22946da89b71b7a0a940c5818d08b613544dc8c3b0052013423f49b79c1a26dc0044e0d88c6376c5eb8d951b4e00246d182a100c64d7c42488971c1a36d422d8907259236f494d8dc49c1b118c6ed800917ae36546d18063114a4d2c6d7844f120e4eac6de4e03914a002400689909bff0a7415282a11b7a26dc6d14bd7914a00245eb800d1322118c6ed8bd700e6367403a8da30c96015c6d981511132212c2928daa9bb7376c4524def8c42407a6edc0091bb626441c881870af20e642b881891e19376e006804100a936e60358e489b1f01ac4834d8d9b5e184c00484b7030e2644061804b04be36847f2888a9aef192c03586d32486082a4afc405140d222e01f8621244520f60c5818d12ba257c014446388ba2294004883d08c600c4019888b1c0639ca445c009107a20160c3818d1b71118e41e8009114a264423188a5111620146bb818916c701d492449c7845e2842402c3a30732062416a80e91aed118e452888b0012118c3118689138e1ab435784b7051e201400484b70c9a1a24367829d16c60b3c6bbc1011bfd2d8e00484b7091e017c0808e8b1bde4d7c8b89334900b01ec0808804938f0024452883d030e063405f86ab0179232e00e9240911720f42318009138e35dc7558d8d16c63adc44580551b1e232a445c0091b1a222c41e89c70d823a9c0048187031a02fc05e848f04be0a3c73686211fa92d8e004888b1b1a35dc755883d138e017c0c3818d0c862d8c07e84451bb603dc44886c1017a383445391c91d4e0a3c8628e6c9b1f193c00d801d1d56188c1c88579073215c4344860b0cee47e42ef87390bb210348fe488b805a222c6ed48cb9d7a03dc706807500e639fc4658e569b1b35dc03d847d114a002441e8e029aef002441e899111492f9e239911a938f112c2298459259d20f60068055009a271c7538469001a015402489c71c72012c736804d1d4e00ac02f883d1d41271e0068055009601340158009138e39046bb805f1b1a363c70e807f107a1fec9138be69c3b03d470c4d8f801a01540248d8e9b1b03d4709483d9c3a49f441e4d77801a2f5e6c68054938f118c4e38651001a015400486230d1235da4e3c9c7001a015400484630c4638940068bd701ea38224e3c00d08c60024101805d08ba398c5eb89c71ce21fec369935e9ce300ac03f4e63801a01543118e258d1219346bbcd771c493926325929c9aef1a240098015072215c46bb86ca9c83003402a804d0896390422984591da9390625b84ea9c67004c00a8623072215c434486cd1aee389635680b90d5d387631091cc88c7118c2388e1c88c7118c70ec8a51d5e062470e800d01ea49247104e1d801204044c88eea9c0712f49264dff81ea38726c7ce3901ea37ea6c6c1892491118e45284631b1a00ac01981011bfe00226c6c07b0012061c0c68d8f020202fc4c880bd1c06097c147888d1b1a2012701c48f17d6) (ReplayFast.packedGroup 6 0x207441481aea0a716b40d2502f828637fa73fc7531cfd407e23d804709013f9616a8f0905b13f861fe879f0ea61d347874fd58fba2b5a787d17526320ea258accc501ae2c52786c3dd07b22c525e3c2e505ce2f1a0acc04b02b13bf61ed8efc9e1301d49774f058fba2eda77ec3d918413be6465860b0046039a777c3fd234d3bae18183a89dbb03540d74d37829e06a2567cacf0d8a34da76ac5f10bda1d7a627cdc506712cde59b8c4f01ae2c0a59bc0d501b22cda765d149080d3af603692529d6f013421c4eb38dc6182a757c88f25364832463c8c703d13aae06b85c3035d3a9e1738c029d43223c030920c8c2f0f2416f82e5176a31940f786169d271f746bc4e8b828a0692743c6c90c1539fe3a6860a9cfb02ac250c4dd094136ae34c8daa9cf702ac0834e7984ae49ea739c7910f1619bc32e4e718b7e06ba731c3cf01760a5a72bc6c724f5392606b81ae9c83095c3494e3980964192719c14f1c4b16fc0d64e1d8af612fa706c1430a41380e2cd937e9bff109c2904ddb879604ec9bb8791034a19d45084dc5873a0a626e0c325053136f614a829904a60bd26dcc1e104e136ce39e87470c1536ae05582729b4f0ad442a88789b4707bc124461784a60a4a1a0c3e70681115e226861683f711440fd412d807604b204dc22d013501f622b807c9b4319047c84d9d87764e1a196c4670659366622b8fe08453119c114463b88a240ba09bc051026d0e0631883808c3f18ec95540858c3e02123aac3f90ea9364604093729b1b0f2c8a64d8b879244da264c47109911fb6313932482a301a40a84185830a1fb2088c18502211b6e3cc86da97d70ba45f54d7787762f5a49bc3cd126d23d61df88f49a2b01ac9af4d1388d24b62194c06925050bf631782fc822b0ca408a417f8c6205fa65ec053215d30ee2d793788bab11dc2ea4c1b80a64972608c3f324024adc3e44beb87fa1b2410a917c97af16649cb4ba38b32426c9cb4b35a3961b041484afd879a050c38b8334957b08448964a218b920fe43e44a13875e0b9c2034381886216b41c04a098b2a4dfa362c5990d89271e388851e821306bc1438108901f0fd440749b9890e16442b349b78ad215cc4cfc7112371250e0b183f706c124de38587b292430e741c681ef0525246e16a82d9012a44aa483c3c921920cca47ac59b032923762428682917f0fcc66c48858e821e2a433c5a926d5201635591fa8ee704f40d246c581520652341c5c30f921f141eb86b9224206ba32ec73f25f512e662082e519b112ae1ff931289230e1c1ec83a7080d11261ec82e1049a101c1c483a7867e0aba1a1c0712175010e022823700850bf6025828f0401090e25584b90b09088e3158a8a83f700cc309863f00fe45043fe87fb114e489c2118545204507b60da83fd01d106e60188615228104b6287831b0259045608a935882ff014482940ed8cae4bba04dc0710cae4d52042c31b03d901f60358fe0806f07ec6da807d0c72021402b845b013603b493388cf119a00dc36992271b66111411184cd1b7a365432a865300e6368c6e292791b3903b604d81fb1b6a0024042845b00ae01f42fb85ed0426184c30a86111b5e36846e0828516221ac41158dab0962368c17e8653235e371204dc1fb1b6a1e046d5408583f636d422d81fb1b6a01f4362817f010a084c0768639006e210c44888cf088a111c331809b230236f426a8d9482ff184c30a8936813719543298da31b8a1cac936403780fa17dc2f681fb1b6a002445391c9068600dc35840859b6607ec6da8457042603b403e86c5010a026a076c06b00ca2bf46d14085831a062426584cd1b7a02146ca409b805601f42fb85ed0c7207ec6da8009030e111444888a7239200dc358848f17d636bc49b8051085610bc30a81ed1b322af40948d12810b0b14076407d80fa07ec22d8db480fb07ec6da80851b7a18ec004818b030e063404d8db303720bf46e086110cc2233c8e4817f1b5e103c31683a71b42088c48d802900fa24a44d182430d610e9e0fd8db5031606348e9822380ae3f820bfc1fb1b6a18ec3088661119e229c00482230cba36846c8817f100906e60fd8db5042606e400442fd801218ac6de81fb1b6a36cc0c385790ae2177c3bf85d90892349c6bc8ad5119e120c8e480371806090c3598d3f0e1202b421c804d1b21090e25e80a71b21026e0fd8db5010a36f431d82130012026c0dcc285006e4ebc6d0417f8056013c0dc409b801202146de824303f636d43b988a706861ac434186b30f4a239c8e4863b1b160e9c2c1818b02fe061c2bc83990afe062444288cd244e23748da877f11ea184c82d8d99271236840e8803f1116487c5f5842303da0ed417e85910a0a141c185809b1b220994056886709222b7c2e283eb117d23d60fd8db5001202146de8773114e0d0c8e482430d62221446692270c7636bc483893700a2366490d8daa91bb07ec6da8dc10ef207ec6da8dc10c2200241a1863b11ea36bc46e8907123700ac02881ed06363662483c07d0bc612b46ce80731b2923d66e086110316061c2b8857f082a142c82d929f0a361bec6cc802b123523766d78da1126e49748f9830b0a0a1bea1a1c4b1068522160fd84491b691dce0fd8db5119e11263bf91dc848707ec6da863b001218b4317862b1b5e36846e08223119e4b5a111c03f2605)) (q (ReplayFast.packedGroup 6 0x497405286171af6286456a4db98d921b1c8fc4a1987623a9c6678a1907b22d6a5fec1210286064c0c88595014e2ff250cc84f103e0f347538c0315aa49f40538bf50e2e050c6dc4617a4a60294858927f25062ed430b8d7d14ae2fac35086a707fa28648625283a4ba2b541e4927f100a426e1d88ccf1a7e0f6484d86c4a4ff02946bd5253a4a602947398efd1af62b541d8927f103e21ec92e8406a4ff230493ecc03141235925fac5ab0b4e2fd26dcc7b9066e1a546dc5253a4a62b52933c0a9227d494e1e480a51af62014929925d999e0dc46bc5253876239cc77e840710f6490640f92138d8a34fa8d3c4f9271d42f61cb8298a1631e7c3ce8d80951f101c50983b1151d2fd61d88acf0d8a28245fa505387621b1280fc3dd1d553c1633a8790825f05e49ca412b82d214ea002c12f000a04aa76ec56b0af6131a1c0c26f03c20cda052c3810f4a0c2c05291fd1d26349c1fe8d5508764dbc6b64ebd82f212ac0e743818f4a0e048fe4dab8f46095c1d4434b830620a442a834b04f1164e2e28edc82c3058485e44f780da02321c0ce73070213dc7498c6518061d0c38e824d111e1ae45a68b37203d13de1c082f31ce60ecc77e84f71d2631946678b4d18062cdc0c1824d1d7a294c09d8dab1056215c85887410b2536ae1e58795109e20346d582f9242634fa75ec3b30f2a207440f87f910aa21ec22444f7870213dc9064a539806380c56a43818702469c59b8e73234e3f5417f875507f23a4c38e8c65169a35b43a186b9235e0d8c417820310b20ada47cc0bb20a50e067398efd11f22cdc0748e930f4a0c2c05284ef0792073c6938d55169a170c26f81091fe20bd40f7937708a61c441c0900291f323e463280d91aa923e663287a506160294739920d11f2223c6938d550e8210ec6b648f987fe174447c86b9037e062477e83c90f3e223c03086530bde1a2433b8a53241e3c140f78ebd0489294e529875ea46307e43878336a34f0f2417f91a6a4270cc42d681e1265206928b2d165105d474e34a87a89aa346bc9028d50a39b1f7463351b987ce06ba2c9c3e101aa06a4157834d068a43e20fbc18b06024552070c0e10b2504fe0fb813f066d446e17f8187079604ec6c683310c663f840fe91ed0096446a8d7c0d507ce39c28d3c3f90f3e06244a18163075212ac12a919380ea039a8b8d36d229b21444115137819212aa623ca9b0d8a311a529c3b306061b741d483350496048415a8857103e294a89ac08b0901067e0cf80bb226944b603b8224a2571c6419a511b8ad20692864c8230152227c2504e7d8b2e1a6473e50bb80460392052c0a51d253f561ed83dd1605294e8a98fd4896b1a2414940a5814a32748fe84b514a542c66328b4d199e35b406a8d369ce70b946324a538e3a3bf490683b30f2a31945a68ccf05ca060c06a8a530e4a1d046b685bf029e06bc417882d105220c442c886510f212441a98bb5040619d40458449048a07bc6014a53a30a2ed2420c5ed108112d68fe8c9d014a12d247ccf6d11f201dc0de44b5896a17cc52944b5896a39cc75386b918062d3463280d5049a407e8468d549ce7223c3a184f79dfa3a9c35c8c0318ca09346aa80d9056a215c40f8e03037e2b5225ac4b50cea2ed225ac7910e021e3c3e187c1145e1d043298711087a0f243cf868904ae1a3c1d4901f06020c9c28182990b0a12ec25a847a814b3a4c27b91fd014a3272724c39d071e0e8c7874ddb873a0e3c199459381be00a2052c0a514ae164c529c5f50bde39ca2c9c3fd0f8e1cfc38e920d26c6066478685b10aea15a41d98c03087a10fc12d869310561a5440f88f71c062b544db8ddb1aca1bac2c987a889ef13dc749468786061ba227bd1fd193a0ff40cc86c70d9210f4337870f0f2110f652b8a550c150666181870123dd02960cc843d014910fe6aa8e49169910f61e483fd0f3e4d8c3e3857922ea295c21e86a30d5242ea21ed20d07fa1e7c85881ce814b0664864869507fa0ecc3ca879f26c648342bc85b10b9a23cc8aa8f0d05f2355469f8b4d014a121c06b84dd030606bc415882f101a1fdc34384d6814b1e545298d551a7e2d346b6848701ae165c26e8183035e20ac21e843f113a23dc43884a109361ea427b84f50072029430e85eaa193066486485ef0bda17d42f985f107fa1e7c9b187c70af21734479875f1ce71c3c73950c983324d8c2bc90c8a03f13b423d901f087143261e483fd0f3e45d412993630f8e15d43498a57217719747494be9860200a20ccc19904a60f241fe879f17d217cc2fa86a903f242c41498299058a02e405981cf0ba206f485e85d102c206f25f4c6c70d920ff43cf8a2f17d142c612983c9030e16b405d915505320c940d24be994ae43120ccc6c707fa2fa416281990d5a0a14315833726ee073c857c5d1215d066652b8253079242c485d81f90c4a0a640cc8336a1771b1c36483fd0f3e28bc86250b197d20b1427690b12176073a862c3c922aa45d4181860aa177295c36386c907920ff43cf818722aa45d4181860b03f24ddc3878e92a1630ff42e881bd02f212025f4c6c70d92094c1e483fd0f3e2fa4356862b03f20cdc148819983324ddc0e7419980920ff42e88199249e42be0ba81bc97d3094c1e4881505262fa40ec81f922aa0c0c52b860aa11b48141f392c086970abc1a581a8a0cb) (q (ReplayFast.packedGroup 6 0x1efa91ac7a324694ef627c85a5084e146a9ddc81d105205be9db8d5482db05bc0b68028a7734acc04b91bb878246ea9dbc3e31d553bae3d08eeaa76701240258336a7630b6416993af8caa4bba8e8c3cd250947365fa8cfe98d316948e84c3198d2473461852ada2ea4ea2079c0f3255a03bc07b8fa0a75316bc0c39295262e1a2490653a78b5647ec34f9316a737052489b53978c5e0cca9aed35d09414af61fc92bc86970cc43198334812f0d2c04b834b19fd2f8e9c38592978f2f1c5f18c309cf7137473d5395a40e30829c3c831071124062e08900a6e7240c3df52c18482092403891aca29b1ae496050c5850e040a1a5c1c906962b525f1c2e505c62f8a1a5d25d18ca0d2c1e6939711821ecc3da86950b56300c1dd80a705c609349cd8d81a29a09ca5fec20306c50d2e56a8d810695081610382050bd52d3e2e781bc86970d2c67f43818e860d921a5c1c324ba31949bb8bfd07e60f049cb9395049a4dcc1c082ff06962d3c06a90c486970d2c5a64bfd98ca070c9c34381814e0eec92e881d109a2ff41c05373814e0eec92e8333066a07849b98bfca72f4e5c95953a3a68233fa9b0c3e901b24d829cec2450cea349a0b8c5cf02e206f29cbc1c3272e4e54632939d169a0fcc12682e30e2e0f0406a90c515aa213440e83bb014e4e6c139869523f543161f3882910aa06bc15a85b121894e76632871724ba2d445a68ad51afa164c415881f24f94e6e1dd8a09159d4e5e0e19395169a31949c38d7b272e0bfc3aa8ad52733380c40e88291aa14e5e92e937715aa0d2e1de879507ce03541268e03103a0d2c6675395a4ba300a8fad1f500fd4e1e92e8d7b26f3300c5a88b4d15aa380c40e88290b2635f29bbc2e318054dce8a6826e874f20ac417880d10b20e9a47dc82711f54dae1f9840ca517029c9454b5187ce0fa45a8535f830220929aac5690a394d3e2be856f0a394d2e0538f6ea6832aa46be529f8c9a4a7a99cc4dd01b2041a99ac25305d20a4a994d13d02154c963688658a64345242c9531980da01c416953178f3a223c90685d10ca6494a92ed2b307922ed417791bb24b94c560bd823ea0af415c2065313887247cc0268290a6070fbc175840ca5ff17ec30086caa1eb432c15690f4a5f70f2438a86a70f6503b629d807101d94b661df86c499d3035c67452cb877e454a92ed25d07da0e5c1ca83c925964b645da81ef22be362c14983310c5607bc97d86a3096e12f40bd824908fa19448d686770e02232a97dd305002e46b40bd865104914bae27f873b0e021a1a96cd2cb24ba0e545da83c903de08fc967c17b06614b2e204925ca58f17349b152c3879204ec47c52bf85fe0d8247dc8fb0f514ade0bc823ea4bb4974959cd8119fd497692e83c908194ab67938f6f01fa3fc2079cf271e3603cc7a24b03966e2c0a94fc64f0f99089632b807504494a7633c922b0c9e1f1a94dc4790cfd4a465a6814f1ad94a2e47a913d020549fe392878aa4bb2ed46c082ef19fd446e17f874306c5431635c91b4a16319d4122509b83f2241a0dbc071036d3f5616c82d30caa3abe03892ee9d2746341a94e8b8896198a6e2c249048236360389256990301c46404d818806025a164c3fd059131ae5fa88b18e86223a397c5a91d151cb6396872f11612bf60908afc980b035c2e1810897eb3a4c6bd4bb9a41a42bc35c80c90569025e5dc927f0b5e301404b4bb9977249fc04b8c6b15523014460893718062b5469f85870d2a029c5fa927c98d7025c93f85ab180b0f349428aa8977349fc1e68bb90e1645ac49b87b515aa34fc34a8587076202a43628bf59046227c2508d5497732aa404b4afd8142064256cd09b15a92aa63eb8d78949f1c440a1833683eb0f246e28330812f025c0fa927f1afa0f3438589370f6a15a42d59363149e29662f48790949f1c2c1e687b50ad24d8c1fe86c70d92066449b8a458d4e10f2479c2e922bd0b2636486c721890b1e3a187230f6907d604b81f524fe0a3e3858c3a83eb025c93f870b079a07d456c8c6b051e301405389370f6a1a548b88bf4851f298452f870b177224dc6c586a70d420c0c305866b0f2107d693f8097126e3abc0e740a58e1e07d419b4097814a42c41638187079604ec55482ff1b1a0cc431981d9012e0fd447983a904b20a3c2d78afd034a012c0fe8abd02ce05ac0ae802914b229142a28a4e851f0bfc0c383cb21620fd41d488f302760cc46c686331b0229747f0836304220b2488d409795520bfc163813b07960cc40c380a5216235ec2d781a5037e02847ea92950d2a0a3c04b83a907f235fc6358c0526da213c43d878314252aa66be927f058e06fc554928b1e1a2d34948925d1426300a948cf0d10f220a47558d54a51730ec38a8705252a1a845da8beb08794a2626e8d54a4b70cc41d481e1049609ba578c0d722c92aa6632925d1dfa0b1c09d927f037e0f2c2d781a501424a5434a8af115520bcc73980d5160703a47f64af1a4fe0b1c94a813b037e0f2c2d781a505120a3c92e8c651ce62d3406a8fed24b601d4036823f17692aa65818af114262aa49b646178efe3ff2163c0a52162185c9448d7b1afa0bfc1e681cf07ea06240b1894307520b1c25552898c2e0294858927f1afa0bfc1e681cf07f20624906888f07521a440305283a5b61b12929d15923f1286632b82d48c2f) (ReplayFast.packedGroup 6 0x3e6c0b18f831f52019c10488470676055c7bd817b13663c7a530c2732022056c5308ad7039d2d8e1c78b6295af16ac0538097242632747538d03031208443ce8ad719d2250c2e8920d111e077c1c691591b71340e3dd93a2870f09041c3824695af2b5c7cf4ce99a060dcc6bf4b1d99d22c729bbc7090f1529868088a61039d4dd635c82dc94c309cc808815b26ea4ddc53093a2a6ef4834162915182c612aa530c8b114c2297c1089150a6eb09cc808815b0f764e8c909ca57042229548a8c16312864cdc1c68bc78e8e110a191c1e106452b5e1088ad7101e2f1c9304ad784220e7412c8abd017a05e456b51378dba1d6a808c27302b60f1c9dc4ea38b32128274fc695269138ee2d387b48223048c088427384e6300a188c3c70f6909ce1398311039d156605381810ab1377635287070f61110e2d591fb0f6a1a7c35284428ab34de443d8a1327e61562431c3ed08190c46431831115a9218e9bb8c648623025c64e8c6504e6377418883e716990c4659b824d10c60c4441586b9169a48042d881ae9bbb35f4126827316a2218c4158cf38b262d32139c27318052f1e0438ad7809608fa559c38d06c92aae384879095371c243d84311849a218c808427383862f1c04b82f304e60c445508a9b156633cc1b9836d15ae22c45554cf395660f6c126809715420ed474f8ea3142621e443d885504f20bec5558163226e4dd2188c097193a0c446324c21880e2ee61b9836d18ce22c46104863814e207c9bc856326fd0c4613981c305e62f1c1884853801a039a2acc0a7077606049bf81910ac61562188c31107b633fa188c88f0e4a483435c824d014e0eec0c0831126fe06442b1937910ae218c43d82b5019212ac0a481630ab2101c8a88cac862309341ff881d104621544288bb904de38ec18a83111d4609e2139c097193a070c139815a82e30fdc0b8427395aa3194053818105e62f1c12693f5242616ac4298cf304e637749f98f9e99e74fd412680a703020ed49bf81910ac64de443d8cf30ab30c54187855904dd33ce9fa8a1319fd09ce0538181076a025c411881f10a221ec139826f0d2a1ec49d18709212238ec0948315142633ca71dd0371c764fca848c04921221cca909d3f5049a029c0c083b5018637747cf921327e70ed49f953f587b60fa46814853849a029c1da8bc70b5647ec3da869504e6214c3fc927d0e124e8a5ebc2fb104a2f5a9ccc5a70e3d4de61dd8181103e213c4068191228f0c44137415b82b635ea6b7c8791425056e0ad8ad494a705249cc880e942b0fb43a1914682b7300c0ad8a1502b6294c0ad8bb526f235ba9ccc39d15794de667f83f9012e481c9bc8c6504220bb4206838d071e2af4097880f02ce05e4072823f001e4da29bcd399169935be5da815b1c0635bc40e412f825e2af26b7d379169a31948fe83f510520bb4206838d071e2af44078149019206ac6e885bf02d635ba0adc15b1af54dd612683db055e203410182f912854afe12082470f22021c9ba525b860a2af20adc1c3176a2b548e6815b2785097627e84fb0611056e92d809707aa06248fe83ff241a223c39c815b04ba333c1b68cfe84bb1e7c8ba8ea704ba31946678c0305f60efc0538e031f3e208440f92bf10be21ec743867126b60ef467993e30f210ef61ec8a1282b7056c179425d9d4e0a741798c03053a029c7cf825d07520be41de8ccea60f2074410827910be4c1a130c26104f14fce40e882304f221441864387808a4dd2186c387061a09ba15bc62f056d4fc631481fe85730ae48ab53ef8f3e1d0c38e87c9057615e41d483071d0e1e2c312878ea7db1d0c38e82cf06c54f569ea8b4c856f01140ff42b3856e0e1415953eb8e9205ac29d53e9852e092c40653e78c520a529f2c4ef000521f643e8882a6b704a49ad53e38e1a1bfc74353e18c4a1c82784c6511e1121f643e8406a7bf1c343c84e33876e1654094819282df05bc5a6486d87c638ca0adc3fb10da483444782c50dca12ac0ad8308a7bb193c3b1464980a619228c6c82110be0c721a8c14f0b7e0d448c681aca2b7101c8ad831e877b09341de8e0307c21e549af53cda30e0c829e1c09719394eee386860aa56715f42bb853691f7166c1df88fb11e93e6614b829300963e2a37dc021002602fa37bc6fb0bca1bda743c6c71d0d025e04b92b29f033e641a28f80a51313b47d082bda51234fa04bc097057a0f349dccbb5232b0fbc8ca52bf8046005405e432d8b8a0fac0d640599ee63c7c7bd8fb11f6a0164196525d80820d0a6e8c3eb1ba147fe9e68d54857b35ec8ff82bd2776473492dc8b123f947fe0e182bc90db06243cf886d241910fe6e187a71b750af695981c9012e4ee417693bb07820fd417f925d087e300c8ff8ad5077a1e7c0538e031046214415e857924021f2416086c7257e05d49e1834b002a004c73f42bd87820fd417f82df057a496c9edc175257d10fe04b93b927760fd49ed8b4d24ba35f41f5843ea7b7446c9ecc2c10e394f5e1ec8406a7774acc0e481c31af64974529cb4d199e4eec52953d581ae355221fc5c514a64b6c21f4ea79d4e33fa9e9c5ff0bee1d7a9e8c4f9279f109c8d253cd89be349a9e5c6570ebd4f260ee81db05a94f1e2e687cca78b43cc84b826d1f3d2d8e16c8b6305a94e2e072938aa7870cc41a581fca78318bc35753bf8e62)))) (q (q (ReplayFast.packedGroup 6 0x8400d938a82b70ba41fe82530422203c550874306c60d9c0ef80732176056a43ecf0d012e32745a68d551ada333c75582fb06da053c8d8415b85d20ff41298211101e0d8c1b3838d060e01cc743924901bf07cc1484059812e016406f8f9902b62b3c43e920d0d8e223c0c48beb07fa094c3cf91cd07a20ea43728a4516a121f63cf83fd03122fd490686c7111e2fac12988b10e7221f452e860a97eb45d41e88a5a94bb29746798bb987a20ea2567c0df111e48340ad80591f322b3a43ec2e910f92b3e52a8a57159d2b561088942959f1e9436382e9239a197443ec1f30ce2090412482cf02f212aa0adcf99039e4f0c02c80df1f32056c67f83d11ce631ac77e8bf5071617443e4872526de0eac66788050a5a35b2402c36d10f916f62d284c722a61312125c6310e3d056e56a8f99039e484c1d88f9901be016404b824b02b6304c2de8c8905ca32420adc3b102b62b3c623881f10f62ee41d88fb9100a169c6338c590de22b642a282fb272a3172567c2e507b6056c1d88fb90b4e2b3c411881f101621ec203836d184232fc0549339198930861d883db05ca207c43d840706e6208c40588b11a8202a46ab415b8762056c623881f10f630c4402c8b11dfa39cc610415b98d6056a125d3c318ca037c9098805012e0b9477e83b1199e45ac43c887b10aa218440f8e3304963592402d21301be0164458880517e9484e7cc8cfea3bf18bc3564ad9876e2b628e9c0c922a1468e31892a095b32b6471951878042006c0714c9199221b127dcc3ff0f3e06248ba8fb9232d45ce00f801901cd09763a09296849716941f085d107fe06243cf920d111e1ae43928883029212ac06482b504960ea412e938f00c145ae1b68406a2a7109c2774fb98d424c5a6abd3391aad3e665da80df00b23dae1e182ef26d534061f08f6a9923208c4059339192133460f986a9052932b605c829081bf037c6be4c7d876e38cc8c3935a98eb1b9c280830881bf037c5da455987a21aac7cc916a81bf334406f81ce895f12bc63e855918e912be6568559095d32b6680836f19593ea61838362863f0bec18f4aa185d208441fa917c8b7b2a840548c8881bf016406f83d119a247f2187c3fb0bfa180c36593c881bf037c66893a281bf0c3c668805915aa037c1fd818905d2094c04b91fd0f3a2f4440283a922ea33cc7d49173052232746678acf103a23f42de4fa9a3fa20145e880df012e32745678823113e3ea2679c605004e0c222dec1f10d4e1a841f283fb05d2094c679917d05a61ae436580e10b7a194c08c853b1ad933ce10a822f0c161bf46794fa983120fec129879d075220140508fa90d2a3ee4184801f002202fa7dcc6fd0f6a161c6aa84a11a7d3ea640293350f6607c49ac801f017d33ce372878881bf0fec0c482e904a60844407917d01be47f43ce8805075245d41828cf303e24bfc0704cf385223b6411f4cd1861e01641e1919496a34cd43d9919703e61b849cc430f976a35f456a8c65061e334402c8cf316a2164c415881f012e404469f86c5076e3272679ccd116992b3e1db8e33159d16f62de93be861f35f49e18cd100b231947d481cf15aa0edc1878b51169a164c920882a861f0bbc1e1840d072e33cc7198d650b4a35ec7198d6516a22d342c9882b11ee0edc3cb859b11ea454c18780a102423ee414b914b215f1a5437587a8861f23dc1db859b22a60c3c18c91d29f732d445a68593105a21946678d6d05f63ee2679cb51103a20a46794fa994c2073a668c1c3274631948578fa900b233441e888052345456e17d836d22b5468e04b8c9d02b70b940ad50af838633fa7d4cfa91af940461e888049f53016466883d117a220140e18cff02c6468c04b8c9d075a2b5469f8d651ada060436288271f51085e8f18d6f042e477a7d4c7970b7a13cc4dc8d549f0707c404382489aff07640ed8240861f06041dc881f11ea454c050830f27d135be3a4878e99d339cc67f4cd1838647f25e8c5a717a1327e24384dd09ad2b6609493cc951f07c405c829494c30bbc1e188628dc70c141b2405980b2300a2acc36d06e2327a257c37319a1090e4148d6e80b32ed402c8ad482af0db41de4059a022055c02c82430186029c530424385be090a139c45d0c96459a121ccff012e32740adcccf06da2b6202cd011039e01640ad8157014e40441398ea704863ea467f8ccf111e1c9404b8c9d07b20db45098f9f10f2218444181491afe12aa121cea7031216ac053879d012e36e467f82430ba2483444791590d921b1c39c860b0042004c4e989e9017a0db47cf4243999e35f41ec8ea707f6029c04b8797193a1564547836d04963e7c6bf920f05b21ae46744059a022073c13983fb0312056c2d58157014e1e747c18fa90ba2483444782c50d9242bc90784ab0ebe05e42f886dd0dc61ec41218585095e129c23e91ff0cee01627d4d01127453e0e808827302b616ac0ab8db91f06483444786c90d8e1ce421e4f839afa0b7c05383bb012e327467f8a8f10f6207c0c8927d02421c24555851f22961e2c33584fb0ec52a3e1ef8a8e9bbb008400980bc9b7316ac6ee4d7fa4c206cc024804102f92a3e5478d0386da333a674c3df10f221ec47e881f26fe157c3df8ccf0e6235b256bd3750f7d2986753928882af298406180a7202209cc0e78211067a0a740d382bd09da) (q (ReplayFast.packedGroup 6 0x1fdc1388c9f1a7d037e3cf8ce907fa061c75383cf04a60ea467982df148a1b94656811d23b23bbc3e080de863b056c16f86e084f7040c3cf83f900b2061c0ad82df04f63a9c1e78ce904a60ea41838aa10d8e203c5f591b1063a07cc21e431d9b224924148427b878a10320adc097161a056c13d91b1184109ee04b8059161a056c8e68c3b252a18ac081879f07f2061c1e991750b5e09ec8d8831d04221d4c28b933722ae3ea474381672176203a3a9c62b0ea61d346a0871f05fa1dca18ed1b102b609ec586831d16052c3613d86e180b22c3408144af8a0232b2190c6cf240109ee04b8059162a30ec94a862b07a6056c0c381030f3e304c59b827b07fa1f1c34482bb0d920ea4370843c84f7016461d92950c560f4c8d8818702061e7c179901104f60c8438f86e107520fe42578e72966f46c49ea91b102b6304c0818059162a30ec94a862b0dba1c7c19082f307a6061c2d7813d034a35e417e8b37184333fc78684af193a0eb4203914902dd2cde1fe879f0ea6084459b823d0cee05f41ac92351e1e1ac420993ce966f091404092490c2d0c8609e8320963b18cc38d4b1582b601640e491cc9197476c979487d8f061dd47ff46178f06185a0cdd1871d76182a0adc8cb020621f402c819b161a056c47c91852362308427791ff162a2c74878836d278523e61089157101d056e04b810311960ff443e87c7033646c4167815b0f1e19d427791ff220643c48678347199d056e1fe87c7059e29140ad93ed06ce0c1c0b392bf01ca19c40118e8690fb040c3a1872511960ff49b7805903362c348d8887c919723e404b810300b2066c61d929511961e3c8d880e9033619d459b8c2091971bf438385af07a61d0c39f878725820bf40d2817b2712091c35088cb24ad23e68d88b3711f2066c8d880e9230a308627791ff1fe123e68d8819b0206016458687430e82333c04b872511f12c361e2936a94af306c100862f097d066e0cd810307fa2c343e382c50582295c8d88ccf27aa461427791ff05792c36081819b07fa4dbc52b8c1323621c9443e48f9a522454a15ed00f18ca3fea08cc1190751066e5868c211826066c02c82f3252a1a84970878e83373544586809718260bcc52b80590206333c3c7823d0ce223e42e682bd0f1609d40be929703361c8247ccb0d1aa223e20cdc187033648743c54d51a36203a2610c103161a1f143e385cd03da23e68d88b3718260bcc52b8765199e35b415e8c211f963f4c1a38fc7046608c41158fd11e4606e47e242bda3622cdc02c83cf02ea23e43c78d65057a13b4119900f18cb0d1c7f44b0d98260bcc52b805902061ce439f8b0d079e35f461d92950d420c844658787050a05ec92b8244961b040c3a08a572362333c6b68b0d1843053c5a64b0d9826295c6678725012e35ea190c3cf0b5e0c8494a4a5782061d0c38e8b0d07f20b041b181df071a295c9f74b0d80b2304c17983cf2362040c59b871d1dc21d0c3919207012e30840d288f901420a0c6b282bd09da041c0018fc118ca201c18a88291aa22c32920cfeb068a3f420cfcffd1ff619d427740df9d0e067c06f521387fe061c3cf83d3255946c60df8058a2a7333c6bdccff1af60ecc8a9516ba2e632b208cc3590231454e67f8c9d100b0f644024853801e214a820c1ff1f33003c00680e49dfb36ac0304eb3a2b23acc2c24ebb9196008c071487d90fa33fa739c0e91ac935f635387070f65359659b84ed057a3fea6abc0e100c13506120823f011619da693c317062a4102681c1890f3e45d49d34cc58efe427265fc3f3078e4a7431286230f6505be0b78cce82330464656431d863a33fa656c6e5061131ae17d835187c60d422e0c5c101b231aa0cbc3b70b2a065a53bc181030629da62ec15d24b5311e38892f898630f3c47c4bc781aa04222c9c3e90b25040e0818bb494ab0bec56c4387878e2f42081c10326823172190c28903490c7664e83731af1085e1d68320820735f462e80970206213402c8c310206085c62e838718761bf438383d317a24a542018ccf1aca0c74753901104a61a849898d3f087a19ac10a82470116349c2788cac863b025c64e83ad07be0c74203438785d20f7c6678c0314260c7643c8829037e05ba138c3cf017623e4148812103c20c72081c21700b230c461d86fd0e0e0fd40c3879d07a645d494a809714ae2f1c0818cc507ea084462383871c9217a416a41039a7e1a541fa821105be0ba460186b101561a2412d82dd019206fc5a68dd1105620bc427880b04e2041c08181e109c601ec9ce421798ba025c10b884d00b2317473983df012e32fc64e484d9a06327210bcc5d08060164618821718761bf4383929514ae2954632884d198b1a8421e8db318b1213652a92950d2a30ec38383d307be025c6238c03088634fc055936d109a20a42c981bf169932fe0df83ad18ca2d349908406842f4a5461d83d30b5e1e740c382f3050a09ec14481a502f605d461082171a224d9a610c17518421e3a14fc29f069d32b62718417221132464158c89849a0ed44064c6b8d7e327a633c5ed0c5e4b0262ecc1319fd2f1e1e98443178e3166335878e988f19ac10c8247048201141004c31982647f2610c23306cd304e0e4805980b22ed20f8c1f1195901667cc8059039d2fd69418eaa96a30f4475d4acf9d5629761b68eca948b) (ReplayFast.packedGroup 6 0x307c3938c2893ef0d1c23149e7874a0e6c16a83a106c23a947428e5b1d9e0d342988d0e93bf07641d0839b06c2019c123862926361e8c3d090eb0c160e841cd83612682277c33a89e71b5a3a1472d8a1b1d85279e2bb857d0a7e27dc72a8e9d0a560d244f349f7a68215dc2be853f13ee0b3473449f78f3e0d144fb89e713e21c9c6e38ee9143700cc08649df8aee15f429f83a107360d843cf89df143628943988ed31d3a0d147345341889e11746d8531b8f461e842bb879f0c9e1d8c9c9860aa0570a8c61146619d0a3b3c9a0928e80cf198422d80669a1f0a8c60f46d58eda1e14769466182f208ec1168e911d923984325817b1cea391a033c23b045a08dc6878eb10cc21b4c7648e9100ce05e473040678f461e7c033902b068a4a3c31c82090daa3bfa687c6610da608dc11687a307361e7c1d0931b02f20d84687864126b61e842bb879f0afa396c1668e690a6e01ac3b1928f0ca639929adc067205649e4105928f1d9e3b4c14e935a9a1f08b40bc8661244e343c72a534180d63a12990c06b1d194c6e74086d31d4a4cec0bc8e588cc308dc11d88cd0cc23ac49918ea48cc32334116823b0cc23b2474882cd047608b411b88cd0cc23a44325806b1e064c6c1058849112e48f429393410ca64c829a0ce910c9601ac1058849112e48f41d2839b05aa3bfc6c78e2301d206cc99ec52d1cc14c863d0839b0f3e0e843b1817906c14c6e11d8f03045a3a443d1879f053a0a8c9ad8efea1d71e8c3d081d9081e18d430546d5853a1b52330c7a30f3e1984990863f26820a749b390eb22fe4cf2875c7a10f3e01ac68a8849112e48f429392d70cce4c6c3b290eb1dd14d9e31f92d71d854d6e32986cca6831e7c368533d9d123a743b78e28a6431e8c3d081d9081e18d4305865326463b4c3b686668cc319849918ecea4d71e0471446618c7e477493586610c1e4c843c08ec2a6434c847ec87851d9a20fc76253218f0a3a1298bcedb08a636da983c6130c223b9a970d34d09d247ca960c071008a08b40464325864a199295fc6410cc5497e3c3925e82df0f741d682fb080e05bc43c52af8b8a0fa490286bf10624dca164c79f05914ab633f88e90c9e19ea942c3cd0b424a12950c3f30f9145561e491551b561b3a63cc50f18f1272e1a289caa42b4854936529d862e143c5b9529192c625941b68960a5130cf4369926ca5070a0c65e4159850605623f4c4790fd148f6325923ca4fb113c88446f7807e142c18b86f726393d2618b8f4891d319c433788e917253d3e3e98d2c91d33d3c3c3866f0c4619c4474928324fa2e1c2a18baf0e824a227a7c6290ce23d3c5278ba89e9f19c45ba866f0ce22e4c95087870c4e148433786230ce223a4941927d170e4a749488b8106da1e9c886846902f63d3a948c67111d22e1c3c3866f0c464a0c948927ca53b19c44748b870f0e19bc311928324fa4a741b6929117014a76313878725394a863c3866f0c46189c33888e9250649f45c38ba90dea4a445c0836d253b113c88852918e864a263e98bbea5070c743d885a117262ea42a68bb4a5031f64652527d8ce22ef293dcf4b0a163d4a92dc44f214d48d62278f42a3ff0f9c06a85b90211476e2e39132a3731f446b548019af620028d8c3c11aca10328c6c5a50a35231628588c4a2a7073427750578786415a474d1530ce219bc0e68b93176a151c5d787410fa22efa37bc8e90ded454e33887870c4642fc5de512b8b3e4abc2ef50bf878e1eca85dc59d2295313e1e481ef189d426e96592db03593f4617f92f89f970ff43e34fc78cd211ea7e2c69f24f53ea606d91209f03174c7ee4f1f876e064a78cc3d327512aa63ec8aa89e1b017c0fd4d7d87a235f269bc3e31a6d395e12d8e56810b00ec0424ee18062000a224c85b0891246e9e4891a96ff05245bf4ba387762e8a75dc62521353ade1dd81948443076c85f41338266088267fc62719fd3a9e31884389ce703548dc4d9181e603d407880f91e3d03fe08080ff1e3135ee00b800d0179304e25e8c129af30f343dc4bcd85ca0b9c5e64d65872a0e2c199401f803e00440604cfd83b233f26aac5af0f711cbe1e5872e9aa3163c8544cff809a237a67ec1dd052533de2c5858919b933ce9d9925896971a5410942218a0208825a2c62711bd2d065a285490a9e2d025a2cb450a822d2a678c95b05ce2592674c3cd270a1ee2656c1d903b60912632c77b22810c060ec8c6484430c04110461b8bda186a632c1db047d30863168430982718b475b4be995ce2bac1b88ae48e9b0fe43a68fa8952b0ec41d783b315292da6022808c96bb011427b4b598f3e0bfc99e4b4d836605f2581cb0319fa153c6784b159f023e7a54dca9b16292cde1e5818722ea2fa41d44b1596d20b8c5ae46458c8a39da586c54915e92c0e2a4854119ed2b661a5912a95370b9c1728b58909b38cc3e0d2db10d905be1f3818302dd1d4e37f93ba8dc30ffc681431d8b4e2a6a153c18102524c1c7194119831204640de427b98764a0494a427182524634719421b8de22b620b7c82910c209e40d482a7069d056e17d8c8880b301645da410382ce086c1b340df8c4618ac3c44059812e040c3cf815b063a33a41fe8059030e3a9c1e7825307520be48d88b4d04f60b7c64e80df0f921f1c2d886b919fe05bc6aa884d075a20ac41780d710ba))) (q (ReplayFast.packedGroup 6 0x13d4154852f0f3e0614536872914c906161d0839b06c60612154c3a507363afc74e82a905aa3a5c78a44f5867e114c27a852f8cea288a27ac7a10f3e1d640b5875a88d74b4c91e433f8f421e7c744864b067e3ba423587590eb6149c19e934124da4ac4811446b9d520e4c1cd8675081a4d044cb433f867e3a220ddc07d0182019c0ec8db7047218a423590eb037511ae6d28da9074a0e6c1d0864f0c9a0d8c6e382d51b7e0d1c81541bb9b4a1e8c3d0860b08d6371c9a0864b00d61e843cf84f50eb206ec3ad44f59b520e4c1cd8675099f10344cb446b9b4a0cfe1cd83a10e4a0d1c1b189ec830b1dac4f8407d8182016c033807d08d636946d8806724d6184c228806b1a5e371c32081d31b1205243c9879f119e233446988a70da6489c10591bd088e4b9414e833d067e149c2dd92a91b7e363c26786bd1b2e487c03992ed1f2a13d46c9808f00721fc421184210b2226e445b8185263e1b6a235c07d00ce196c12380c100b611ac29780330c264502297c45f0c7e3a2430d8ee90a5e117c02f863f0f3e23343699227041646f4223829d067a149c9548ee31b1e4a8c70d461ba48a48bc320852fa556179476f446b8f02030203ec0c10f0a0304033865b048e11ac03e852f0c36183c30885e51e15186e016914080fb01f428c865e8a5f019c32d82470a5e43ac3ce860f0c2237d47858283097a186a297c0c100ce196c123846b00fa14bc22f805f21d618e402d879f1a5e083495f833d119a1b4c913820b088e48fc06c85270c7a1e443ae463d8cb237e471680731fbd14be22f805f21d614bc0168dd90506306c9c48e9b0c2223b4466922724c63a743298e99095a36647058e8d096633ca297c63d22820a1430893891d3501f603e8e370f0a00bc2f2863c80fb1e1422f805f21d6196c033876f0902198422f802f0a5e391436082cd1c963944307865300fa39323b7c45f21d6014c3b7802f0a5e0a0c25982cd24b239446fe86531b1e39323b7c45f00be1986409807e8cbf117c02f90eb0c7218d4029865b00ce1e843ce8439269a1c6439084810eca0c2c0f7832f096612c4297863d00fe459c3ff829d10d610dc179463d9d2a183c8a0452f805a00bc6e7446b80ce030402d8da500d6019c875863908b61e141668dc70ca636fc6c786671b2e2334369922724da082c93984468183030476190eb00ce36b42358ec90472193c3268ea51da61984424889724c511ae0608ec321d618e40338dad1d0a016c32d824708be1e8c3ce82c31b4211ac76642c388be01743cf88cd11a61b4c1b4820b053a1b447678d8f1c2e01cc97688c91bc1030674280671b5a192c22982c301823b22161c0671b5a114c74283a50736076411c86291d4a0b0c336864d05aa3b3c231c2a318810b0e7528e850f460e943d0839b0c160aa416a8e971d9d0aa63cf92fe81830aa496b405b88c6016c74280c11cb50aa602e80eb91a60da415440c180ce36b411c8ec908be19040fd80671b5a08e4764845f0c821e843ce88ed1da203040f78285163a3b343b292aa81834e2471f802f0219016e231823900ce0304075805b1d220174922884906d20b0c76d8033262e01fa161c2391d221c9487582c318360c2c3b888ea858708e43cf82e92649016e23180c101d617941618e950c1e11c402d42c38bca1dbc31e80eb00ba491442486d306d223344fb88eb06160b0c1548ede8587179460d82831be211c4464405b8c7a1dbc32f805b00ba34ba02dc8d306d223341618e55069214bc02d45e58f461e7423540eb8472019c6db8da51b3e49e436988cd108e22e41a3876f0c82197c2f280ea88d70a149e042a988d642e2060c46304720e841cd836100ce0304875934105021e843cf89df055236dc6d28dc71b620d143ad86130eca0832154c9df12020aa24efc7a10f3e39847348e5d0c7e1d8c3ad85270eca111c9528e2892030d1429287a10f3e211c424833b06d2016c03f852700660aae3b18ee885531e843cf8e911d3a3a243ad861300661d948a040c180ce0a0423182390c7203047488da51caa117c987845f119201fc6ec802f050638dc9c48e9b25a207ee7ed88cc818318e4033828108c608e406086531e06371c734845f267621243698369119a232403f92d11bf200bc78b828327123942060c0670502118c11c83a107360d843cf865905520d146cf8e611cca117c6c78e0125661d7415588cd11a6489c1b492e50996397c0fd8e5d00a623246e98095050612cc06042a98aee15f429b8639237a1b4c466884710d617b411c80670f461e743cf875d0eca0aa414e82e90d5e24044ef8db71b7627de307865e920318e403389011b6e4aac6dd49018bda18e48b3890106ed0aa63cf875d0c7246f436988cd108e21ac11c82df00ce0aa415549e788b636da4efc06708be0ddc98b830b18352406185802b04010aae3b28d9f1cc2399422f91dc85531e7c3ae82a90896381c611844b0eca1e7c66b86bf0cce3bfa154c79f0eba1d943ce8c23055236fc77f845f06f232e43e98cba85531e7c15682a90556335c4808cc688c70e841cd836100ce0e942bb879d0f3e15f40ec82470c524c6c4ef866b0c9a0b5429f84631da63a7475f8e691e2a0d141518c25184e1f3c614446387360e841b089e7074a0e6c16a89f71caa0d2423149f78f3e0d1c4fb8e6514360a8c72c4a1b984a) (q (ReplayFast.packedGroup 6 0x15dc3cf857d1dd2193c908816d1d110a16314804b25e215f42b7862904fa146c0258f170507142c5d4427d80961e843ce9353269e1c620acc05b00962e4a0a6cd170d7e34b202bc04b00ae05342f2804b14221e8c3cf8d9302b24e846d4862900961e8c1d287a1073607646df80f11b2e09f43058ef91fca36b46d4839310c6257a13ec5770f3e15f4334864f1b8e14d44c941599b5218a402d804b074a0e6c43791e91b7e369416a8462829b05340ac8dba829b012c02bc04508f22d74046805700de15dc025862910de016c1d2839b0afa19fc95691e90eca0b7427584ef0a7e05342e9827d239e3afa0acc629009615dc2b7857d1b6218640ac8dc3050619e4327851b0a6a371c28587670a56358a141cdc31b6218a43d187a10ade1e742be81d924fe371c327860b0a3610fc2858a4a845f19a430541599b6218a402d804b0f421e749a98d9b269e1c643b287871b8e14ac0d1414d809616042b785e502b2131a02dc14d0896016c9a69340841f012c2c0856f0982284425f405b841e016c025804f02864fc2107c05b0896012c33f814d009606ec3249340837715bc2be89c680b7116c02d814d8896083c0dd814d045701d48e541bb841e053410781bb08aa3ab20ddc1bb00e2083c141806d045608ba141c4551d1908be22a8e1e8457012c0dd820f21d60e6c1d2806d00e20b4c03782a101f22dac26a8ef30c9a116c117420f88b606ec036806f00e2015c11582831d223984142829d1d92192c1a2820f108e0cec0bd93471c8d0a167308e911c460e6c2bb81bd0f461e7c1d0857d050a1b34329836b1e0614fc7648531068e243a142ce611d22388c1cd8577037a0e842be8eff06c214dc39b4283837601c4036844b00960e941cd862911ca0b7427781cd05e908ae0dd839b00da15dc03781bd00e2012c1d283a10afa0b4c115822f0c9e19341b5853f04fa3ae47088e810e6e396213ec39b07420dac2bb81bd04fa39547328e01054213545b5427d8506382c70b827d1c590a0e1418e851d3a3a642988349054a307a141c7371d9e3c5413ec53116fd08be1cd83a505a6388c7588e9105423984748839b07422734764422b837600743d187a103b243ac3058629089e3b6a0ddc44b00962da20a6c44f08aa3b5a03ac04b0b0215bc58892830989019e3c28ed08097012c11780670f461e842bb857d00ea36dc6d6863f029a1e1433388cd244e178c6cf822b1b62103c31a90eb2472085410c86571b7e14d40dd422b8096019c03a814d045e36dc6d687850ade15f420a847f045618cc6e1851b0a161e44690422b80ce01d4025822f082a11fc0a6822b03b236b46db87851b521e8c3d083930736103420289fb19b6478430541bb895a4a8c6cb414d809608bc03389e700eb1174025822b045e01d47588ec900be053487586571e0606ec44c880300fe00b46f687ef0a0a04048f984b31dd906ee03a804b045e053487586571e061e8c3d0840f0c6a48e477f8219042a18e481184ad0652149c71192a31cc1053602f8075009608bc76d803300fe1fec91387fd114e08ac7588ec900ce1e8c3d083930736076423f8d1324c63c0478186330cae133c305407588be0534991804b00ea43ac32b8219042a1e8c3d08635081e48e422f863f0456233491390230a4e06ec75f8eb9065212b472c92a31c2106ee22f805f119a489c46983690202498c94c88c91ca23bdc6fc80f509664a34716414d809601d4875865708be053476940759e1a01d4773845f0c7e017c13e81bb204509f644c88971006234c03f88c91f2200bc6f28edf1c860cbc17e41bb8a4e012c2968e5d01ce03ae9318ee881cf1e843cf865706be1d8a03ac45f0c7e012c11587a10f3e03ac7618ea925a22334469922706d2408c29388c91bca03d470d8075249202540d980e71cba084410a8329055503ae22f805f01d646da0c2c7a10f3e195c3ac414d8eda3f8c93141378d2e1072060c7791dcd01f63eb8c3280bb1fec1b4922711a648f433385270eca1d7202dc45d1b6d012e033805b018201f40dd8185048e3a4409b878f08ba012c76d90eb0ca63bfc13e81d90f46103c3a28db300ce01746c78e2300e6044c195405d9b1e388c723802f04e60a745a6814c809709f4033841500664c5c02592dd0ffa229c1418efb0c32017441d93891c8d0a0e3d1879d050a1ad49c4848f1f76391a025c067082a4c5c02585e51df5012e780861d04fa0e4c1d0805d009605d419a404b8d2a3c0420a85810ade15f4100804f0096391c2918ded098e0c642888499190d0176019805d050637b424c92df084109f602e80670f421e7c2f686351db600cc98b864b055246f419e87630a4e09f2154c033246d04de0c2807d026e43ac7488067262e0aa40b6c7a10f3e1d643ad8527067a11aa09bc1bb00fa0614748805d00ce091c02d879f0c7217ec2f682a90ca63bfc09b875d067a46f4424836902da37b422e88c882db3bfc033816d1c46363c2258459262e23c4776416d809607640398095005205b48ec41378a4e117413e8d8f005600cc016802f1c463b6c6f68e4700e60a0c09b9260855301f40c28e9101820e6c1d083631e060d1c3b58cd2830b06ec060839b074208e40c2866b0c9e19b41b1845d07260e6c2068d29196e0dc466c418583b218a411c81bb0182016c03387a30f4243ac305833f08a6) (ReplayFast.packedGroup 6 0x1e843ce806726a601743b2871902b206ec086415980ae0174239810c80bb017402580570c92019c9a990eb0f420e4c2bb879d074215f40ac8ad904fa2ea45d78541012d09f63a2853482b31e743cf8711176e2f0c3e88bc080bb012c02b864900ce4b843888bbb0096016c02b864900ce4d4c970871102b2472c239847521d61e0c3cf8e3f1d9236b436a86571d0a0174264415989d206ec694810d8f061dfc764406780ae43ac31c804b0c920c2c31a8cbd081e016c1d2839304fa4d348f9847508e612cc258829700ce3c047648db71bda1df4016810d1d224b748b387ff053a21ac21b82f4821b1e8c3d085770f3e15f491c86571dfe1e3429a89931e05019e0258057197a09f48f984b3074a0e4c258829705be4d34247847308ea4b8412f90eb00b6019c0ac8dc30c2236b43bd86390aee15f49688283119e194c46b869d1b7d019e02d805721d609f49a6847323e612cc258804b021a019c3c88bba85071e3429a8bab176215045db410d8aee15f47688de11d9a1de4016810d0f1a3b4c29a852b1ae1043631c86530cae3b3c742861f0586043472d40678ef6019a13ec04b00ae19241c983a125f108be5df87d11779083e36c92c924961be202ec7fb251201720ddc1bb0cfd0836388879083f714ac5d741a389b215dc2b785df00962ed40b6c4e1174903069a9851a80af016c0258b9303f6030402b805b00961e8c3d081d90c52068c0b68ee90c9e0aa20d1ced70f461e844b3860b0c9a3b8c2658b8c82db18a402587a30f420764075804b00b60304314879f0eca2efc97e87290e4e11ac74440eb92fe08bc5dd40c180ae083c02580eb034605b431480c10242015c02d804b041a4d3c3d0879d0e321c843b2878706163bdc762850d05f90836090856f0afa148c77a85111751068e2498b9a82db015c02d804b08f62e4a075c057041e1e8c3ce80eb23be3bc2075c0c10242015c02d804b0f461e840ec934f02da18cc13e850d171e25d4075416d818204849a7805700b6012c0b6865b08f614345c7416d818204849a78057041e016c025816d041a14445c7847b050a1e8c3ce91de82db012c24a8b990a22068c78040c1809615bc2be80c126a6146c0b6420d80963c2c5088df482db05b4060805700964d4c1418ef482db012c060935300ae083c3d1879d02da124c24a820d0c521ab4142c62900b6012c3d187a103b23c2c6f88e391d6a4e7c30586510c9a3a547ec8f06841b1254249804b26a6016c0fd8b8f0832106c0bd820d1bc237d46f68d930ef6017c22b8e28841b012c9a98a111d9a3bec7858c651b7507ee02b847a83473b44025896b0f461e841cd83a103b218a430586510c9e0d8c74d8f17068e2dea0b6c04b00ae083c3ce8b9f0f3e2e844b5805b17161e8c3d081d908f618a430586690f9e2e72060ce3f00ae016c02583930f3a0e840ec934f018218cc314834b1c9e11ec15540c18f461e842bb857d018214d4728852b0ee225e45c88bb101d73f1c30540c181d614b40608e310c96458c71b40eba69e1e8c3d085770afa03ac29b91631c6e05b491e8e47112e234c39a416d8f461e84327860b02da25d43c3850b1c9d03ae4bc8b910c16193c23d40c18f421e7c293852d1c62458c71b806b0182111496a8897067a234c3b187350c9e391a060ce450f461e7c265917f1c99015e02d804b0f421e743cf81a30c7e0304319935304fa4d3c3b287210616015c309921920b623344688e3f0da6489c43585e31c6203ac72891631c6e01ac106820b247a48fc19e829d0a4e4aa472681378d7e2efa075c63f0f461e842bb879f0afa1c9429582850a6a25e45d98977088238dc91c8e4d0d761cb41bb4057818218cc3d0804b26a6068c31f805b0f4615dc2be81d91c863b0c02b85371cba01a429685e3102e25e444a8e890c160cec32b931106923ba202bc0c10c66012c9a981d900b6015c721817908fe36c402f92990ff6489c16e80ea8183068c31f805700b6012c3d0856f0f3a1e7c2be81d90a364c1c09b80c11dce198c46688d1244e21ac2f18e5d03f6143c721817708fe36c4155926320460c2c77485271d860b741bb85ed250d07ee773857d0ade146c02d804b07260e845c7847f02ee390c1948ec2826f068c786863f00b604dc285850d1da2370c727878502ee48640fd8e66826f068c983857d0ade146c31f805700b6012c1c9879d07422e3c4b88bad08fe01141958177066a07fc5b9862f026e3b449288e4e826f18fc47687790dda233c466905b0fce229c09b8e4a865715dc2be8537174e14b472d87850f222eaa0d1c05700b6012c2bb856f0afa3b6c0d1851b1e02142c5c7847f065605dc29b8e610a5a2e9a195cec91e020e4c1d08e4706530cd418c8b728347015c76d805b00964d4c13e934f1c8e14345c781a308fd09f6319827c83471d9476d8e470a1a05e4730852d20c217840d142fd8a5646243f742dda44e1b4c3d187a10f3e259c5cb860b0cae194c7448ee3247e1afc68a42ab972a2e3c37a8b70850b01ac69741599b7617946d4405782b20a1402b82ab0aee15f43928535009614ac9318891114e0b7417e8d131d850bf602582850aee05642be87250a6a0aac314827d0a563b4416ec77117610aae314804b0f461e840ec82aa850b0564314804b0f461e840ec8285055719a4154c97f0c150a1602d82850f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbe32882351d5d0b7602f845d239d05360a68c4084431e843cf864f0eb1083e2f6875883470fcc9e3419b873a0e3c198402791d219ea011c0090e9a3a1a004c20f00121114231401d8b921f1200ac3f9236900262228a65034617ec013801d002a008c004832f235a298411040098012068c25187650bf617cc0e1840f05de19e42fd86010c0a17cc0cd82dd0c2d103e3b281cd00b21f6c534841b081d128e1f782eb22f9126689c90ed0546441a197c1a30012007401184d50945068e4bf81c903460b7c19784d9039a01640e184be834712640e6805907e6103c0e6832f034613ba24cc445039a016420683c7093113d60c1879707d62f8a26ac1c301c9103e2078a6488bf0fcc3e3440f8faa29b2197c32f088a103c22f847c89270e9424944d387260e940028290899f1c2c8d844bf925628f44a989a5095b035c6a8449994d21f6c5324493800a0a4a004c40f065e002423e844508bd0026004805909b24bfc222846307e613b45328a3d0fb629a41e38d032022254c4d280d7039224ac6a882df081911ae8b281ae88c7281c3f08a6488bf17ec2f9840f08f6022c33c445787821032222c32f034625fa21fc45f1ead10de1e8919688430ffc9b7441da56e0d8220dc3c726d510661fc87431566218a209d205090e036c26d912088230f9c5e343a3800a430a1d0c2e1073f09341c0c0db21190dde0d6836ba5b638ca1a8c3f326dd0d0e9308fae867f0f4c0d2433b8b564742166c2ff07f20e02161c2fb06de1cac1a842ab8e3e30ea141c9211b1508de1f68360845707bc19b420f80120162105cc9f11462072096c7111c1904361fc911a81d7209c4dc4043847607fa004c043001216843ce841108260a0a004c009065e13a45198a3d00861e7400e8015004603944a980d7041e061c9268dc9015224aa004c12d144600242f9840f08fa17ec04586790eca182430085f30c0a03aa021c043021a1e7c096801d002a008c5118a3d14d21e5449583bf041613a41078a33017e06248c080a9276a254a105c10d125606040968a230b920054207802308fa177c03d859d0b3e292451980bf015213743628fb11046209c283880b1372134c082410d830e168c086404394d229b43e981cd140d00260048043038224aa021c32f0c0217cc207847b09d20024021820f0f3a1ab42fd85dd021a1b2c00283a507260e8400e8605004603941158a6905560a64982820b06621c843c882cd14c9010e0c3892a8013103c197847b0bba11fc274812d0c0217cc00e8023031e3b64004879d041e06241c88bdb00aa465c358804304be022c4b78933276a062420780a9058638646f78e048013103c197847b09d211fc011818f1db218042f986ad14d200241078393074a001414c82ab067e37c2004c40f065e11ec274847f0046063c76c8a690c0217cc35685d3003a0054302839f07220e8c02a800905560a6411b817b03fe082c56c876506760cfe0548a328677103c6f18deb0452372a197c12d14450cae2e3853486531684986428383120a0a17ec7210f210b764a980d513810b363e78a6c858728a406b8946855728cc34c89a48457103c7138edf1df63c1c766806509aa1e1431d41d78b8e14da096c12d03ae112c8a9412d825a281a0ebc1d7089e0b0a0ebc44f03ae103c22a822b046a436c325840f08aa075c115927d046a436c0bc817b20fa39d4823412d83ae112c00e8015025a0232105c40f08264cc2096c2ab03ae103c16682dd047608d492d85f30bf60b743f4844b081e113c87790d502f241dc0bd9043021e23fc889820b102204b498591108417192c03586010bf6103c369928f0416490c88742dd881e113c22d910a859b1014166844b002a103c227845b21fa0d0c0bc90dd20fe05ec325852d1cee4122166c5fb0be6103c3f48235089e4334325817920da14b40bd8e7720710aae22781d70896007400a808d0586103c11e82ab080a115487d42c3881e116c22a91228557103c22a927c85531684142c5c70bbd0a0e2e585848457075c225801d002a0232113c44f08b63d620ebc44b03ae13bc207934103ae113c22e8daf041f104420985dd0bb616120ebc45d081e113c22a8f5683ab07540eb880c83f7035c6e841a3881e19d4045847e821b1e7c2e49158818f144421240758bda17dc35840678602259202ec4f926aa44ca02dc77b018d015e2e484ee8097168418840058afa15dc025805b00ae43ac0d1805d00ce3b14002850523e601d4756810d1dda083c32b8ef70a6a07ea107ce8d26420b3440c8ef70ca63bca086c05d0346015c76290eb00b6193c3288ef7059a3a32002c05d03463b1402b90eb00b60014776864f0ca20432002c05d03463b1402b90eb00b6001477986550ca6043699087ef1ded00160d1805d1d8a012c03380570c920c2c02d80051d5a199c468886b25d100160d1805d009604349a98e4500ce015c324830b197a097c02d9283162237a4778860f0c3e233c46b8e2b0d3a02a4002410d80ba068c762805721d618e402d8ef525a2068c02e805b00ae43ac02586490616019c77a8611021a3bcc1c983a1066a196c31c88cf11ce1be436c8ef70cae3a3483082271cbe3ab40bb8481045506ee6b581599ad21f4c67a410d8caa194c990820f1ded019e0d1805d00ae43ac76287710f0a3bdc3278eec80bb012c02b86490c6a) (ReplayFast.packedGroup 6 0x6c01080e513fe035c34b9011017e27f40548f708d2f24640098021017a263c0538f70869327540ed81d906921a5c1c58bd11296073449f836d127a24c4438894d0a86250442dc08b21611a5e0e68697127e0db449e893103be076c1b1836102f2076c0ec824511221e1c90b46978cba073449e836d127d0d264ea83490cba073442d4349839a1a5c4ea879d002600940ec80210692485c80883d10e1202fc8ba8147140a0db445b8819117202a449448b983b6077c4f08a3506c2225e0a4832c9033372c18a8dd4869307340ed81dd103222e42e283eb119a24644c789dd076e029c44b881d105223f41968dd10b260d240648ad71361233645c83ad06da263448b80a7112e207441481fb13c5225e00988970322048441d48b9941a0db44fa4819802607340ed81df06c20d8c0ba8179107622440098021017a0bdc45c881912ca256c3db897305ce04a47bb48b98b42180c2fe85f50036008433d93430f62039435884e901e5224600d802101ca180c2fe81db03ba0c0447182f28d2f275444885a1039a235c2ef83290b6227542d0838b0f6a2f441eb81db116e22e40d681af104e05244be8a470d2e0fd41b389290f0e16546bf82f3202223944668a31090e28ea472ceab147d1a5e06b869691af0e2c5e88607004a224428185a1232e0e643ce86030042176c2c284a7091923360c187970b8a159c2798a509173225c32e83f5125238cc5268593137522de415881f148e38cc494489187162f440ed81cd10e2225c40e88291121225e44b836d122e38cc4f24897923238cc500489183b621c40e683d711220db475589fe91233aac4f1487182d6478a42dc19306da281242bc709229520ee2d0831d0e1214843c8851f17ce347240cc1db03b20914485425d8b9a097240bc1db03b2205c18a8e53068a39aa40bce35068a38ba409c1870f3a0f4c8ba4811862a450c90d47fd927603544d647ef8fb21f4c52d47e79246035c48447b792b6029c4854793925a029c4d3478d86da31aa3bdc56d0d251dc62fd85168e2f1d44360429b86da295207fc717053503ce0798d9101fe3cb407d8f728b0313845fd42d985b21604169476f8dd61a5447d476d89c22ce23b5c24112b5005e00b800d017d157e09691cb149d126e2ce8427233e15ec28e428d995e1f7c3ee8ccf0326334a105c20b0d89064e08b8aad195e064c66685c9162e0f7424d882b051a207c66590530b3a33042ef84e9198e10ec65b428d8326333408b8aad0b9220ac40f90531982167c2ef84e90a8632da0c9c5c90e824a84447936f07fa0f5c1cc838b0d821e2c3c7864d0d9e064c2ce91a68327045c5568ccb0b2a19343128caf162e0ec46118cc727561b3c9028bf50abe17fc347882b1982207c2cf91fb032a064c2ef872101420484274828d03e91d4e29690168e9b27ac32f85310e9a334a365c25b1f89045e66386cb0396333c0e48caf09c2045a365c1cb199e072465780a10ea62c5c1ee86cb198e1d9e75584e115e11b2e0e58ccf039232bc3ec87df19ae335417282e718462f741fe86ca8ea7072c66781c9195e27ac3ec87df19ae3c6466a474d86e631da39bc73f0d923f2a39ac48709ba202c44f8105093a01ec20a847e835305240d4472d8c4a4672395c4d50f911be63a8874b097d157e65782e517ba093458b80d507b60ebc55680a70abe073c663920526c220ac4178cd7103e202c701810719aa1364194455f90ae216c40f8831032a157c0d746db8b7239ca36cc0a71b024e0224dceab198d045e36c8bdd0fb2335c4f587df19aa3c6458b83d30fc2334c5e88ccb18761bf494a862b0b5e1e740c381a5022e3304221873f0a82333436086b90d920e8461141179996123c24d86b10d121a2c3e285850e82045a36cc7d919ae27ac3ef8cd51e322c5c1e987e119a62f446659295187618ac35086cb2022178c1fe8cc11846121c06d849b0d051b563888f048d8317343e2449b89362c5c2e585cf0d82333a24dccc7090e16442d881830936333c2e485c719ae33343cb86da8937126c66b85cd0d81126e66384db090e16442b486d90daa227428387d10fb2126c66a8e9f195d1b663cb8183090e16442d886d88db713cc36cc8710dab20ac0fd46cb87a227ac35e8ccf0fc2334c5e8936f19961b062a08ccc8d7b17242d087c909aa46d235dcfa924090a369a684c684ff09fc14683a88d6b2e1c5df87d317791ab632786e5097d1a761a4834521a50d1e83a834720cd1a5e4f18a3714722524491884d13a119b604480830051198e3da85690ae21f248ba85e28cc32ed45c387df1779197e1e88b511afa465c35084be89ab194c8cb868909a919763a18a208cb31934980463da43a144c390463b8e861e3a30fc5c71e7d186e3af8b590eb101360268c13087218c43dc4009801233a230cc0091aad184e0048b368c1f00243a9416180120582221c0090885182e0048e868c1300249f140e180120382164c009059118160048f0e8c03002472445fb801239fa2f9c0091fc11796004891a8bc7002432e458180122a2a111c009044515de0048db28adf0024608453f801246a2298c009270914be00491828a470024923451b8012480a288c0090f6d135600491f8897f00243054029801200a2251c5cd0e821f12021c0450085079e0f3883a88c7011c219444585d20232207c3452429)) (q (ReplayFast.packedGroup 6 0xfcc0ed83470f0e35fc4c28983039a099a130c21307e629ac303821307e60fb42fe875b018a012c1c581db03be0764198826106c60c040bb8347878a0d341a3906a869b0d3434e90ca878b43e434e907486c7076c4c0872921f21a740ba907484c3084c1f7826106272574171895a84c30c0402581d904260e2c0ef92ce818b0314109415b82f60c02062c3ed13d5012e10983ed13d603143d2804b04260fbc1f683f30c0617f42fa86070d9a056c3ad871b14d626fc0ed84990e52298a0adc0c504260fcc53580e506c5031610983f1018a0fbc49c8935127609341da83ed127a0f5c17d83f312b21e5c0e681c9129e24240c088252701031610983ef07da0fcc1f881db0036076401080c513b626ac4fa89c9130a0c0407180d505c63f5c7f38fed068a3f2418a81771f79031610983ef003600841f880e303060fb41eb826102b607340e483c5018a164c17d8797105632243b5415b8306098410983ef003600841f880e307da004c0e480bd078a056c4c68313122d0f160098021017a262c48a831385c603549a5415b8f2e060c17d843d04260fb41eb815b19120e1c1e2426184260fbc010879707da0f5c009802503b2261c4e289ad135e0ed417d8313070e07244dd8147122202f450480a702520982189c3ef13861f540e689bc82b727cc4d4815b13b103164f787d513d1012e10983ef07da0fcc1f883d7018a012c4d48a7313b2255c4f986af1389012e025821307de0fb41f983d70f2a0c4c0c187b713b626ac4fa89c90772093417d880d10561b6a3dbc7d100950c4e025821307e60fc43e889588097031402580e504260fbc1f683f307e20f5c4d08a5f129e27a44de89d314b6093417d83b903061e5c13c881d1c06072449340c580960394375821307de0fb41f983f107ae0e2c1c387b5187616ac06289a114be27a44de89d3124e29dc5218a2d0f2e0bec12683b5104a3ce2062c6eb009630ec009802104260e2c3da85ab018a00941c3814707de0fb41f983f107ae0f1418989db13ea25644e48a35125e29341da82fb0306093479c80ad025220746e682788627009400981470b6e0c4c49d89ad0682273a189c797076a0c4c4a2894b127a24e44848f3905f609349af4313876a1e5c0c18313124a26ec4f28a2b049a2f5a189c183076a1e5c0ec87b7135e278448b824d1e7202b4094881d06263dd23dbc183076a1e5c0ec82fb0d5e24444da8e33025202b4130c81d1eea09847bb43c584260fbc1f983f11356262c49a8987133a2434719881d1052164a025c6eb04260fcc471804b078a26ac3b5c9a70faa26821e2c8e304260fcc1f683ef07e20f5c1e289d714e225544f789c30d5f1e5c0c182fb191210f64158592878b1bac02583f307160f143da85a70faa276c3788a4c878b1bac4e986f11c76290a1b1c6030bfa17d430387d10879099e3e8897a8427084c1c9840c8427004c0ee801b03be008413383c710260ea410980550d2a47ec062426784ce268a135c1db03b21daa133c6af078a0f04473826703b6077c0ec8ddd04d603943db8d7f11fe23f43c3836313d6299c1e28929038605e44a8853b1c061f0452848ff8f4e299a135c5f50c0e076438d88fd04d6240413488ff1f1d240634a81d911fe4f12135c1d904da09ac84b88ff8f4e1ddc53748fd91fa09b413590a291fb3e5c1348fa491cf1abc180895b039a1ede1e2890b130625ec2cd937f103a20a40e189310b7239cc522895c8d5f07740ef88e70751099e10991750f6e099c180895b05c625740e18a4484cf25f43db83c50026008405e83c103b6077c0ec86af02f205ec20e82671f263e747d58f8511fa3df2133c1db03b2268c13380a7212a42b482f8345122d1abe30185f50d5d1ede30185f50d5e0f140098021017a0f047d187b703b2076c11f90f321a2427c0ef817b02f2107481f907311fb0c544e548e78026006c0108187017a0152472c1dd03be0f0c67e8b4b0751238e4ea8a630dde299a46bc6ab07a233f2466c3f1078e45d245cc9610252242a45bc69714cd1bee30185fd0f921bec3e2483b85ce268a0c9c1db03be282c48c893f2596207441489ff1d564edc1eb836113b903960e680e514ce064c50288b7034e0b7c17289bf10761a5a45bc1c512a1064e4ea81c512a2064c502489181aa26fa0c9c3dd07721a5c32e8193159e28ea11bc1db03be08da41dc3fd14891f9e17d8c7c82df0b940b746fb87fa1b3a34bc7d314d516462ce85de81cb072c0724509921a02ac48f434989d2177a072c1c501ca2542121c013004202f480886fa81cb006c01081c501ca27541a4869707ba0eb40098509202202f43f38591124624341218eaa8fcf006c01081c501ca0f7430185fd0bea076c00981dd0c0e077c5e8831d10764ddc1c5817506c2476c3b185c9236a1b3c16c82df080e21e44148eab147516460098025028e164406b8a37133204a40538f788b233dc47df80a702522672284c01b0042071407289d506921a5c0098025017e22e40a38a3107ba0eb40c188cd0b22224449187e70b863aac2438e150a123efa448c3dd075a22dc4488bf514262662466c92517ea28da45cc6030bea2f4418e83d10d6122de1ee887910f620a440f8eab20a6289a448c3dd075a07740ec921707a20a4438482df080e21e443d8829103e3aac7198a368d2f07340e289190026) (q (ReplayFast.packedGroup 6 0xbac808883d087a25a4498890b01c702a41f8406780ce102434b81c90485019e284802507a20c4c136901101c60fcc1fe8059087a019c0508a0512a226fc06ec2e507e1019e012901107a209b418980e307e6073c02c843d18760ff403385f503ba181c0ec829102b60bd40bd813d027632b438f86750f0e13c40ed815701ba0af2071c02520220f4413683130f3a004c00d881322ea073c12188a52356016434e89691262242c175843d01520fc441e40258626004c0108025014202f40ce881307ae038c1098237018a099c13681b484cf004c0108025017a204c0718508846f004c0108025017a204c07182f30026008401280bd1026038c18983fd061e01620dac97b12621d9c4b640e38812012a033c01b004206d407140258626016401284e1147500964d18237004a019c1fd88131251009603380250c0617f4367920d061d08de11b80670626009451787d904ce180c2fe82f30d9e0314906898484cf0b9c9c0881d10c23544064879d03b607740ef83fb05a645d41e682f715aa0c3c4ea888f09561c940a4888313d508de0128a0482ab0b8c06c8d5080cf0c4c01281cf02b604ec0ba817b102601641098155018a019c0abc30f07f2045a033c1db067a0d1c18783fd0f86019c9489187093225720aac31300b2204c17983fd061d009634b8025006f0bb44be40258c8a1a5c20488130f3a0f1c8ba815505be0d342fa81db00260bc4012817b02f208f4045826b046e00dc0ab8765070e237c91284d904ce0aac40b898b122a1ff46a842ab9d0638f476392331d81099e48b80a71319055e8c387930c2e03764488950806f461c0ec8ddf1b9220643fe40258d2e0bc43229187078e47ec34a85790b561ed430185fd006e2a1465684b1004a19d41908a630faa29aa012c5fd0bea004c01281d90cee1d941c3870b0f0e051c0ab80ef1c0a38646fd8e1308d203720abc1db03b2377c6eb8df7103223aa0aac79d0c0617d41338155078e10248ba85710d624d220aac31302aa142413683d306660f34271834d04ce0b7c0ed81d902ae10f408582f3053a13b47cd8ee104e5055627182ab0626073c0aa8cac8a130d34187c30f1409138e17b826682ab180c0aa9294869b0c4c02c42ab82f60aac133807b05be0c4c135815b0666055c085834d145a139c0458a0e869b1394271808b1439055e19983131012207c1a6815713a6262c9c08914869b28b448f89950b1e3ada0abc80b10fe202440f8313067e24340ab834d124d055e0ed81df039e24644a18157122d0d361e38645232a242448883418b720d0219fc3b70d890aae133807b05be0c4c0bd826b02b6242c4bd896912c2163c1db84e50699099e062826702f609ac0258cf103b2256c4b4896101563e347bb83151f3d09ae0ef81d91969099e062804b19e20c4c009802503b209ac2d785a7039e256c4b982ab079a1ebc0a388b904cd09ae062804b19e20c4c0ed81dd03b209ac19f8333039e3ddc7c6897b12ca256c4b4890b09ca354406482ab07160f34169896112ba0c5415642ab84da1422135c26b055514264bd89650fb22612155c0c5009633c40ed817512c6256c4b480ab162909ae025831303b6077c1358943039d09ae062831303b6204c1fa83f7230e03cc09d813d02ea13641b382ab04d61e1c61d426b80962a6c135897b126225744b480ab07e10aae2fa86070555126617290f51fd90c4e0e58313039a2812199c3330a110c4e18986fb1d1e1abc24c85c906264d8c37d82c507fa24a41d882430d3a1e740e28a6312a2268c51d83dd014e3aac06b883111023724203917506e60f344ea46fb8d5e126418983fd038a2912189c1c508060c4c80882f3018a25f2189c4030626461c357892907621264121869d0b421e7430185fd03ba077c53189511462224482980a91b923dbc40f82f310f60f4420387b507520dc41fc874c8d9b499c82946afa50a039234ec1dd03b20b7c34b821307a20a4234bc1dd03b20f1c148804a8c8b06243ce88cc893329ac3eb8a62887b139451843f18db603548b243c583be07641e4833084f30b8413c88b70b8e1d0437d436382ea14ea1a6c33326520652199c0a7131109e613c82e086270f741ed81c5127109e645b85c91252299c0e280e5004a006c95e817304f20f24189817d02424b2c40e882913d625449db8a3a8627100c109807b12a2268c51d80d7251509e60ec81df06620484965881d105227ac4a8886d14a109960c0887910f609e440f82651d6d09b60c4826c855b0f6c5d142a5855a0a94867430f8fb229aa180c0a703210b8653387dd14c509b63cf83ff22e9099e8108f7704da40fa130c0d51fed03162fe85f503b607640628d4082b716bc19f40c59afe19d4180804b03b605ec0bc8213018a056c4fc826106ce0d1c4ee426183b21e1c3a08337140603942a3805882b707640ad87870e861d0419b89eb14a227541b690f70ea60c6c84b40c5818a1e1c025815b042720ec502415b83b60d9c1a389ea818b012c30185fd03b6181c0ef81d9066e1e2c072815b1876073c4a1830f0ec60314366852713aa084c87b9097063640da109cd2703b60764845905521421914810415b940a1fbc34b8a72818b26fc4d182e11409012e0ef81d904260e2c025833102b6031410983ef06250316109804b04c20e2c0ef81d906660cc40ba870b018a) (ReplayFast.packedGroup 6 0x1d8a45bc92b180115de45c81cd11c622e448d88b7038a2ebc16f8cfb07662d241ee81cb15a624445a483fd1aa6245c9b28bf917ea20ac3638d3d103e085c35481f30aed238e494891a917335b4471891b117224bc4998baf03922b4c8ca8c011aa62d241c693810b6a035c40e882903564edc0a48abd199924ce0e188e292631cac10b492f98be0b8c60048b99ada246c47183c305be4dac45c492da5e61b949e548e391c635b2495c2e719f524a662f82e519f524961db819481c71394071491b9ae6042648d81cd0211243e00b92488213246c4928109116f243c67d41098cba072c0e28cfb116e2b4c494859f12024c3426c8d531692349406b85c308ba0422494c3b31aa62d245fa8d3c924f05fc0be4925922233ea491c1c51691246e02c87df1246246c02c869d038607245a48c0115a6029c9148d5301ae23fa491c91b0386248c45c8d6c9247072402c8ad3124224767b58bae91d723ac48e4921969216e462f8c011ce6247e96d93809237238c67c491989ba035c47343258f42475a027c3fd0f3e094c73182e9186202ec1e78187064a0a642f88eeb009e07fa192c187079e02ec61883a9064a0a6245bc3dd116d245e6a98eab169124561e48c4f05ea0a5a443c88711bd24463e98d74921f1f746b8490d871a2af2485c695094124262e180d7041524062cf84e9261923fe89f88f491d7035406b8c4c91cf45946e848e585ca0f6c1268da71425238e3ef8cfa91af0bac8dd48cd9dd6186a45cc7d11ae922de1ec8b12853f20ac416880d10ca0a7a448c3d1097d221e00885029107194c3ce92e700c2455449b82ff27a510ae215847c9103135429a487f8b9a13e42d3879d0f62465c389838b07220ccc9c691b4860f0c1c95c48758e8a1cec01a48618d2a0c72343c4ff0d0d215e3cf91b516ce0e2c1368585107b1a2c8cb483b85f60dbc10d47b98d4e1ee240cc711205d1bee0b480b1016f05d40ad40b1816202dc014462d827a056a21cc3ff241d0c3e173815680a3169c187404d87a616bc026815b00a205fc21c862d0df5205e94f867683b30764014842f0a39204e2188c210c621ec2402c399072212fa3fec3fd097d1fbe2d085de8eab0bfc3aa47b787a612fa3d7c87509391e4e2e287be8693167c1a4477187ba1d861d88bf48df30fe425f46bd878248ea163c3cd0e160b1a336c66d01b2035459c466d98a2035c58241bd81c206f232fc1ef1b89186634f80348c2716843dc460f85d2203a21ec66b03de451421e890704ae1c0401a460b859e02548c9460996a6035c6ac46038b4217f48cb87b107160f34318876117f117f62588c208bf716dc2dc8b468bc716648544577a0a223d2135c3f3078e16ac135456f8c921c449a6453f872a45da1adc52b20f5004e009835a84d7004c135430f80260c3a189c01306250cce0098332868f004c1a3453180261dc2297c0130cd9146e00986f889ab004c26a45118026197a25fc0130d79008e00980228013004c004449180261862221c0131d65102e009860e82c3004c0b043c58026110a170c0130c1509fe009860881c3004c0704279802617ea136c0130921085e00985e283fb004c2bb41dd802615ba0edc01327490766009853e833b004c29840e5802614ba062c01323cd02fe009851a8097004c2884035802612fa014c0130051009613f81fc80434bdc3da401b8a1e00ec01a4013804a004c07287ee8027039400d897d018a004c010804b0786072405f88d726d61eda072c0250c06006c4be80c503b6076407293150789012e00d81dd03b249c40254193879a1c7a0abc3ad02ad00de05691711aed006e0128a670036064c01b8a0480371f7c02c819d039a064c1fe879f004a004c0ee801b00420b84072861304f228120cec059004a1eba0c9c19d0326073402c4193832600942fe419d833a064e10b87fd0816009417080e507920f14136812102ea1e4c0e581928ffb085c01287ef80b2299c3ef8a048f6f17f402c419d804a06723d7c1cd0339180e0e682e185c228122fec60314cd102e0128a67081617f402c86038fa229aa2fec1cd05e5102e17982178816085c2bc92010c0617f43674793839609e23b5c3fb04250e8e0f9933486b70f1c221404580e2011431983a286ab0d6c1aa83a8806b043c01a474d8aea15cc9048afd279d1cae47493de8acf165c24385668e53169c37446fb87a63552374c6250c461ec2356c03308d2221a278c3ad09e106860d0909082ab13840aa427f800a09fa063c03d018d089e22e82268137001404d42858b3a0a120efc1df0d591abe2d388568d3b0f0c981469787da4752322c59d2111181e11e929a8c03189492f434d872e0d32249c1171559010e314804287270e4c24945f58d4639e2284c0051cdd0a9e1dd82a6840b074c10243a787c20e9a248c79d24a51126440844886ff0dfc24844f187b2456a271c3ad100912663118c66861b0dfc186443d8c463aea1d2c3d11f710d361d28600868f17348f686cb0df10cce2e686f90f910c863ea8bbe86271734187c3c707e609aa155c3070dd109ae395920084cf0b8c1f84243827a30c211bca4f197a04b210bc1dd03be1e7c1f983a884271e745dc41b587fa0ea20cec8b71409055e1ee8a5d10d9019e1b682fb042d0096189879d0026006c01283d100ce204c8ba8189145e239416f834d05de)))) (q (q (ReplayFast.packedGroup 6 0x2d44bd80b704eb4bac385896d0e8a1e2a05bc171016a02dc67b8cf519c233ac63f8d09156a16d424387970302252c054881d104621cc44f81b38a0e22f205bc171016a25ec4af80b70a7502d62e9842126de073c05a81b312f222fa0d9d36f07320e2c251874126e2481c2e6812b04ea057c3c780af0cd217e20b8c9550fc21f643ef81711ab2359c6a18d851b06121c2c4879f240e334c1ec81b325f6124456d83b117ea2d4c0c4920d05920c9a248cd8325f636142e68d5909224a543048b530d42146c34141b3a40e334c1e885cd1ab2121c6b38ca1128606cc56d905301520a6c41186eb10a7227c48587b283671e7c6ac8187242616bc61d860916a616149c1826d0d0505c63ef87d90a7225046ae8d471b0e05c4385893718761a5456f90c920a505c63ef87d90a72361c1e88d471aba250465283ad02e22d5c1ee8eab17ea20ac56f889d12be16bc94a86950942028442941718fb214e43ef8d87037e06cc0b845398fbe174c2e6842126e21d040e785390cda25544b08d5b16aa121c341497d9a0a1f6c683497b9a121f4468349798a9a33d24bbcd090faa3412248c49108420a3c6c3495b9d961b6a429c363034905c66528d6b1a8e2b7c63883ad1c66139405482e507b6208c40f880b10f6041c20380c906da05c466b44919b06484c6c2432783120f24906888f08720ffc248875110a6493c8aa82570d120a644ad832692eb30cc36d8b1e92e734142a78cf481ff169c07f49718ad638724b7c14327a125b6497893692d723a43c849158c9e1202193c3271229124621c888f241a45cc429849092d30b945b6496787be0f6458c496585ca2a72004c5ab001120f6170834684db20f4136494387a215ac27f87b51286465a3b5c6290ced12be129876a836705942e7818904a60fec907821303664fac257853689cf13842738d16836706cc29d494b867e3c7c0948cdc928f0e2c14847b987a21c1c3dc47e786da1f9a3e6cc85158a04a469146c1928e02cc01441b58f3e094c0da4139879e00a40578139034902d63a085cd122205a405a85358ad614d22fcc79f0bf24b9c1cb829705321b043c7474b8bda17c42f7830924411b0611c82f48ccb256476e4539816e2442291c0d501ae312a13ac1bf0e8217343cf83cf030e238429c8275016a13fc28080af034a04e40148523013e07b407487cd07520b3c43886648bf317e44a592748bf317e42ff9274816f05a40af80af016d04c612291f308fd02ee61a854f1859013e0df92070b9a0f3c0c380bb18624b0c09c81310d820ff49b186c7009e1f24354851a8d83481c2e680e9128e25941cb86c10f8604aa360c5f50d821c5c28d874b12b20a6414b81f305e925963e491b525c63bf24b1c2e518d925863ef8d4492bf16bc3a28510816b0f3c09d8133016923862b588e092bb1a4c01a495b873a37024acc6a90d4600d24a3c9470051255e12982e90521255627084e51a61254e62d854f18d910fe9be8451087d2546334866f0069253e27084e51a6906f61fd81bc929b13fc29c494b861236aa39dc73b125d25269c785f4928f148c984494582d62d7a49ec169127902d60d280af815e02d24a1c6a70e3d25062c4858b1a7524fe27084e51a6524f60af802892772d543ed8b52926b2d5c3e88b5492231d0429d44cf899e244448b491d876e2fd2488c91d00cd133e2bb8067078e4c0c033891b0aee40444948ad316920e1c4888d6118be0b7c5d786db1056207c7198c9b03de133a494c1c300cd248e569891b8392019a011c5311482008a00fc5af003d245e6b887d51ae922de06b846a80cf019c2bb892319f624a45a483dd122e20ac414881f10f224d46b8891b15a60ec480888b71802101c50483731ac2230464d493587ba4a146dc901119363004509836d199a072c5698e331ac20e0e18e93770d3e07f210dc3731412086c40f838316b524a60e28066924733ec2bb80670b4234f46a984dd03962b4c05490530b32208c405889f09421a548cb83d1116e041c06b89229237072c033488387a22f423b8cd7d042d17ae06c820a83cf1ae429841e5842e3f2a0f1c84f075a0f6c1269147191102d605a802880cf0164033892a81a7078c0f285ea80cf15dc0338883245233ec3f08ad31aa635c43b888b71802029c9c08d511046032406b80d31016227c5a4810b241a223c49d84ab0d8e030c69e84ed02ea085c45e8f7b0c1a11740f347718fc235c449a8770910724a44418ad318be246c60081551aa5246e62f8ad3202234f482980a91046354c405933891072ac4617888317c205546734883985e2ac4494891b202206241ff920d111e337c35c888319ce31ec2da80d9076e082a49dd20d111e36e449949359afa4834499888e822b017c8fa4067a45215dc2d78cfb0fc235c4033801f9272007a033cc3b0e16326c3848d61037e2d24375892918be0fc436d80a11056056c42e812100ce15346668baf1a4a19d431d401f87fa0f4c0c3879d051e24d461d92950dfa1c1c03a82e10c0a1c7408a8309003e056a49ac3d3187636e41e286fd126924e66be851116a224d6170873f1f9524ce39c82e08ee340445698b491aa61dc469e492f8d4e1a8401a492b99f61f646ba491b985e2ac458d80e32022337a488cc5f15a634f40718b48917333ec3f08d708aef35cc48d88b90aee073445b48e38cae) (q (ReplayFast.packedGroup 6 0x1f4456e465580c21b3c32a869684ef0df4362419b84ee066a331c3c90f3e1c2c49b8d7d0d42198a4abc1ef12ad27261868c88938f325c1c38ca0938b318c62b838718c126064c08ce093874dfc5fb49c18faa350a4dfc73d08420b224decab50fc22b6a4ddcceb0fc235624dacbe50fc2301a4d8c5a7272221fa4d7c5a71d3e36724cbc99716ad26b660589ab8fb22f924d4d1bf1815264e60587d5180d07c64c981f0896b1fdc25a49a7a5b64dfa25ac0d7096926962d7929500ea1ed24d1cb1f0fb22d5a4d0cb530fc22c7a4ceccaf0fc2334a4ccc5d312ee2aa43f08d84932f1f545a949958faa2b6a4c9c7d50fa2360a4c7cc710fa231ba4c6cbff10762f724c5c7db1a85262660487db180d07c60f88d84882716e42094987830220949bf498594f62cf40aa8af68c5f02ac0548a92854b16bc18942a38c5e0a947f882a31fd1260e32a912c92cf1c2c3c54941959a2a7435f8ade8c5f43fc87282a12015178e17385e28acf1e542b340258c5e009226dc881128112d626d84b4804f009c33f46fb82be1bea35ec3ed0d7908b63118680808b08b402248118f0a2042164c2c923991cf605b91fc89230eb4248472d87ba259a267c04f099d0c1e39e83068c1f094c307461d8f0e1cb2063c61d018d09961dd826482df0db40b7463d8c6218f2224c3af08911b661dd86d88def1df437b49818fc2350a4bfc3db07ba2c123dac3cd033a1ed24bec03715bd22f60508415117925ee61382cd182d25be3f08c6c92db02ac171933892bb21846ce494f879a1c543d9494198660b8c5f2488185ca0b9c5e447f1952a12445e74051a3962cd4149404f809e1a7402840218f3a4a542d78020829b035c629412b896618da028c14d00a2404409587aa8c0313841cbcd5b0fb63562177ccd50fb6334a0f8c7d50fb6361a095c0512022053402783c305de1fc40e181c9011603a42068395072e0f5c0f8893b0cda16e40d7882b103e18040998d8b1b4625bc360872d025518068088881277a4f4421381350d8204ac300847e91031adc439887d15b638cc65047f1809e0f0c17780512022070c074840d072a0e5c1f981f10fe203a42e984ef09ce25043d647f182f205ec04093570d8101460a6804f00a24cbc0e1875b01d2174c276866d1ff6402c3c18d5918da1afc6c247cd98e21f5463640cf819e31b2234c4690a75141e2838c5301ae2c1a010c021125d12d62da913080a3014402781c301d101460278051078610341f986d08863095c25a40cf8fb631ba065c0cf01961fc2028c14d009e174c16f82ef03861b4427689550b9a0fcc16d85ef245607244408051086201ec3e6866d0c2d10c62408955086210fc5c9432186422eea440c93b11021f6c56e8c6f01c63512440cd4318da038c56d48739ace1f6c6b447cd95d647fc5b742db8da2018416d47ab97761f6c5de477b927a05f23b5c62327cd1d6e4a787d5127d1cee240847d0c4e48aa38bcedd231914e67fd90f101ea3d32234c4ff0eb510d60f7819b22bd0bf60379132855713fc15542bd8ad214da155c74f055509f6123876b047d053602783c32606013c0a68387202235f413e83c3081a0e5c98985d310e6070c431835101d2255427686d10ef60bf43a2866b0cd219443c5853b0e1605e40ba871708d203d415e8b8085fb35f4288856d0e761bf43d5895c845f08bc06a8538845f2cfc06c8b0a829b013c13e887306a2174c0a6822f0786070c07483510da2218c8c286751102022c2fa84ed0f99053602783c304fa174c43982fd0386218c1a884e7045e13bc07486d1086a19c433589790bea05340bc817b0baa01720a6c4ef01d205344a0c45d0e2d10d63c787911f061d14395840b0bea10d43e6817902f601723e6c0f3048e005c92b42fd809e09f41e1835110c61f3417e822e8f9b013c2e981c301d20d4427784e7029a15344a1465f92f61e4217ec6750f1e197c17e4469a20643ec87f8f4520761ef423487cc8f5b34ac3e88d2c85fb1e3c3c882fd0c663712204cd5b0fa2357213ec04f06a20f0c2e9894112da1b443bd827d0cd21444204873b8f661cec3c544098ada1bf43d58e4112a109f61a886d10ef6404427680e91afa1e7417780270cf61e2c2fb870b0a7609f49a48289081205e49f5815f26b22a143d6427d8ad615a413e497b88f6252c240497990ea102c3c5496d809e0bbc1a8822e92bf1f446a2495ba4f6256c2858fff01de3eb24adcfa701de3fe2013c745004d252e0238ea6928746e46b449418386013a3bdcd7d0f1e4b343a28875125e144412b877a921713b48c748dd8bda40b22c4c57f0b1122fe06c8b3285fb4b3417e4881a30a3c1433a8dc50c6621d2439c1c9009d1c5e3368f2c829b1b440a6866d20151a0e43a878e852f0a5c31782908bf348749f045898afa31d41d4453981ae3152283c0d901aa2cea248c3b9076e2ae2193c3dd05ca256a05ac48701b61a0a027c0b5202202dc02782c992fa05c63f087df1b0502de4bd87d90fbe361a027c5d3084202d402781ce816b02d427c80b702e225dc4be85cd07a2169c43f87b50d4202fc440871682e302dc05a84f9110625ec2e68912816f02d427c87e10fb21f7c05b893f1b0a360c3cf85cd0b4e21fc1d286a10d4e2d4c199851b07320ff42c2866d11ba356205bc7df0fb202d444185391b0d02d60b8897302e2) (ReplayFast.packedGroup 6 0x3fc13a8341135103fe4a9848f01fe07242c588b908021c2c1a08bff0a9a2fb47828b6492a7072420d82df009e038c45cc3411521209601b810902e207240278af314f20ae60aa8b38832b065401b82b902111d6e4af8d46882727046a34401932603543ad82e321510ae615c804f0392100440e88290db51006564858f13850ae602785b903920ae42008e73135220ac40f93810d2d10061e089e3067647ec12682e312de26521aac2e324c90ae62e6826b04eb0d4402783e70b7226249978e7301aa0934171914c832b00dc0848171032a013c13a804f06a2072419d89850fa22be453e8155167d0656027819504eb2bbc0e48a7502aa2caa0cac9970b9a09ac49d4037821205c415c8195125633ec3ef8d73067624dc1478d3d0d2a2b4c01b86ed1801065645c8355032a02dc32a84a30d7209d43ef84131ab509d62098cea832b22e41aa83e725d61e741e6870b23a224dc13a93eb110a30ec3c885710b0e1a5403a8401135a188c01a824d0d1a0ea417c81950fb225f46a34195830633846848ab5015a1e5c1dd882503290d564d18355074d22e64d5833b09461ae41d388b90fbe013c1728d5b073e302245cc9ab06760e9c25186b9009e136c675839f17c90e9e58f87df16a90d563858884857304240b888b90ba6073c02789b5049a136c17989a10b72060c4cc9207022e0ae41d78e7301aa0c9c1d382cd81d2383a15cc5d3059223044b94109982a254c0b8897702120ae41e0804f058e275462d42b9960a0ae4336858f18e22f244d38dd08573072454e410992ee254c0b881c902123dac15c8b05153a260c26782c7184616cc1f1886d029e20ac84d8547103e048496c8c4918b6277462042c78a82133a15cc95302121bb4637410992ee254c0e48171058e2c141a883f308ae0b7c084879f07822a745e48e03103a20a44368c2305720b32163c97712a607241a8876502e227bc4f4858f12f627144f8937f103a20a443682c706a927c65e58387178925ee4a9897707e6115c178854113e10d563cf83c1184e25ec15cd2bd021a0ae42bc835493e30d44631870b1e0a153461f49e986a22a642a089e893df0d445848b01070e150457f42c7870e0b1c60e49e9953e0e1c54b497793d225da4f6c1ef149d27a63ef8c3292ef05c42e981cf12a60a3c4eb8c368f8f0fe436787c692a7033c460895284af05ac3ab853a82e3095c0b881c31865095e12b81c302e231fa373c6e70611233665287d11945095e0e188cd02e225dc4f688c113da050c4f485d304ae1c44115866084af0f2412b49ed93d227ae4f28066919b070c0b888cc93d3013c0e188cd837e2ad4675815517c9095e1ff8189241a223c030865304ae23324f3c6bf19d51cc63988cae935702dc2d5846e92ef05c44d581c312ed26ae0e181711a1226ac0278067016e23044f2c54119e927763888dfe9357279426d80b71356277449b49e5838606fc55a49e3a0220cec4c949df85c627624eec24d12df1a5436c493f87922752237d1d1016d095612a930882e305c4237896e8c5f1384628417188de05c431787d90fc232a4909920d192a2a9435c85b501b20ec40aa820b17aa4044646480d89c2324a317c17108de1f843ef8ca682e305c4237862f099e23043f085411acd1b8e2708acc8c5f0b940b883cd08de100c2e981bf0fc217ac061893f05e613b44c0862f1f4117ae370899882e305c4237c9dd0dc617ac60a846f13bd17ae26789e3101a16cc1d887d9194a48348088c930d7217ac64549e3899e11bc3ec88c113c315046b549dd8dc6277460a840313c2019c460854118b5278621089df8fb231c24eec6e313ba203437189dd17a6055464949dd837e1c2c3ec91d1126e16ac4ee89db15bd27768e885ab126e1a543ec870b05ca276460589db94b248324ecc24d0db11b8e37189d78fbe31ba371c6e310b927563888c471fa21e443c5830327b91b8e37184cf0fbe2ef40f78a4f0a8235a242ec7df194520360df8aa28dc71f7c60486e3037e2b72371c1551ab511be1ff8662828b1c440a2822a84c7060c1f1879510da20ac40f880d04c623d218fc85d063d07662d281d888db0fe43a1846182ba1b8a21fc43f08c211b42378f589363116c7b1483d86ea210439046bb8ca600d2343c5710af226c45b343058432455a09ac305026a45ea2b1c5bb0d750e0e0a78e9310d90d1e6dc838283c7207c75b81910ac6078a004c0090d3e1a9441e851b0e0a1a1a004c5ab1af2395c00487150d920d1a4e9d2bb24c902fe36380be8d970ff46dc89d3078a0e344ea82e10d9600d24eac6fd23dd274e2fb86c903c909e634f86a504f126c626a87c8912f20a444b8abc927319c40f982488ee34b9c38e46f38e3a1d0c13f878a8ddb24dc38586a10ee21e2a1a7c3fd127215a49b187c90d8e1dc2183c4f913610946170936281bf4af43a1871d0ae615a436486c7060e00d438380df0f6108161df879505f6048c37683190de620341a7825104091f063e08d76897f0f3425f46bb83023ce427980ea8ac3158424385c30d75147e2ce851e93a316ec10549cf8d72005235dc6b90d752736398878c867318a419c41b5830e0f3c0da49618e8200724abc3c912ad19564b08ce085731d0c431871d05721a4432a47d599421f546524995932a2b7a4c1c71d021a260c16649cb95b61f6c56e469795be))) (q (ReplayFast.packedGroup 6 0x63c4d0812f00ce133c90380d11a0a31b424983ad064d034626d82f313421f840688c3301aa0b32097c0d3019e26842e982c9025e40444c084e50a92341463680dd014218b44e0412f825e033c26d85d30592034c0c789a11a0a055c0c2899c825f174c06782c901a64a544d087e1058626d44ba8c33195e0d0441780d507ce260442c827906aa1ae428b41118b1e34144dd89b509c2035c4dc40d3819e4792068c9a103061f8465789b512ea25f461940cd87c20bec1db81812702029c12682e3103a208c680885510a215943cc879b06aa0ac413780c9019a03440e982070956034c0a48110819f070c097869d07e604bc8d58bbb019e0fcc09791ab197e40442e9895509da03a433690070f023fea097c12f2342033c097814d03ce0a941e38222854b124c16182a515a62b34189932f276e16ac35c882f096a2b220f3c12f2342053409780cf03ce124c16182db054b0a9448d42db953a2b4c5488313068216ac564414d825e05340f3c1c915b506166ac8c0718da2b6c126834105c630ec94a8d43070218ac34f81e6829b481c0978549124504be067812f030a2c5c5a9814d0b4e0c4c4ec412f825e033c0c283051ab2301c16d8cd2860b063c1e385d30a920bbc18985a70b562634061895509da029c8ca877f197e3ed2177cd53199a300416dc91f276d061609780cf078e008c0c28223a32a2eea0c2c955240e163c0c289c10a9e35820c2d20707e61a1c1e3879f0b4e0c449a487130e0601d4302834d05c2117c0c2853f05aa465406482df21522d92011c3c723f61a9434f8022829b20ec5a1412f825e033c1e3830b044624840a68af3135e47ec2a4869513be2c1a111c3f306264cbc2d382db09a21a2485f414d829a3564603815518d905361618c2312de2f72097c0cf078e218c17882df240e0c2c0978955029a2bcc4d788eb1aa105362e984ed12aa03a41e3886305be481c0c7814d0a9234f4600834118bd05360618acb07e205347b9412f81d20f1c1f9826b0b5647ec352869f04f215cc18885310f8e11841ba822327060c141b3816702ea076428e84bd2611008e0118862819f04bc34e893b099e033c36d82ef1056207c185858f067e38cc2a3854910e622e438d898b1a9104be09782ef8392272a097c98912760fcc1859381103a20a436d80cf0f560bb48ca838d071e04bc17793b7072d04be108880f083a04bc7cc9368935f26bc2a48b3a935f149c2a48b4115ea26bc5974a0582aa2c32501ce3317e50e0e17d83e3070528063c787910c66085a35ec24d0d792666293899893ff15046164999933215044af8155155d26e617390a8864f0db419348618a5a138a349c7410f1d14a60c19205106614a20f2c3ad27ad06ce39b869303c902b66bb8823113e209c0568ceb036636744308cf4836734246758797036626e24f0c52713d61f644f049fd95be1f6455a463598fe1f84650425187fa04b45278199136e18d4128485d90ba31fa4fdccf50fc2359a4fcccaf0fbe33524fbcaf31672367459647c18a4e332c4a98bff0f8234e24faccf50fbe35a24f9c54719b11f6e65087db194527c62938952929f124c53c878d15451c565828c230212213462d436585fe0f344a78715272d08661b28367071a08641e245298b6614a21cfc9f11ab60e7c63749f18fbe30cc1cf8cea93df2f943ef8c088e7b174c39e828d851a33524f4cab50fbe2b724f1c7951911159e00691ac853f21b40a78183075a055c1b682fb053d14a6294856693bb24b463f497d87ce25f24d5cd6b02523292391c7430c761c8c33485109333339c2a08ce489171f5c63f4333a58e1b1c199416987c60f74658415f8f3e173427c825d02be05a424581d8925b26ac4cc446f88de2662138c3b704e100861e7802084db15d41364185830a24b24c2c99927451b9e1ee898481ff149c07f468787221a1a257c189095d00de1858036823b047437342558166095214fc3e1053d0456016811484370ec410d4021830e0082136c56d04d924b61ce892c90af215c3e2471b884e3c7c492812101421c6c6ff862b0b9d1c6e6ff93cf09f61c6a4ecc549169127561e380131b7247ec34f86690d050c260af816b0611271617d849286ef16e41bb449f8a16127a4e1c27b094527062a085491acd269e1c58b62930b0fac1f38c3882bb15cc9b1413582ba04d24c1c2fb270e21b24bec2fb192125ee0b3817c8917063424548d5828e062c46a45cf9dba4692245c5a50b0a122c0ec41659252173c0b2913292ef14b48374789a22e09a48784763a41a3a84344831c8d7b0bec1f089868d270d3434945e98f1217a43e2468d851e073a2b8d1d10ae215a419d89370e161e743c5879111d217a490080750d6217fc34686bd0ec525be48f91ae92bf2f7c2a08be092a72d0c2a08b48821b4f6408649458e922512412d2ef0ca212023a8c75125dd1ed61f7845f0f921b2436385690f691c063808824922f10ec5fd48b99a521f6c69547518cae14ea0d1c6c90ea2068a412c70f05c2483210ac2150cd6091a3e8c56b2459162e1738b6488d30b5c169864d0699106e234853688030f048ca427584b24c22124ccd50fa2335a0cac675049100de267810902e203fc5a480370682300201bc109006e03fc2bb8d3d12360f0419d91fb122e1a5420d8ad305be276460040ff806e06540848825009e) (q (ReplayFast.packedGroup 6 0x2bc067802101a3174c074866d01a240444aa84ed039e16bc288873f023a3fc42028ffa81a319b407485d3039e03442ec8102824702bc06780210616033421080671162484c1ff920d111e17440c4879f1d421d8c348812302330f44109916b0231048e4cc89fe823b316417a410385e6136c7f840d187a613b427783c50e7e19a43c740cda3ca4dec4f58911009e1bec4e140af815e008490680d1019a033c26781030fbe15041118cf48207008405788b1019e27e4447920d0e72034417088e9019a06fc39284cf0ba6341c43082df0cc207cc49c82411eda3af2068c0af037e033c06684cf13d2124406887df0a8233d401080cf186602bc90686b9111e1cfc2e88189019a133c2d985d31d424b9c675868f01b2151c1058cd90caa109c2d289490b7a13f4059852f08fe19d433040d1819e008405788b113f2223c39280cd099e341c63782e510c102be06880cf074e03342678021020604f4057873d0a561e32081c0d1019e0e9c06684cf009e00841858ceb029a27a41e781b5015e1cf408e886d105622744f582430246219c45e8654815f0f3c0c3825307fa1c7495e874308da0c9408185690aea0b840578139052e0b1404f414d819e341c1dc858d01a233ac0108737074e033426785b30a8233d4379873d07c621b40a78bf5105627cc84d8655103e109c09089251bfe4f3c05086ff0cc9048e2d4877281a3033c066812301a104f606791e48247133c1d387df1866013c2e98ceb13d614a432a8243039d034606783a7019a133c2d980211a0e31bc4bf82e50db603540ab882f13f2216438e8d5b0d7213843b3843b05661044936805f005a48da066c0cf0ba603444df8929241a008444787390e4a22c44f789f9019a0b8409187df025f1cac4f541239a0e0b9c43040cd8042034445880cf13f2483435c888f0e4a27bc26d81230fbe30cc06681bf13d1048e6838c6f06da138c9cd88e481a3033c1d389ef00420344091873d025e4dc4033886d105622741878d0719d627cc73e865513d604f46ff93cf04fe0572097c0cf13de008426d812f0aee128c35c839e825f0f8c17d8183019e21b40ab882b1a0e278c6194123819e0084903871d00ce1ae409186f3024f15044fa4123874e27bc26d839e81a3033c1d389ef004227a49c0881d10521b6c068873d10da15dc9b889d71865034606783a713de27a49c0881d10521b6c0538021240e019c09784db0cda18bc06840cf8386033a071cbdd0926308c0aa8cc6819f072406740df917e2bfa069c0d7020e0a1c0d540cf80420d4406783c31ed6133c9b582df05d6034c1c3901101be2a1c38a895301c6150469c40df9ed61c7495e87430ad21c8c9a486590f1d034e06783c326d63dac5438f6b15d20bac7b584cf0cda05b416f80d116da028c1db858f03020b7c2d984110db60f9c4158547103e3c7c0918bbd0f2a075408a40d187e223fc63740cf8042033c1e3838706a2034406f86cb232a254c54382ef0a821f02068c021019e0f1c9b582f101a20084067838706a2034c0a68ad281a70e1c1a880d305de2d22069c71513e225bc09340cf80420d442bb80cf01a604bc0c28a7915e62ce42a08e03014e2d0c4118547113e088c5948e7d08be4804596872b0e7215cc2ba842703661dbc8c64185840a06140f3814c840b1cdc1f9822308be1c943958739069a08140f38207092508165ee8383040608145b242238d8e09fc498878a840f21b44168865029e0f8c17d83f308be1c941a98203150e081617682d483cf16cc70180a7103a208c414880b10da331c27080d71aa204140d5854705be01ec0a48cb7170205f47829389032904be06986f3030a04bc4f841858a822ffa097c12f029b1504568412f8b6615047018d4d103a035c414852d0355034e6048b5515ba4e0440e8541105235a443686f319a9033e01083510aee034c3ca858d077204bc0678b1714f22bcc35e8b04819f1e540678127029a1c5454e412797ba2ffc4268a90819f0ee42c6866d019e2a745e4862f184642a417d8262819f060c1dc858d0f2a16cc36d83e7105620b440f88f710ca05345ee8a9117f6053c0678bf521362494127854717ee048409380a1040a2fb43d484270d2a173a0a6c6db10560f9c0c1896f138a3222097c3510aee03a433687430e3a174c31d864d025e461427784e70a56403a097c2f1083244b450a40d398122d5456e896f18dd034695e87430ad24d2462c8770819f060c4c140218042174c06782c9242603440338439019226f426783b7241a1ae42e881890f3e26d49c080a7103a208c451880b137613842da820b09ae041c4c0848505ce31a44b940d181a216cc06785d30592008490989bd076e483435c83ff111e17443cf830b1376034c80883d104a6260408c80c90415034e06789bb09c2174c1648021242626f42c7888f0e4a26d42a48d0505ce42a443080c922a22672068c0cf0ba60b2401080d1074a169c4e040d1819e174c1648021242626f490686b909b626d49c0881d10aa15246368d05019a09341ed899d23a60ad2010c5d3019e0b240698c3b252a18ac06883fd00420ccc03340218a9203441fe80d3019e174c1648bbb025e26d41298beb004104be2a480cf134234141ee80d113762eec2e982c901a64a54173876702ae0284055899d02b62604108817504f20d9a068c0cf01a6) (ReplayFast.packedGroup 6 0xfcc0e180ad009a041c8d58ae8820f008401181c3015a013446085d3020e1db408b8b40820f008401181c3015a07240268a79002600dc0848a05167102b61f9866306a215c2026c023004207241f986870782174c08387b511ae0134056810d0012255408bc401197e4cbc0d180090d8e06742769115177504361778ad2815b02b40104107804200dc056c02311822702026c36505fe17ca011c023009a070c49a404d8042013401181f1009e24fc05684ce809b008401181f11352013420082370392250c34b8a09103a20a40838577128a048a083c021004607c44d4804d080208dc056c541128501360108023002600dc084896f03921a5a011c023038624ec1a88577009a3dac574404d8042070c026825113e101360e18af30392057453c402380463dac0b680130046008402688d7021203547b5804f0aee069c08380e90159041e2a08ba8815b0fcc7b58199028626dc096871124624a840ee87910e7e1fb480690090f4e2ef2026c02307e646ac3d5402387e60084011835108ae15dc16f81c9009a094408680ad09c2160437181e71ab502b62a08d4d17fe12b4568404d80460fcc01081c908ae0b7c1a8857705e2004c08480ad034e03a42a3804c815b16044b786e2809b03543b285b90806004c2e9841107e223243ff836910d6234c1bd8667033d008e1f98021078226240e4840d13960b7c3008d5101ae0e5a010c0210026070c58740218046133c2a080ad00421d9400989c6804707240268023103a20a40098ca503f6324a026c0ad00421d940098351138e150464d402380262a8c9c08bd28043008426780130a923282010c1c9020e02b41e39195009a004c55180a70faa203405685d3197e008401180c309da3ed43bf8ca08047004c55187d5020e02b413580230b9a0bba083c0ad0026041c26785410a92271a083c01302121b6c415881f009a4e040e48aa2815b004c46680ad1ed62dd2056c04d002623343ed83510aee0724551896f2702042440e882910da150464b86f318ed01360098bd2804315245bb40138026008402689ad009e24ac05b85d3130a220c2a08106809b0084009804d1346045c09c8021002601344d183b50ba6261405b81810b1e4e04410885f029a1e5c3ec85b7023a32bc17d83e5130e093461980ad0026008465782fb0ba626140b181070252153466c8f050dd60c8c01085d3002626140b181070a9a336433a878f259a02dc6dc81550d3e216c34188e282c700842e98013130a02dc38481651e0a27ca0aac3fb0042174c0098985016e0c74083854d0a823364033808b10b6483c15f8194823b05342db87d9030204e40108013009a268c2e98985016e058c1fb811d015b02b4670414da702207c43d81390042004c02689a30ba6261405b8d0905ce038c66b816307ee04746a384e50bc603245a7892b1aba25744f0411d8042174c0098985016e0d1c10c81070e9215044954117837e27f2067c65106cd013601085d30026261405b80cf07a630ec94a8bd10c56041c09c81170fb20534026854d023a33620a6c0210ba6004c4c280b717a21a7c1e2866b13ca053208bc0210ba6004c4c28139016e033c1e98bd1020e342408b804d0a9a34b408ec08b1215045e94a8c3b0c560f4c34f83c50cd6047408b830f029b1a0c03341398042004c5df87d9170d041e009802119ea1f646b540cf834e174c0e780138392004c08383c7027246545434013820e0f1c09c83ef081a0b7c0a6869d020e0e1c1e391950026033c40e882903862ba40aa81fb174905560108bbe8027041c0e183870042004c0aa8bff1c66150440e8c01105227543a2853b02922bcc196854d17dd055608383c723f61a540e1838727021b6440e838510522ba47558ba90a8215345d789d51719053608383c7232a00841904139820e008409c8995070e070c568814d153a29e456483410a82133c548414d820e008409c899503860f1c80891fb1b721a7c0a68a9d14f21b6c4178859152203541f483b505c6093427a82f905f6124c15783ed03fa2ff20a6c02115bd04e60838139070e070c0a68155030a06ac1638af2835738cc40e88290db60b1c5e44185804217ec62d8d39067e20744148e73168505560aa815d85722c120aad381103a20a436d81550cda37420aac02118e10536083813903860e1c1e39011002647ec6dc869f029a2ffc2a08c0110ea3164178840d0a760f5c0a4837715d1053608383c723f61a5409c838713be316c2a0854d1882275462f4139820e0f1c01087cd0272104c19f881d10521b6c09ec1c3132d04e601091fb20221a544ef8992823b19ac05741078392008434b81c3023a1a744d49381103a20a449a8107024709249db8408820f008408e869d135224d42049381103a20a40fd93811046202c40e8829014e0fbc2dc84e101ae041c0d582df029210344868bbe823b008449a85b90b1e07c44c78e731056207c19f8f1f27022494719875b024226a40508943099e151c3d68427279e173c27d84fd01d21a8c4a882550a5e11fa08cd3b7203e32ca071c36d03c9033e19f9381140502be0fe878e8043008405780e3019e040e447920d0e720b8447487070f21033e01080cf015e038c00f91e481c7033c01081030842019c906888f0e4a22c405783ff0ba20624091879f06163a8434881191102218407141038246))))) (q (q (q (ReplayFast.packedGroup 6 0x40440cc41a3830e31fc1ee813b154620ac40f8c9301ae16fc05382e7141211ac64b84d902aa061c63f813b154620ac40f90531916167c2ef8c9307621d3421d8c82833b061c63f813b154605542e4819f1056207c8298c8b267e04ec551882b103e414c645815509d20674641419f830e04e463f419d8876324a0ccc7d31945061e0e681548027004c16e4185802608a20b8c0130aa905b6009855682cb004c2ad416380261f920b0c0130fc50576009855282b7004c2ae4155802632720a6c013180505160098d3e827f0eec180413d8026071464e413b8026072c64e4139a03e324a097c2c926ca03fa084cd2b1e9e3362083cadd0fba2b6a07fc109020e03fa096c7a10f4600d206cc0d90cea04b40e38b86825b04b406c866f024e0734619412d81b219d44808ae917362e945c384dd0ac104360868a7f01562a0a086c0a701522d8206cc4030cde049c48085c90cea112c5cd8b6d025a136423c8473174a036408681c10842483454380670d720ec44e8410d80262db45d280d912d2100c17a876501d22ba47f78f27016a00cc3c388c5021904b633a866f024e2db44808b9b12d24c3419485a3177a2a1c96c80a91046202c99c8ba4824f049c094412b8b421442094c3fd17f1049e499936482470e2c2eb411d8c5208ec33d40dd81ba341208bc4b326a1044607b8fec81f314e407c81011e51043617282608213360c68287d31b09041e3ee87cf1a11040e5de87dd170d03fe6c387d71a0d038625b812a81bb0b9c60340d185ce034a04bc013012d01fe225807e819b1f4c5ab40b785ca0f6c76591ae815b072c02cc01300b1027e35f8d5a80eb279c619404fa0a6322a026c0d7198500de040897a80470f240f78beb12b24cd2010c2e715e5007e1738bfe8027174c0098021004602dc4c2801f051e4a0463f401f8026008401185d3130a02dc00f87d9250227f449689370b1e0ec46a386950d8a02a4411889f0942357200fc013003e008401189a302e20fec05b879d0ba6261463f846f0e1624dc2b4856d006e35f4257825303ee04fc18181bd01c20b640b08289013d00de0108023156a004c4ee8ce1016e174c4c28c7f126e1a544d68d9d19d5008e00f8013004600dc0269213051e2c3a026c023003e00840df83a68047008c026804f067624dc38586ed13b60134011804f0e162214460801f12a5013e0268023003e004c587810302e10136011801f0042004c42e83a702e2223c90687010e7225ac17040238046007c01080130ba60b2431a89a1137a0f340b8920d0bd6163c1d889bb0d8e1b244c086c5033a02a442988228047008c00f8021037e2c7a01bc01f0042174c16492131341008e0108023009e00dc02688c100ea4dc41a7895e80eb00dc0118021002605c4066404f80422ad401b8023009a47442b489370d2a097c19d870b0042004c4ef810907fa4dc49b185e9033204bc170404d8042004c63f40378046007c01080130ba6217458f8171137e02b2011c01f0042004c2e982c90c6a26844de83cd118205c490686e10d8e1b244c0819d0f661a540118d9d009d008e0108cea803f008400985d3034e007c05b898500461a3494040238026007c0108c7f0ba6261405b828f1fb9007e2ec804d034e00842e9801f0d1a008c00f804d004201d44f4803726e209440938066806f00840098109006e03742a080a10e5e27d203ac0750042195401183dd0fbe0ec405dcbf51ab5008e00f804d034e00842e9868d003e01d402680210caa008c05d80210026174c0848037068227bc2a08cf5028a198200fc04d034e0084009885d01fe041c551801f01a1041e009807501fe322c1ee83b117ea324a07fc0210026217402681a7019901d6026802100ea0cec07f87df07ba008c1e592c30b5a04ec4f781a505ce02843b38d5a81ff01d4010804d0676004c08383cb258616b409d89ef034a028407f410780ea0084026833b13d2041c4f784cf004215042a38cf510323362083c0750042013400980a701ff099c08480bba6e202b612889ea80eb01340d380210026217436580d101990136010804d09c226ea026c5d300420b240098635118201344c080ad13f602ec4de8075058e26d205dc3dd00420ec45fa89ba815b008402685d30592004c31a88c1004601d4027c0bb009e2c0a03ac5d300420b24009863518761c1494a818713020f3412f8341134a09ec03a810904b64b1c30d8fca809b008400986350ba60b24808804d0fc20f744da82e7015a26f409d815b01421d9c4dd40ad80420442026c5d300420b240098635079a47ec34a9011118202ec05689bd0276056c0508267009a042205dc021136902b64ef80bb009b002458140239f0200860118021015a070c460804d009e254a026c0230042013419d80ad038624dc34a828f13ee29e2026c0ad009a04f2056c023004202b419d8955004600840568937067603fc46b870b009a0f041f7840d05be0a3c34a88c1020e2b7c5488ac907d602ac3b38acc820f030c2e984ed020e47147db810d181624645fd410da70236744118d4d113e127a083cd471a622fdc1f580a70ecd03fe0118021015a24dc00980ff0ae21a8497d80370e1623042a089670f22077c6c58ba8815b01340108023118202b44c989c1099d02b60268021002607244ca9381103a20a436d810908020c82026c0230042) (ReplayFast.packedGroup 6 0x7de24384dd0939073e05681ce83eb17c410741f38dde1bc46b441b38f3a06ca068c50d01a107c6352861883cf011c96241dfa3ee10cc023817c837f06fc5d241dd9ab607563e98d5c8393345c62080db1651070e2ba85de836b1aa40da414f829e2e1a0dfc53d15d106d62149268835b11540d641b38f3e03fa0d6c45d136104de5b68137174901d603a8d08835714ac2969086833b0e2c85e416f8636013a066c0cd16a9053e5de87dd177505165a980cf8fba2d5205bc1c3016e013c67080cf1a7a05bc0a281bf198105160a280cf1a7a05bc67081ab028a02dc02781cb15922e6c1ec92851a8a166c1d8886d0b7e053c415909b103e23dc090937f11ea2fdc05081ef045642bc0fa416f99c2350c3eb8d470366051405b804f07f212fc0d640cf99c2033c6a1816f0fae351a0b7cd43028a02dc02781cb159233841d8875519820f641b887dd1a8a0f340e287fd165a312417281dc819f05142e380cf1a8e1a4c06c84eb122615ac98640cf828a02dc0da804e816f0c2c05b819d028902de027814503962b240678d3d03aa071459683dd03be350c05b8b9b03ce34e4719881d105246bc7388c49019205bc30781c883cf051432e8d4703e2312417281e683e305bc44181c883cf1e5c1ee81810fa6164c6a2882b1106213c5fb80a71391077e0678d3d028a07540e28b2d0b7e0f740e58ac90fae1f746a38d4501ca0ca45fb84d91a62029c17388b683ab033c69e840319820db405b8d43036706cc2a28d38819f05140d581d5019e350c1b983ad07ba0776203887910523aac69841d5819e350c0a282e705ca2fdc62481d51a8e0ff444881ac83ab1f5c6a140cf816e0db40678cc083932fdc1d88145031e029c17380c3038a2cb45cd81450b4219746a380b7034a20ac40f8e33032234e418c831515561c247d282391f2d069610883f5065a06946e8416f828a19740b78d46837f051432e8d47036b4a140b7c7d31a89033e0a281d5028a19746a380cf009e4a140e18d450fa63382067c16b028a171c3a492971a7221c40e28b2d0cba351c719881d105237440a281c5165a2e6c10880d5189102de0a281b5009e07246a285a1038a2cb40e18ce107ba02dc0de81cb1a722b2471981bf103e330443d816b1426033a05bc16f016e33020b7c14503962b2469e81c3038a2cb40da804f02de213469c40b7838633840da804f075a05140e48d45038a2cb469e80b71892072c56483dd0b4219746a381dd1a7238cc40e881f105221ec1968a130292033e0678bf683bb051432e8d4707ba2f44441838d17ee284c43c8897173507260a281cd036a013c0a28ce1039219740e58cc1159205bc0df8d3883ab072c56441c999c21f4c6a341b5828a072c56481c3036a33820e1c1cd028906d60a283b1038a2cb41ee81b5080e21e44148145038a2cb480f8d30837f05143f38e330536351440f86eb10f6485c1de8bf6836b0b7c0a292851a8a0b9c1728bf718922e6c0f783c904a60a448a280a10d2a1f4c47d8d470dd6049c4b5812882df338456481c9037e05140e1804f036a2cb40b78d3d05ca27346248d4704464d920e4c36d009e070e5cd86d50abd06fe1ec83b1080e21e40df8d3d036a05bc59641bf9052051443681aa82df05142ce84f9133e013c0de8d450f2a1f4c6a3937104ba31240a4816e837b476c0ba86ae836b07140a241b399c233046a181b3009e1f746a28145038a2cb43eb82c31a8e04ec69e41b399c2350c46081ad8fba35120d5c1c51659068e1b682fb04e21654153826501c5033e28887b90bee1d1c06780ae833f1c4485d419d839a33820ccc45d246905369ae901e814b053405281c515e502960ce8be507ba02b454883b1180216fc0a6819f17ba19740cc8c0b05ee0bcc05283f504221f4c0278c090b42068c40e88291ce206b40d2c0c902924cdc1b0838d09aa14fa0d1c6c51c6606920cfc3b1029a21b4415881f0d8a2fdc0cf8c0b1202245c5f6419f829a27343e9819f009d06665f283dd029a1974605819918124a140278b65034620ac40f8e33067e06965ff834717ed068e2df8e710b2606b40648a53179106663e98be4814b05349428c09014a06645ee40a5829a4a1460483dd0b7e053c84d81210fa602940938c0a833f4a14604419d839a05320ccc65d1be5061e085913d032106161f380d513a646ba0aac5790afe063449e8536827b11dc02388de82731e140c240d188ce21dc8c58170809f013c09e8b0e809f061c63f81550272326c0688ca10332328c0278c9702761f5c652413b89f216843ce85c7100a21fc18385850d16146c79f404f82aa066465185a101a2328409c8c9b0b8e04ec551818718fe0ec41ee8595033a32949038c7706e2177c26c819f182a0b9406a8407215221ec5e9881f2022013a0cfc1550272326c2e381991946168409d8aa3030e31fc068819d194a177c26c859507fa324c44880d713722f4a0cec48b194106660688ca1030e1f7463f40d182aa04e464d813b1546061c63f819f1056207c8298c8b01a2328c0ce8ca526e225840af883d110903460aa81391936061c63f813b1546067c415881f20a6322c64985c30b8e167c2ef84d9202206645e98149014e03420cec1870fa631fa0ccc15523b6404464b8a0917a504e60c38c7f02720674652818718fe04ec551882b103e414c64581a317a6)) (q (ReplayFast.packedGroup 6 0x56c8108f8d015a14140898c130186241c0a342c382ea0a9e02f9021005e01fc3ff91c10586428c28782a685870ab403d8033213204243138059212e1ffc8e087830dba1e1c0b2815b0a4e141468883290e310afe019909908e64cb484e42b98066426400180f71fae05d49469055097a12ec296820f02af01640ab81d6856b1e1415842b3a13a3314158c63f02ca0abe9958264806700cc156c013214900ce03d841508fe00cc3b287872146142c689918b02b500ce03d841508fe193c02c803300be0ab433986ad00fe428c3fd87ff0dba489c8e08035055e09940b886430a0a428430e86890b42064a157c5270a5a1d7c82a835f1a810ab603d841508fe4d14851850b1a2622248e082a782b61df484b40138ed2004a152c17920a90a6e321864b2142236c845428f8a5a0d6a144ccbd264e28448cd42878dba1aea141c6a50c661ec213fc2d71faa1f0c882427b95be1f4c56e42798ad6075a082c0a901ae13740828807101220a440f827784ee3aaa138c223216509be11190fc84db088c8884171889605c20b2c44b02c909ae225842284cf112c20f415d889605720adc44b02b50996225844684c7112c22042618896199a011c4df004509762a8802284b7119401142518a96008a127c5430045092622e80228487116c011423988b2008a11bc455004508a62298022844f11440114223889e008a10dc44d0045073e238802281a7170c069411983f604620c2c2e30309027e04f8d86833f160c136413d8c4e04f20ccc3990d0d025e942809683070b9c10d415f825a110a06cc15f26de0e641c5937112c203642e687410332067c349864d27561b3c8cb868f0305067e2e687410a6906660af87410c3d057e2108351039d036604b874106c64dbc1cc838b072a4dc44b085cd06a21d04111815f0b3e24042ef802301b21e3c19893ab087a08ec0d484db033103663a0936f072a0e2c06c896082bf1d049b78395071625840af80d98f1e0364326867b0e1e0ce20afc74106a24dc49b783950716088c0cf8961250a19743c7815f087a136a111c2f50f1e08e4198419fa6de0e2c1ca8331033e4dbc1c5839512c21d048f9834b0f1e0364326867b047608660cc80228427013c1418be48327465c0c987b0841f019c9a485768417036402c42078a5a14ac83a42058b3e0a5497084c483c7259455a417f88fe0424274817e8223167402c40f981f214e40888f408393008c33b8226835b10fc2418022835300148e5934d094a31a20cac675140206520afc499204d045621d8022821312040d6802281cb089c01140db882e008e01180a319b103560548ea28147073402c404b87c62fd2011c0590396008c025820480472b040af80d5009634a4011805908064044072806701460f6c25c8bed01b620ac43d91af14262ca41b983ff097e013a072c02318820b940258d2902be481c65b83710046306456083b1080e21ec06dc0d520222fb440f81e31412013c4608d1e81ab016406a81a9196e012c6948023016e039406d804b20a6208c40580a91a520b9499c87dd1a3103960848059022a03946964115a0a6208c40580a9004604240e48c45179a04520e4c04b1a52008c02c840307f212fc02784b918822fb41b982ac83530ec41ec804b1a520dc405182e5080e21ec40f814da0a602da051c0231881012e02580ad1582008c02c815f0cba32dc20184b9188202dc829881f10f6038c64192850145012e056805902be008c0258c40822b4ce468d40db8fba310a011c05903962b040a68d2b00b2057c1fe84bf1906057c06d86cb1a52008c08a83dd06e6284c0d48878829b053426c811500460b9c05388ff01ae345a0a6c115004605340568ac11c0620740d4c829203e345a0a6c05902be0ca469540db82be0ff402c811507ba008c1d7814d016e34ac3db80da829b05342cb80b6829b045401180b701561a640a68d1682bf0424696411580b20714594402383ca2ca40848d2d17da016420185c907fa22448da87c90d721c946958d170fba035c80f85c31a5220bc9b8865d0e721fdc0338cb7193e1e3405b8b930046013a084c11508061eec084411583520ebc02c840302be2fb48088114835301640e481a903ca02b456080590b420f7c8088bed22de2ca405385c51a2e407c06b882b08d6207c26c81911412055c0908a8d1a3d07960e28058839304540d4c7d71a51060e3c585f90f1d057e69487d719b104560e281151651055e2b58d1c824b285c2974115816e02b4942804f075a0f7406dcac117ea345a06ac1cb1581028e0e281cb00962b0c560865d196e02dc68b83e117ea2ca2025c04b0cba32dc2e48ac10b3e4c3426c81c501aa013c0518d171a562fb4594879501b5028e68b82e5053a34ac50f81c9165223fc90285c3014620ac208881f25962e4c08a81ef024a293c68f40d585ca0db40f2887b103e38cc68f815f0aee0b940ab8b2880972b0494283290096197465b81c501aa060c6078afb0972012c61580e302ae21ec033881f027638cc61e40d5853a4a14025804f19b212e432e8cb706da079443d881f1c6621e441483e1038a012c0f1820702ae03540d48066840f2c949378aec835306a448841838d9613aa06dd2051062036c0c184490742273c65b42059a521f7469541f3809e07cc6c186f51acd078e0c083ad014e078a0fec52d20d5) (q (ReplayFast.packedGroup 6 0x4aa078c00f00b2072c0f280f1121e3e6404a890101ea02f200bc267005e0b7c131825305a60ff40398267005e0b7c131825305a60ff43b2801701f20afc07988450d6a24143d2840502c503ce133829d1a2a3c92017c0590396028c1338263001e0b7c017807304a60ff47778fd50e7500be051800f00b207940178901006900be007802f0cd24782017c0a304c6016409586b4802f0b7c03d80f300b2028c00781cb04c6099c0178825021211f400b821f085219e409380f5a0221ad2017c2df00f603e40518267053a03d40808fe9136609cc7e7802f02ea3f02078c0590146003c07882df04c6099c0da80fb170e2ef43ee8bbb024e1ad207dc2530ab21aac40a40f183ca016405181cb00690306274803480a31a5406a4035970e02dc5c08a8715d22e941ec8760803314b47e7400f806a006416f800f01e60144784810880a30b7c00c80350146098c00780c104ce094c16a839507160ff4091829101f606b402880f10d5603fa07dc0a304ce098c12982df003200d400780f301820b541c58291052e048c0f2867f260203ec46e8097208103ee051826705be098c1298019006a003c06082d5072a0e2c148867f01e201642cf81c3233503c6324934d0ade4be2060c1090ed621ba007c0a304ce098c01a801903ca0b7c00780f101820b44091865905660b22060c2df04c6099c12991691fa9003e12992c100e24ebc148808d0716003c4cd4035818200d2078c25305ae0b545ae894680bb08a40e78fb2806b079402c80a30396006402e803501e2099c131805905be19fc956876b024e21bc12482231ec23d743de8bbe81e30acc02e80f123b23e64131826704a62ea416f824301f608a4286850b1e6a3da40a3935322b903ee7ac80fb1f6503c61248f2b044e3cba060c1e500b2028c00c805d006a0b7c452916904c6099c27582530b3e3f541ca838b07360ff409185db02f60a4414b86ab0d46129c15b92c10b0a0cd416b86df0e323c4c143878e80bb017416f826309d612c414a405d85be32f43248b27102a099a01ac05d0032030401a80a300b23abc19786570c3e05e40338243035500d601a84ea81830924078403580ba01642ce801901460b7c131826704a60b4c808838b07fa0a440a180c10069050e051857b00b2167400c84eb098e098c35586b481e3038407882ae81c3088c78e404b970a2a045738b8916f22e0c1df804a80bb0164051826304ce01741e88bd10ffa01ca02ec0a304c6006402c81e505be13ac7cc9169006a050c02e82951f161c5a02ec26304ce1aa435a812703921b249b2403584c6099c12982df0b9e4cc435486a30ae613ec01a86b507fa1b2450c91ec803301640e581e500ba00644874073970e2efc3eb8bba803301740f28f9900ba079402c82ad2492006407482cd0146072c9308073058e12dc16786c90d8e172416882df072612a4129859f02524ab416c858502be07e41e4828b01c205f428a873283f30e4c14981f90e950b66051815500ce04545d242cf8d6a0f448fd42cd8146079402c81cb058e12dc02e926124920064074825305be269c2f283fd23f61ad2163c05d00b2028c0e592610b3e40442ef85c90d690ab602084f680bb016405181cb03ca0ab40208801011a005c16382b300b901be67680d716410176164806f046e3f3c111852d2006019c02e813c8593090c11b9006858f0104046807105be12cc13382b304a60b5c7ea83fd1e260b0e111824320090ab615682bf83ca0aca15ccceb01ae2c7a159cba501ae2ba2156c24900b2028c0e582df04c6099c11b8f2d055a0abe1118f2a855b094c2598051002e0e2c9d842a7a69a2d142b3823e82ef02640bb421b84363d9a14dc6e50eb10a164b18d0484cf25a45c342638b162e1a0c8c2231ec105de254848c82bb0a1402c41139e8a08a487d4093846e09247a2403390360592016c033005a3cf2019c191006611dc84e863f0226057482a90970f0a05944559227012505760c8803308ee044c03482b280674ccc019415180d60992049c11302ee000c0c8826304ca1334265806b1fae428484582cf238d01762e382fc807314340b84033822606440198f8d00720174153889480bb044c0bb8003032205441319055099a4bd47eb4039832205dc84c847b0006191c32590a5211601c411a832f092e05ec0bc829b07ea0d5c8108fd701264eb428684cd00ba353a019d0990322044c01c8177000612540ae850d00650576133815c854b056c133d18b04cd05de0c8847908ea427484c909702724084152819108f2427484b878508ea426431f8139204205dc82a816500d20aba153d1c102c90a96296817720a906460c8823727c90646121909d044642642ea813d0b4a08dc00184a5107e142473681910226083a0c8c5c718d1044e29682a481ef03f407b9065032100ce0bd9020805b092484b803321460a9c08990550a5a017c3be8165116a22cc40188d300fe0afc01682b91f1900ce0199099054e044c82a8059055a01ec2848e6d0c621b740bf851908e6193c3c390970c3a1c7c0e2800313660ca41e6908b226e232c07b8fd6854f044c82a852d0066426402f82a708e60aca089c0332132017c03d82c308e60164089817f204200bc03f836911a60afc84b4113858600cc84c847300b213a484e90a30c2223b43bc88d122824704015802f005a) (ReplayFast.packedGroup 6 0x3ba079c0c90a7503be27580f301fd032e05180590b8e048c2ef40c98cfe000c34040b180b205ac2e3913301624fac0b5817d25260394064822d0a7503262e386250a7614dc3a7861d0ad6064a058d3eb02d609e429d91db0e9e032405886e9045a064a058c0c902d6171c29b857b0a761d5c3a791db039a072c13c93eb019607c4808919703260e341c5863106c24644400925d157a02c2065c16b0b8e09e427585de819305ac8ed93eb0d6e05ac29d874f0202095c2e385df27d613ac06481f1233103260e6875501fd02c626d80f080af01e433f800307fa1a0402b87c4813b3504001824081231f440eb4079902e000c33f406fa38a2fc40538ac680c718540f440578c9a210433b404da3863a2a015c64d0cfe19ec78988e90495000e31481f90056000c31386230c4a19cc338860d00b2431c0268233046a01bc0a3825b107223643d3811304d2360c34d8c090eee1a143b580f90c16050a026c6230c4a19c4863804d03f200ac31186250c52000c31385ef039a015c048823d00f220d4369806310823a8407482a31a29024601581f90c4e19cc1334057a1ae438c86d805721cd01e603c9109224a43ec8938269080a0c5c1094079807e222c3c4931d220209a4897406f8006058c0a3931d221208a47a64063853a3452015c6270c461894339867109de00ac111806e805719cc27786230c4a431c01586270ce208d411190d521be018c870406f849209ba031c783216d015e3d386f6805719c4339802b09de188c31290c7009b073407f402b8ce613bc125820300ae188c31284eb0b3e123c31486270ce217bc306809d019200ac031804d041e3b5400a8841053a09441278d670a4205d414086c30412210c453806d04923d2a036c03f0849018e01585ed0ce219cc064809d09de092c31286270bde17c419e875f009b01343ba8f5304524442026c4ef0c8a015c275859f009a05dc6b380630c123fe42858ffe80c71e7c0c4888f23e212aa026c95b1acd00ae2f682030ce219cc064827d013a13bc02b86230c4a431c03684eb03f218a4313802b066e35948da87c910820ba49ed8063024217b42f8875f02ea080c03c81d70a023b7405080b10099018e12482231ebd01363c182490216202440f804d0f4e06aa026cc0d027e2b82015c6230ce613bc275859f0ce21894313862900da431c3cf8203039a027406485ed04fa015c08f82e907fa04a49b282bb009a481c107833d053a07e40e280ad18ba1fc401585210e2e04840ba80a105020824423886b04a20de41248187020d00ae27790c707aa13ac2cf820f067a17bc2f8850300de018c1048843109200ac0bb858503e6088c772402ba392018c10181d3098e4c242c183a906b201e4014802b012203bc0e080cb02963dfc98e8f868123472407080910fd603d40a581c1849e2d0a07acf3b03d63cda037c06f098e160c1d483590a5a03d2037c177049236542c2404d8bda17c43af8645038a02b41ea858903ae0c241d4804d04923652026c04d009e0dbc1b6806e809b2c5c06b804d154e2f646398cab0306332208fc79f0b3e17bc2f685f105e6210412a801d002a46d43af819d0c8a02b40bb80b911aa1dea064c09d0ce601b427586270ce217bc30380c9023e3a84336411f8c4e19c430382030c460ff413082d3073a096404080ad010e05ec0bc80bd00523b7408f40c984463fba04ec67309de080c02b862309d6167c314862703da46d442082c5059608fc98c81c5013901b6101867309de03240e686730c46189431482df047e189c338806d038221f4139884080db13bc275859f00da079404e41c185be21f416b8284813b492404e84c68193080c33984ef0ce203240e082730a0e071c142427385be188c33882610182465406e41c184060a8413981c1019219cc16f84ef0c461894863827f10820984060919518121f745f2427f8542032416f82030c52188c16b8bc918de415c3ee8c328383032431482df047e19cc27786230c4a19c4173828705ae03048bc861307fa09fc1698ddb04b2013c12f91951a0e33ac37780d711fa2c7c0e08de684e719cc101862909de189c31186250c1a09cc14382e705be0a0a143c25f0cda071c26d4283819203048ca8ceb01ae071458f427f84be0b7c06e8c6d01824652139c2a104e6088c89442738446443485a8d15062e231a137d0c71ebe3d6c3d387751b05099e11182491ead096e12d912484c303041d1425b84523d92125c01d025221020e4c1c91ad107e602c86230c4a19cc33881f9039a008c10d421f820e2ad210dcd590fba33aa0fcc059218e008c6ad41c99ace1f7467a41c38d4a10b414187130e5218da0dac1dd19d5051e0a38f670452449a0d6c2491eb906ae1118f5a82c7000c770803f1ead051e0a382391ebd051e12d821a82873d4411c911882670ec41d78a908247481c09180590b4203fa091c74902d62382080c56b02d60af207dc6dd049503d67e682291e4503ce0f890c681e3090c13740c187161b5a039c26102c222ec46840359e22035200bc52b01e5003e07880590396079400780c1002d00be8b18750802f003c00b8089010601cc02c81cb03ca0b7c1318267005e094c16b93b104fe194c1c583fd23660a4c8bc81ff02661b0401a40f38a5a3f4a039c0f300b2099c094807281e70164133812904c6003c35a878f0cd2)))) (q (q (ReplayFast.packedGroup 6 0x13dc9a6914f066e090c7f5909321d20c54287827e8017405481a8069056a090a000c03d02f2006c00381d709fe15fc2be853b04b604f402c804702f6149c04d807101da06dc1ae808d00520cf49f58259011e468c19b800b0f0a18fc0b288ab244e09940008069006620448318611007100ce809805b2039002e293800b209e40a43be83171941002e005905d218201a4087877d0065002e18a800b210a1df42878c98801701a408781d10076002a01ec179000e00f4017800702f2006c12d813d016203b412190d8805f05e4003825b027a011c0bd8045009a090c9a6914f208a42ac017911e809b05e401e8006808b192c03581790036001c02c80a30a4e011423a852f04ca02ec44a88992382212c0b2877d0f0a149423a825b027a42144a580910166098c17b9070808b001c0bc801b04b604f4023817b03ca149c058824309ee4d348a78337008a406c82e929d210901161a2815315ca2df406b8fc2807b11d40ab40398a1e1de40268170805f0cdc0b740238b86008a013c097009d009605e80c301320902003c01b02f205ec0518527004e020c044802f00720094022803d0a1a05c445688a704d6188430685e11156489c71580d104ca001c03488ef20ba0c2c0ff404583ae15ac293804520361e0c03481651156489c13286390c86192c826903524ee1d4481e920727d603d413140458a4e1e140b288b311a638a2012c039004e00bc0bc817b0a4e009482490190f0601a415840258072009c017801b02f2149c012907f0f06043c0348033067a0d1407690dc804b00e401385270f0a059445688ab2392489c90d8089010605e40eb857f0a76006c05185270c7e0994032806b00d241a482c8fcd0ea20d741128357043a011401288db27d607c40974039804e00bc23d818902f20164297808f003605ec05681e500f6149c01c877f02ca027445593eb244e03b406380d120ee18fc0348264818f40c432081508073442c82290790a1a00f401c810f00d222b445a87f3114e179c135409d96a602dc6ac8105151100be0bc802703ae15ac0e08479030d009e0bc853b0036009c0174085848608dc1119122805f05e40bd8085016214ec00d8527005e1d14757822304864374885815320fd00be0bc80b10a76006c0f280a3018e003401791690139031e04684f700e20276161822304864374885907f068a2fa43c180d71991006e0bc817b0146149c0438081011609bc04e82770052023c00d80f3018e1dfc3c182232215006e29387650036031e04282230486442c83f810f00d2054c86e8231258203c4138840503a20c5401d87eb10d20dea042c2230486412200dc7650a7609e42478527047a08ec11a8787066e006c0428223204a412c80c9033062e103a042c2232085006e00d826d0a1e05b445688a72392031c04290a68037088c00d906d20b24204202831718f1006e0a990e10036423a0a2cbe5014e2ad204ec081010e022c1398277005209bc25981c103b606a441f84a509b2051c058817902f602b40f280a300f6096c09e88df229e17b43c887b1083602743608205088a03a204ec791066e051416f84db013a09d47b681ea828b0514682821f009e32bc41d8cf4828b05141ee804f180a09a2143c1c1030d09fe5a180d7191d09de0bc805884df09cc04584ea831b051c0c6916c8177070413780b7014602ec67580bb04fe028c34a80ad156a035606a889b114220a44138276844f02dc26e8cea817709fc05d80ad044e02dc08383dd07622fd46ac87dd1ab509fe140827f03ca028c34a80ad050e2c8c53e8b31167e00d482942878176079405181cd0507051458f4281838209ba13fc1e50146070410987bb019902ee0f280a30382084c06c80cd04fe03640e08213014602b405d8ae31a1a0f741d88d5f17ea09bc6a540bb84fe070410980a31a0e0704109827f0502061c0a383eb076202ec05b428184fe070410980ad15b909fe05180ad04fe0a043e98ab507d607041df818719d6051c5fa80b6850309fc06c81c1015a061c0a3828107660f7405b8adf17ea3572140c0a301b2342213fc0d90382084c0f280a3019909f60518d0684f313e4125427382f2055a137c147030d09a66ac8d4d159a20ec66340f98c4a23a43c5405981f20162048c09100b100ae015805884c3466402c425ba3b6016212bc28900b1075e0eb805884974cc402c417f82fe0162102c20500b109069938058847f147c02c423386920162116c59100b106f60de8058844f0aa402c413b82760162109c7ef00b1049e0938058825704ac02c412982520162107c89100b1007600e805884131be402c42038ffa01620fcc60300b107ce986805883e3431c02c41ed97f201620f5d36500b107a624d805883a7197402c41cf8c3e01620e6c32900b1072e8958058838f4b8402c41c58f9601620e0c5c700b106ae2e480588317172c02c418989d201620c3c5df00b105de2ee805882d7176c02c41638b4601620a5c5a100b1051e2cf80588287073c1138f4282470ff403c411f8656016207ac0590b8e03d407f4113821603fa066c0cd163d039623f80e4800719fc001867682170ff4199407f906e01fa080d0c51ba1008e01188b681f314040eb40f587a2482c8cb892f0dba2532077c2e518dd032e0c6818b005102c606584ef0196073405893eb02d6481c155853b0eae) (q (ReplayFast.packedGroup 6 0x1fdc42c81ab0dce019c07f809d0d7e4abc2e083550e4e02dc8088c06806f06ac0568adf006e06ac68440378166027c0c581c1035600b437385b1045e06bc41588f7103e03a4033857320a60ec405b825518e2361c3ca859b11ea4b2c050812101ee0c2c14f8bbf1356335c09a803703b103de6c3804f07922efc21a81ef0456066c85782988167027c0c581ab005a1b9c2d8822f035e20ac40f80b32022053204fc18b015a06ac01686e70b6208bc0d7882910f220ac40f86d101d20bcc26d8ff501e201d44a08f2702d6414c0998ff1016e101c11c80fd01ee1e0c6388143028223d404f8097135500b60d5802d02a235720a9c08b0aea15a40c4842b14ae216a0a8c0ad035600b46848adf07ba0ec480f8bf5105602dc40f81510272302c0538a09004605046b54151835602b456f82532022361c96588f5014205444798bbe82a306ac0e080ad15be34241d880671356050408a40b3815a06ac55d8cef0ad2404421b80b319c505060c4874c805b07040568067005a02745668ceb0fa6356c04b804f139a331c0a08e33067e35341a380b6828300b404e81c100ce33ac3e98d5b012e013c4e68cc707d6062c2b4881d105239c40d282b2815f19a4057409d83562afa016c0ad035615a404e802d01fe050480884370d2a02dc06a8adb0fae2ad20a0c02d01ae0fac755882b103e054405685b104c6050400380b7238a11aa0a0c18902a62e1a016c0d707d63aac415881f105e054441488791016050413182f7038215d40528e7b016e062412b802d038206ac0b28b87014a055c5094165812e1ad20abc0a5015a013c18a813f150d050606b83eb1d5620ac40f882f0fee05440e080ad00ce062c2d885690282025c80885111afa10dc350804f016e19a464f833f015e1ef44a78ab482a3070408a806680d70bdc131806301e24ab4035409d8382019c08a83eb01ae3aac415881f105e1fdc4188903029e1ef40b581ab0116054407f81531a0a055c3c180ad0316027488e8f551f32001c07e90110685055e0e080ad156a05ac35c81511a0a022c0c581ab0ad21d740fa891515421d6414d867d17ca17fc55e87b110fa28240ba86b11f3249840f48cf482a71f5c0a14151811619d42404143815a06ac07f8adb0762414c05b90110285053e0b581c1015a019c0d585b1022a327c3df87250e4e02dc8c280ff15b6341480883b102871d346038a091acd01c6390850300e100ae015814183561ad2015c02b0f8a1ad2029c3b100a500560d580148273302c1738d08825f35743eb8cea820f041c55b412385e603c208fc79d0bfa204c0f88117894a048a084c10902ee03940e7811f0bfa13fc3c7811703e218c40c941178f1e039408481cf0bfa045c086816b0352028c07f81ed0252067426d82f300d5048e90e86310b0a144c443410d848609246da41058486028c03382230a5a41fc0bc80e4820313f4125407f96a62c7c3eb8b5680c70bdc131820680bf06241404053877e341a01dc0a3057100ce23e8032806303c432d806b02120624072803100a6192401d92a70f2100ee078865b01ca042401881c70c922304051814e806300b4080825f0c2a03c432d806b0062017c03188c300763ccc0bf8f491e81017e31f91c9119e1dfc74540318062017c03f88c2820302b401680f10cb601ac08481890186043478d877f037103c6091808b03ca03c409284d90146047403d81790202052c0888147029e197c0ef410189b202b45748a87030e06ac00382b3020a2efc8088101014e2d92078c12f023a03c2097c11d024a136423d4125814605e4000806703fa05e40bd811d024a028c00080670ea604bc09c813d8a5a41c2092c123014611d40bc800112ee019a091c11d0146000403382430a5a05e4838411d8146048c07dc0fb02f605e43a982070c9e03243c3811d005a0cdc0fe8315009d03ee23c80fb02f225da07dc17908ee03ec23c808b0a4e05ec103813d0cde188c76a81f5044206ac0038971031a049209ec12f12ee081c32786790eca001c286848f028e072c119857509822844016803b054904be296906c8247000403340fb814605ec000806702f21d4a076c1f104c203ea06fc0ed0282070406f410f84f62ad2082c0a30d6902f605180bd1ab503d60518b8681e70324001801c81db070413c842f01bf002c79f40d1831211d449340c785ca31c205ec7d319d5026e0a5809b232d02ee295852d1f1102ce34a80d4813b1da43c19000810708dc041409b871607b2003c0070123137405b400789b2001c0518227029607940e680ad016e2ce45668d5d20a620744148dd10cda0a1c033886d198e06940484007816e028c26e82271ab6001c663809b03a6075204dc4dd0133086c6ad4007815a13745669053103a20a46ad87dd000e079459c886d0fa615dc06c8d5c812302dc26e8ba4811f1cc4684408d8e1208fa022c2f309b60112044c52301bd020e1118fb080e31e742c240038c9a000a035c24904863d1a034c217003901963ce85130f61016e11181ac80af015c07f4059803a04a41ba404d8296465a023c4db05e603c2022c14321fa08a47a3403d8a5614b48414039a3d6118c0844033846e099a017c0a300cd006e0d581270245002e0e0893d0a660632003c0b709ba3562000c03d005e001c0bc801b04b604f4023817b03ca149c000800b009a) (ReplayFast.packedGroup 6 0x4c29380bd2022028c010806b01d636e40be808711be041400f823d00e203ea010c0130a4e404405280ad03ca03ac0a380bd0192052400f80710042093c568402189b2029c0108d4d01a62d0a010c24f0025007e00980a3049e33d2009c05f0146019c06c8013012e06f4056801f19ea0794000802102fa05240278d09156a2c7c1b5832c804302b402f8075002636e40518067037a025c3ce814b0091007e056801300ea404402f80a300ce06f404b809f01c60b9c00f804f152238cc40e8829203e079401040e3815a027c02f8075017a004c80880a300ce06f404b80d903ca02c401b404982ea075c2bd813b03ce0124046869f10ea14ea01bc72d009e04243cb803714f2038c249403782262d0c5798037162d044e80f80231056029c40f8e3317fd042656f8c0b16ae029c01140e3a03e4524071409f802601d4808805f017a028c03381bd012e03640278acd1aba35345fd8797006e02c46634075821202b403a809f00be004c0a084eb0146019c0de809701b2013c5668d5d1a9a2fec3cb8037174a050c6634109813e01d4056813300be004c0a084eb09b2028c03381bd012e036402781e5016e03dc1ef810905ce00845fa8a9082131e5c8e28919168629e4579803715d2050c58b40f795be04e45ab80d70d99027e02f8013012e028c02780b719d6027c5f2809d0d2a02b455a83b70069027e02f80a300ce004c04f80c7815a2ad204fc097009e02dc05580a3037a33d406c8d0919d6065c40e882903f6079458f407580be028c0338013028213ac04e86a11afa027c4a886828027017c051806701b202b408781e5019a000408480bd0162031c6758d071a1200ec08c882b103e23d496580a1028a04840be86b501ee03a43688c3300ea004c79840f792ae0ba402784d31c66037c0ac40c780be028c03380d903ba017c0518067021202f405880d9029a051c06484d90002079406680ad021e407c06b882b1052207c43c80f70fa6031c0898c0905ce029c473411381b2028c35a81470192044c8b0804e818f017c051806701b202b40878001021202f4058814d03ca033480f80f70fa60f740a380c909b2031c6378c050027004c957411381b2028c05e80b1029a02b408786b5028e038c71982df018e35a449c821509f225e43518137151e055207bc82910f220ac47b881f0146014c06c8d8711ea166c9658e030142048460580f702fa0c2c07189ab05be134c06f4109816e017c051806701b2079406680ad021e014c01383dd17ea077202fc0a302a6017c056810680bf054c2bb805f02ae042202fc05f02130794141405f80be360c6828d5901fe481c66993b7105620a440f8879000223d49658e03014204846038bbb02120b7c1428cd10225042607f80f3240e334c0718ca112ae07bc0be824524aa04220a9c0a300ce07946ac8d0516a60f740ab901100be03746038023014e054a0abcd051ab2407c415881f016e414c0a9c0ad15b50546054932920a5053e124819081c30924070414d99aa1f4c66b40c7818e1f4c07741438cea35ba01ac0350d8901c617380a4805b00b4038411f805a047a02bc02d00ad0506016821280f300b403c413f805a08b209dc02d11a902d601680b4826f00b44a44135805a215a092c02d0c79048e0168512823700b408d411d805a46d208bc02d0b090326016818681670f741d68bf51749009e05b859901522c7c675803b016634241f58bf5123a009c02940b381b2074c0338caf1a6e0454417820b0e6902be0958d7d013a1a840574093805a194c003814b09b60bcc9738061024a07c49c7913b01c9000e02c80e50192000c7e5805480cb00b40a38199039a024c25884a500c9024e0a3809302760162049c0b301ca006c02a4059805a041402c8079253e07cc07c81270fd2136c078405987fa136c091400d822e0164006812900ab136c1798218801b00b43cf81470c4e2d1467f801b110e003426d82f300aa4ad40494117819223a432792ad03a6049c26d82f3054e0862086c02d028e04143c8810d022d03f62fa806881eb1e1c06440eb805a051c5e8831d0e1236e410983910d3e1e4425393770c9e057a05ec02d046500ae956802a810b11ec042406d8c4201b2059c1110385027e0a58b50813b052c21b408d828e131a03ec14b034901460458194806f0f640d1402d8146062c0d5802d00fe00b40e080ad00ce062c0d580cd012e2d5c58f8a79009e1e5c1ef8181076200dc05b901115e6008405380511046207c3fc885110f6284c0718ae9061a2c5c1c48347049a2d0c582821102a6093a028c18b005a06ac0668037016e40445798097009e02b453c85731c6604fc5a18121011900de0c5802d03562d5c3cb80cd012e013c0e080ad14f22c7c59c80670b6202a4829803710462d0c44f8051063900de0c084f301d6065a016c09d0382019c0d5802d0dce062c3368e711056207c03e80ad02d6027c4a09053016e02cc07a8675022a314401b82e5047a047201bc037005a314405e82e520220bcc04940f5835600b409b40b3805a05ac0c5866d01d206ac09b91350591027e0e08067035600b4373818b0cda39c44188903006e14ac3c9409d8382019c0d5802d0dce062c3368e711062240c41787f71056207c01b8ceb00ea053c07a407d806e00b404e807d18d902760e0818b006e00b43368dd1105e))) (q (ReplayFast.packedGroup 6 0x1940fc4017800a001c0008017025e003c3bf809b00ca3c84076805c802f001c00280f3025d00560098011031e005400b84c3004a01040194017818601bc04140158192051c0888038802700440028013019213ac258800f0d4a04bc00380f30006042c0234013828e052c3594011814633ac05183dd07620044829881f10f600143c1812f001e101c10782e507fa3142008c0b72022028c007c099000f1d94002c0a3015a001400380ff020e003c0f28283002202dc009890917ea1ae400a8168802702b40028007020e0ec41df8d0a8023003c00980bd0229003e0028d58800f00140f2800716a5003603281f90005001e0028d59001a001c808809d0d2a003a003c0d70022001406e80130b7e02b40038acb1a0a0f742354011800a03740068d05180e0f7405380bd0045003e06a80b6801b02b456d800583ca003400280ad0146009c55a400d802e00346ae8017001e079459c400f802e004400c8097009e001400780c909d6004c4e680af198d00660088097009e006400b8005000e004c293807117f602ac0f28b3911ce0c3c3368cc7015a2b34829881d016620a403e4019800a02da00bc005016e02b40088097009e0eb4002800f019213ac00680070026079400b8019015e027434a803509262b7c4e68a788033028c29380f7238a01c40528797123229e42b18b42802f07940088097009e0eb40068005000e028c0098527063a220c34a80f7238a01c401a891914f10046002800d014602dc0da8011015a043c829881d1052407c00b40118146003400880ad021d004600280b7014600340da80a904fa23d440e88291a1207ec00b400f8296003405181110376001405b80070b0e058c087801309e606d42dd801101b6105400786750d69004624380a903021ebc0fb87970f2a2284686882720a5003e0bb8084801b0034105801103d61b1c50080ad001e028c006801103d60b0442d82f7024e00141a780b703ca0b7c10581d3000e1e4431880e500f6012c0a88a86801f003c00881eb0d8e0144006400f8022049c006820b03a6028c00787910c6203c40724011801a082c3c8800d0416074c05180130022003c17a8019006204f200cc0a300220bd40e9800f001a082c01891c703ca06fc7f940118dd6003410581d30f76001405180110032461492a801b241a022c42d82470262078416f8505041a056c146804f115e13c4482816080370044006918524aa082c3cf800500c21a3c0458175238e079409880e50cda1414091815b1b2a38847048dfb116a200c2644019801a1e7c0098527029606643848707023615ec00c868f042e461200cc14b003a1cfc09a4011801a082c0e980a30026149c00c814b012e066438487070dfa006c00e81c500d21cfc026819f0d4200b417980110402371200dc0190332003410580050146004c293878f0e7e04ac049401983ca0034045801b001a082c07480a30cda0064123824505e607bc41e801f027d0066006820b03a6001400380131902006200dc00d0416074c00280070026007490680e90cda006c6c680198032007e06880e48037003404580a3241a19b407486eb001a082c0e987bb048e091416f82f303c207bc146804f09e201cc9208ffc801b0014275813f0072004c019800d000e093c0f28179011203a400c4005800a02f40098115049e353200bc1e5019900360e980130a4e049c09481eb01f21e440628104800b001405e80a3007a004a002c00501f2079400680a3002e19b409380cd01ae077200bc0bd001a004c00b86b9004202f400280f903ca004c29380a3003603f407482f300e2007a00bc005017a03e400b878b0c9e19ec39281e5001a004c29380a30052074c00d828d00562ce4628878d030a013c4f680a48057045400940298026008608a81dc803f03c41248f26802f0014056800d017a028c37f80f50042005c015814f0cd6102c244801f011a03843448959003a016c08787bd014e302a00fc017017a004c0a3800501ea003407c801f0042028c015866b0816122401b817d0e22079401492f503a604a4336804f00760a341b6803d822a33aa01dc2af04523fe201bc51502ea045c01e8229132100a6051800d03ca0334056810f000a008405e8017005619ac205801301ea053c37f87110dd603e4080817d02924bd401485f501721b04368807702ce0ba40608469043210c41eb81e11c4a013c029808f1056101418f814c8053051c97a8149014600340f280cd015a028406484d90026149c05e80551af605cc47c82df01a606d200bc021000a02f407a8711028e07940568505001a004c293848f014605ec0bc80430202224c147803d00da188401f888d0fea488c12f805900c6043c0408087047a029c01480f101760254202803b002d00860068005017a03e400f80f50e22051c06480a3094a23c40928399114a07b435a823d002602f41248990803f028c3cf812d0cd61ad2002c00d0026149c05e81470192028c3c881050f1e1c343888519085e007c086817d0f3e001407382450d69007e0a380c9017a004c293810511e212c42528791001a05e400f812504864cf200fc0a30722032c040806b0ade36f2006c0a3015a07940759011012e1e740a380130a4e02f406480a5004201ac00f817b021a003433583c5071a0e440d0811f01c201540a280a7157a01c401b8acc803f) (q (ReplayFast.packedGroup 4 0xbc009800b04b500760028017002200341ee83b117ea02dc05e8019202200743eb8c0a803b001c008800d002e0f741d88bf5016e404405e8019028e032480f882b103e028c079801500ca000c5ff80011c6600260228009009d00661ee8011001a029c1738022802f006405180bd0022003405b80d5002e1a5435c801d17ea0eac0268052803b0f5c1f5811d1a11006600280a30032006e128802e8033001c0d9801909d6006c67a84f901be075a00dc005000e003400c84eb002202c465793b71056207c06b81a7107628240278be5170e458407486172022015a00cc00502ba097467a40178022003406b85c31212327c1be88a910663aaa00ac00720220062007c00700f212c4007800700f20412008c0a3018e00143c1800d07ba407c3eb882910f2284c00b8493015a005456f80110411005e002878307ba003480f882910f2284c41788590fae035c056801515be2a440089011013a080c04880b70d421a9c0f18a9d06fe02d40d8851b005d003600680ad15990056003821e8027001c0e4401187a60f44548400d8146003405e8ceb000a1e0c00883dd17f602dc1738ba2801b004400a84eb001a12cc002800709d6051c09780f30006003e00080e4801b00540098011001a029c5fd400d800a001c2758147002e04bc006800e8033) (ReplayFast.packedGroup 3 0xf2800b01462c7c0058001015a29e2000c00500160034001800107622ce405b9053006a208c34a880b013a098404d81f1009a2bcc02781c512da060c3298b05017e2d0a001c0a3001d00060008189002500060058007000a028c0a3800d0022033c079901100ca00545798b430006060c0008008801b001c051800c8027028c005800702820a0a008c0050022057400d4011800a002c0f2825d1685003e003800b0505003603f800b800e0014008800d002e0f741d88bf5016e051c80f882910f220ac40f80a3017a03240d98019003a1e0c07f87dd080e302416f80ef02060ff48b08129001e013c54781151c66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39604 : (runProg 6 (evenMask 217) (s39604,get4 s39604 0) p39604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s39604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R Z7126 u92 92),(R u1 Z3 1)⟩,⟨Z934,Z4526,Z934,Z934⟩,⟨Z1604,(R (R Z5495 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2516 113),Z6108,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3618,Z7359,(R u76 Z175 76)⟩,⟨Z1132,(R Z5077 u20 20),Z1132,Z1132⟩,⟨(R (R Z1869 u99 99) u108 108),Z5606,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2680 u120 120),Z6404,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u8 Z372 8),Z3884,Z7664,(R u8 Z372 8)⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5744,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,Z6664,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4302 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3070 64),Z6920,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z7203,(R u65 Z29 65)⟩,⟨Z983,(R (R Z4574 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1735 u33 33),Z5527,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),Z6146,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3679,Z7508,Z247⟩,⟨Z1154,Z5122,Z1154,Z1154⟩,⟨Z1948,(R (R Z5647 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2769,(R Z6450 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z459,Z4156,(R Z7725 u92 92),Z459⟩,⟨Z1330,Z5265,Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5771,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,Z6725,Z2997,Z2997⟩⟩,⟨⟨Z714,Z4350,Z714,Z714⟩,⟨(R u93 Z1495 93),(R Z5389 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5974,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6974,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7235,(R u65 Z62 65)⟩,⟨(R Z1037 u92 92),Z4652,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u35 (R Z1786 u33 33) 35),(R (R Z5547 u56 56) u120 120),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u49 Z2579 49),Z6194,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3741,Z7554,(R Z296 u72 72)⟩,⟨Z1181,(R (R Z5153 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1972,(R (R Z5676 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2809 u56 56),(R Z6494 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z500 76),Z4214,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1365,Z5292,Z1365,Z1365⟩,⟨(R u44 Z2243 44),Z5808,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3031,(R Z6818 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4408 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),(R Z5415 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),Z6018,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3254,Z7045,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z7316,(R u1 Z99 1)⟩,⟨Z1096,Z4708,Z1096,Z1096⟩,⟨(R u44 Z1829 44),Z5574,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6272,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z343,Z3825,Z7594,Z343⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨(R u8 Z2039 8),(R (R Z5721 u56 56) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4262 u20 20),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1407 u92 92),(R Z5318 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3050,Z6846,Z3050,Z3050⟩⟩,⟨⟨Z883,Z4478,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5458,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z6060 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3283 64),Z7091,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,Z7147,(R u1 Z15 1)⟩,⟨(R Z957 u20 20),Z4544,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1640 80),(R (R Z5504 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2520 113),Z6118,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3637,Z7390,(R u76 Z182 76)⟩,⟨Z1137,(R Z5085 u20 20),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5620,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6412,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4122,(R Z7689 u92 92),(R (R u8 Z378 8) u16 16)⟩,⟨Z1304,Z5233,Z1304,Z1304⟩,⟨(R u44 Z2140 44),(R (R Z5749 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2984,Z6678,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5371 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5874,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6930,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7209,(R u65 Z34 65)⟩,⟨Z988,(R Z4592 u103 103),Z988,Z988⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6154,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3688,(R Z7514 u92 92),(R u8 Z262 8)⟩,⟨Z1161,Z5132,Z1161,Z1161⟩,⟨Z1954,Z5651,Z1954,Z1954⟩,⟨Z2779,Z6456,Z2779,Z2779⟩⟩,⟨⟨Z478,(R (R Z4174 u56 56) u120 120),Z7760,Z478⟩,⟨Z1343,(R (R Z5273 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u44 (R u35 Z2191 35) 44),(R (R Z5783 u56 56) u120 120),(R u44 (R u35 Z2191 35) 44),(R u44 (R u35 Z2191 35) 44)⟩,⟨Z3006,(R Z6737 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R Z745 u16 16),Z4362,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z5984,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z6984 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7251,(R u65 Z66 65)⟩,⟨(R Z1041 u92 92),(R (R Z4660 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R Z5555 u56 56) u120 120),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u49 Z2590 49),Z6214,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3767,Z7559,Z300⟩,⟨Z1187,(R (R Z5161 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1976,(R Z5684 u103 103),Z1976,Z1976⟩,⟨Z2831,(R Z6512 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z512,(R Z4222 u103 103),Z512,Z512⟩,⟨Z1370,(R (R Z5299 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2248 44),Z5814,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3035,Z6826,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4418,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6030,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),Z7056,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3582,Z7322,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1108,(R (R Z4716 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u44 Z1833 44),Z5579,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,Z6288,Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3847,Z7620,(R (R Z350 u72 72) u103 103)⟩,⟨Z1228,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1228,Z1228⟩,⟨Z2067,(R Z5727 u103 103),Z2067,Z2067⟩,⟨Z2942,Z6564,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),(R Z4278 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1411 u92 92),(R Z5329 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6871,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4494,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),(R Z5465 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6072,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7165,(R u65 Z21 65)⟩,⟨Z967,(R Z4558 u103 103),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6124,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7493,(R u1 Z195 1)⟩,⟨Z1142,(R (R Z5098 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1931,(R Z5627 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z4134,(R Z7694 u92 92),Z429⟩,⟨Z1315,Z5244,Z1315,Z1315⟩,⟨Z2156,Z5755,Z2156,Z2156⟩,⟨Z2988,Z6683,Z2988,Z2988⟩⟩,⟨⟨(R Z692 u16 16),Z4330,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5376 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5954,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6951,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7216 u92 92),(R u1 Z38 1)⟩,⟨Z1021,(R (R Z4606 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1759,Z5537,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6172,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3729,Z7523,Z282⟩,⟨Z1170,Z5142,Z1170,Z1170⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6472,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4190 u20 20),Z7810,(R u76 Z486 76)⟩,⟨(R Z1354 u92 92),Z5284,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u35 Z2209 35),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨Z750,Z4378,Z750,Z750⟩,⟨(R u29 Z1503 29),(R Z5405 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5992,Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z6993,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7285,(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R (R Z4678 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u35 Z1821 35),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2605 113),Z6228,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3797,Z7573,(R u8 Z306 8)⟩,⟨Z1194,(R (R Z5174 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u35 Z1994 35),Z5699,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6524 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4238 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1383,Z5306,Z1383,Z1383⟩,⟨(R u44 Z2256 44),(R Z5823 u103 103),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3042,(R Z6835 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4438 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6038,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3267 64),Z7062,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7337,(R u65 Z117 65)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨(R u44 Z1838 44),(R (R Z5583 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2669,(R Z6358 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z356 8),Z3861,(R Z7635 u92 92),(R u8 Z356 8)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5217,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5732,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2962,Z6612,Z2962,Z2962⟩⟩,⟨⟨Z557,(R Z4285 u20 20),Z557,Z557⟩,⟨Z1420,(R Z5342 u20 20),Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3062 44),(R Z6890 u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z921,Z4504,Z921,Z921⟩,⟨(R u93 Z1582 93),(R Z5473 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6084,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7110,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7178,(R u65 Z25 65)⟩,⟨Z971,Z4566,Z971,Z971⟩,⟨Z1729,Z5522,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6130,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7502,(R u65 Z227 65)⟩,⟨Z1146,Z5109,Z1146,Z1146⟩,⟨Z1943,Z5635,Z1943,Z1943⟩,⟨Z2754,Z6436,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R Z7708 u92 92),(R u65 Z446 65)⟩,⟨Z1323,Z5257,Z1323,Z1323⟩,⟨Z2182,(R Z5766 u103 103),Z2182,Z2182⟩,⟨Z2993,Z6713,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z708 80),(R Z4338 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1491 93),(R Z5383 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5962,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6959,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7228,(R u1 Z42 1)⟩,⟨Z1028,(R Z4626 u103 103),Z1028,Z1028⟩,⟨Z1763,Z5541,Z1763,Z1763⟩,⟨Z2575,Z6186,Z2575,Z2575⟩⟩,⟨⟨Z292,Z3735,Z7541,Z292⟩,⟨Z1175,Z5146,Z1175,Z1175⟩,⟨Z1967,Z5670,Z1967,Z1967⟩,⟨Z2787,Z6480,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z496 76),Z4198,Z7849,(R u76 Z496 76)⟩,⟨Z1358,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R (R Z5798 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3026,Z6766,Z3026,Z3026⟩⟩,⟨⟨Z767,(R Z4392 u103 103),Z767,Z767⟩,⟨(R u29 Z1507 29),(R Z5411 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z7029,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7310,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4700,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1825 35),Z5567,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2626 u99 99),Z6248,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u8 Z310 8),Z3813,(R Z7582 u92 92),(R u8 Z310 8)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z2030,(R (R Z5713 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z538,Z4250,Z538,Z538⟩,⟨Z1402,(R Z5313 u20 20),Z1402,Z1402⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3046,Z6842,Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5446 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6052,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3274 64),(R Z7084 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3614,(R Z7347 u92 92),(R Z139 u99 99)⟩,⟨Z1124,(R (R Z5069 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1863,Z5601,Z1863,Z1863⟩,⟨(R Z2676 u120 120),Z6378,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u8 Z363 8),Z3875,(R Z7641 u92 92),(R u8 Z363 8)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5738,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z6654,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4292 u20 20),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5352 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3066 44),(R Z6906 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z927,Z4514,Z927,Z927⟩,⟨(R u93 Z1592 93),Z5478,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z7118 u92 92),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7129,(R u1 Z4 1)⟩,⟨Z936,Z4530,Z936,Z936⟩,⟨Z1606,(R (R Z5499 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6113,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3620,Z7360,(R u76 Z176 76)⟩,⟨Z1133,(R Z5079 u20 20),Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R (R Z5613 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,(R Z6406 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3885,Z7665,(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨Z2978,Z6668,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4306 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5364 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6924,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R Z7204 u92 92),(R u65 Z30 65)⟩,⟨Z984,(R (R Z4576 u56 56) u120 120),Z984,Z984⟩,⟨(R Z1736 u33 33),(R (R Z5528 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3680,Z7509,(R u8 Z249 8)⟩,⟨Z1155,(R (R Z5123 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1950,(R (R Z5648 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2770,(R Z6451 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z465,(R Z4158 u103 103),Z7742,Z465⟩,⟨Z1332,Z5267,Z1332,Z1332⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨Z2998,Z6732,Z2998,Z2998⟩⟩,⟨⟨Z715,(R (R Z4354 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1496 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5978,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6977,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7238 u92 92),(R u65 Z63 65)⟩,⟨Z1038,Z4654,Z1038,Z1038⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5549,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6196,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3756,Z7555,(R Z297 u72 72)⟩,⟨Z1182,Z5155,Z1182,Z1182⟩,⟨Z1973,(R Z5680 u103 103),Z1973,Z1973⟩,⟨(R Z2810 u56 56),(R Z6496 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z501 76),Z4216,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1366,(R (R Z5294 u56 56) u120 120),Z1366,Z1366⟩,⟨(R u44 Z2244 44),(R (R Z5811 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3032,Z6819,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4410,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5416 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6020,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3255,Z7047,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7317,(R u1 Z100 1)⟩,⟨Z1098,(R (R Z4710 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R Z2652 u20 20),Z6274,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,Z7607,(R Z347 u72 72)⟩,⟨(R u8 Z1204 8),Z5192,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2043 8),Z5724,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4266 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1408 u92 92),(R Z5320 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),Z5840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3051,Z6857,Z3051,Z3051⟩⟩,⟨⟨Z900,(R Z4482 u103 103),Z900,Z900⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6062,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7092,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3395,Z7148,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z959 u20 20),Z4546,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1646 80),(R (R Z5505 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2521 113),Z6120,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3639,Z7489,(R u76 Z187 76)⟩,⟨Z1138,(R Z5087 u20 20),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z5621 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4126 u20 20),(R Z7691 u92 92),(R (R u8 Z379 8) u16 16)⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z5750,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5373 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5875,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6946,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7210,Z35⟩,⟨Z1016,Z4594,Z1016,Z1016⟩,⟨Z1751,Z5532,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z6156,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3725,(R Z7516 u92 92),(R u8 Z263 8)⟩,⟨Z1166,Z5133,Z1166,Z1166⟩,⟨Z1956,(R Z5655 u103 103),Z1956,Z1956⟩,⟨Z2780,Z6462,Z2780,Z2780⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4176 u56 56) u120 120),Z7761,(R Z482 u12 12)⟩,⟨Z1350,(R Z5277 u103 103),Z1350,Z1350⟩,⟨(R u44 (R u35 Z2197 35) 44),(R (R Z5784 u56 56) u120 120),(R u44 (R u35 Z2197 35) 44),(R u44 (R u35 Z2197 35) 44)⟩,⟨Z3009,Z6738,Z3009,Z3009⟩⟩,⟨⟨(R Z746 u16 16),Z4366,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R Z5400 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z5986 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,(R Z6987 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7254,(R u65 Z67 65)⟩,⟨Z1042,Z4668,Z1042,Z1042⟩,⟨Z1818,(R Z5559 u103 103),Z1818,Z1818⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6216,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3773,(R Z7567 u92 92),(R u8 Z302 8)⟩,⟨Z1190,Z5162,Z1190,Z1190⟩,⟨(R u35 Z1983 35),(R (R Z5689 u56 56) u120 120),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6514 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z525,Z4226,Z525,Z525⟩,⟨Z1374,Z5300,Z1374,Z1374⟩,⟨(R u44 Z2250 44),Z5816,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3037,(R Z6829 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4422,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1532 93),Z5429,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6034,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3261 u128 128),(R Z7057 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3585,(R Z7332 u92 92),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1111,(R (R Z4718 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨Z2663,Z6350,Z2663,Z2663⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3854,Z7625,(R (R Z351 u72 72) u103 103)⟩,⟨Z1229,(R Z5205 u20 20),Z1229,Z1229⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z5728 u56 56) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),(R Z4280 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1412,(R (R Z5332 u20 20) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3059 64),Z6876,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4498 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1569 29),Z5466,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6078,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7174,(R u65 Z22 65)⟩,⟨Z968,(R Z4560 u103 103),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6126 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,Z7495,(R u1 Z201 1)⟩,⟨Z1143,Z5099,Z1143,Z1143⟩,⟨Z1936,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨Z2731,Z6430,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R Z7695 u92 92),(R u65 Z434 65)⟩,⟨Z1316,Z5252,Z1316,Z1316⟩,⟨Z2170,(R Z5761 u103 103),Z2170,Z2170⟩,⟨Z2989,Z6684,Z2989,Z2989⟩⟩,⟨⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z5956,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z6954,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z7217,(R u1 Z39 1)⟩,⟨Z1022,(R (R Z4608 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1760,(R (R Z5538 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6178,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z3730,Z7525,Z283⟩,⟨Z1171,Z5143,Z1171,Z1171⟩,⟨Z1963,Z5662,Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6474,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4192 u20 20),Z7835,(R u76 Z488 76)⟩,⟨(R Z1355 u92 92),(R Z5285 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2231,(R Z5793 u103 103),Z2231,Z2231⟩,⟨Z3022,Z6752,Z3022,Z3022⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),(R Z5407 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5998,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3206 u128 128),Z6995,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,Z7307,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1822 35),(R Z5563 u103 103),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3799,Z7576,(R u8 Z307 8)⟩,⟨Z1195,(R (R Z5179 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u35 Z1995 35),(R (R Z5702 u56 56) u120 120),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6528 u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4240 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1386,(R (R Z5307 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u44 Z2263 44),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3043,(R Z6836 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6040,Z2435,Z2435⟩,⟨(R u64 Z3268 64),Z7066,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,Z7338,(R u65 Z125 65)⟩,⟨Z1119,Z4730,Z1119,Z1119⟩,⟨Z1856,(R Z5590 u103 103),Z1856,Z1856⟩,⟨Z2670,Z6362,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z357 8),Z3866,(R Z7638 u92 92),(R u8 Z357 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5218 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),Z5733,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,Z6616,Z2964,Z2964⟩⟩,⟨⟨Z564,(R Z4286 u20 20),Z564,Z564⟩,⟨Z1426,(R Z5345 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2318 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3063 64),Z6893,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z922,Z4506,Z922,Z922⟩,⟨(R u93 Z1583 93),Z5474,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z6086,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,Z7182,(R u65 Z26 65)⟩,⟨Z979,Z4568,Z979,Z979⟩,⟨Z1730,(R Z5524 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6132,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z7504,(R u65 Z232 65)⟩,⟨Z1147,Z5110,Z1147,Z1147⟩,⟨Z1945,(R (R Z5639 u56 56) u120 120),Z1945,Z1945⟩,⟨(R Z2756 u56 56),Z6440,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4150,(R Z7709 u92 92),(R u65 Z447 65)⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z5767 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,Z6719,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z710 80),(R Z4340 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6963,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7230,(R u1 Z43 1)⟩,⟨Z1031,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1031,Z1031⟩,⟨(R u35 Z1770 35),(R Z5543 u103 103),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2576 49),Z6187,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z3737,Z7542,Z293⟩,⟨Z1178,Z5147,Z1178,Z1178⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨Z2801,Z6482,Z2801,Z2801⟩⟩,⟨⟨(R u76 Z497 76),Z4202,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1359 u92 92),(R Z5289 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5801,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3028,Z6774,Z3028,Z3028⟩⟩,⟨⟨Z768,Z4394,Z768,Z768⟩,⟨(R u29 Z1508 29),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6012,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,Z7039,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,Z7312,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 (R u35 Z1826 35) 44),(R (R Z5568 u56 56) u120 120),(R u44 (R u35 Z1826 35) 44),(R u44 (R u35 Z1826 35) 44)⟩,⟨Z2628,(R Z6252 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z320,Z3821,Z7589,Z320⟩,⟨Z1199,(R (R Z5187 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2032,Z5714,Z2032,Z2032⟩,⟨Z2916,Z6548,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z539 76),(R Z4254 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1403,(R Z5314 u20 20),Z1403,Z1403⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3047,Z6843,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z6054,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3276 64),Z7085,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7351 u92 92),Z141⟩,⟨Z1125,Z5071,Z1125,Z1125⟩,⟨(R (R Z1865 u99 99) u108 108),Z5602,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2677 u120 120),Z6382,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z365 8),Z3879,Z7644,(R u8 Z365 8)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4294 u20 20),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5354 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,Z6909,Z3067,Z3067⟩⟩,⟨⟨Z931,Z4516,Z931,Z931⟩,⟨(R u93 Z1593 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6102,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7120 u92 92),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z7131,(R u1 Z5 1)⟩,⟨Z953,(R (R Z4538 u56 56) u120 120),Z953,Z953⟩,⟨(R u64 Z1624 64),Z5502,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3632,Z7385,Z177⟩,⟨Z1134,(R Z5081 u20 20),Z1134,Z1134⟩,⟨Z1871,Z5616,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6408 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3889,Z7680,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z5747 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4310 u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5365 u20 20) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3072 44),Z6927,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z7205,(R u65 Z31 65)⟩,⟨Z985,Z4588,Z985,Z985⟩,⟨(R Z1737 u33 33),Z5529,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),Z6150,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3682,Z7510,(R u8 Z251 8)⟩,⟨Z1158,Z5124,Z1158,Z1158⟩,⟨Z1951,(R (R Z5649 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2777,(R Z6452 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z466,Z4162,Z7743,Z466⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z5775 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z6735,Z2999,Z2999⟩⟩,⟨⟨Z722,(R (R Z4356 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z5980,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z6979,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7242 u92 92),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z4656,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5550,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2588 49),Z6204,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3763,Z7557,Z298⟩,⟨Z1184,Z5156,Z1184,Z1184⟩,⟨Z1974,(R Z5682 u103 103),Z1974,Z1974⟩,⟨Z2813,(R Z6504 u92 92),Z2813,Z2813⟩⟩,⟨⟨Z504,Z4218,Z504,Z504⟩,⟨Z1368,Z5295,Z1368,Z1368⟩,⟨(R u44 Z2245 44),(R (R Z5812 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3033,Z6821,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4414,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1529 93),Z5424,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6022,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3258 u128 128),Z7054,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3575,Z7318,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1101,(R (R Z4712 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1831,(R (R Z5577 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2653 u20 20) u56 56),Z6280,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3837,Z7608,(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1209 8),(R Z5196 u20 20),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2045 8),(R Z5725 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2934 113),Z6558,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4270 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1409 u92 92),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2307 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3052,Z6858,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4486,Z901,Z901⟩,⟨(R u29 Z1566 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6064,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7093,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3401,Z7149,(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4550,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5506,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2522,Z6122,Z2522,Z2522⟩⟩,⟨⟨(R Z190 u72 72),Z3641,(R Z7490 u92 92),(R Z190 u72 72)⟩,⟨Z1139,Z5093,Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z5622,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z4130,(R Z7692 u92 92),Z406⟩,⟨Z1309,Z5242,Z1309,Z1309⟩,⟨(R u44 Z2151 44),Z5752,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2986,Z6681,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5907,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6947,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7212,(R u1 Z36 1)⟩,⟨Z1018,Z4602,Z1018,Z1018⟩,⟨Z1755,Z5535,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6164,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3726,(R Z7517 u92 92),Z267⟩,⟨Z1167,(R (R Z5134 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6464,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4178,Z7805,(R Z483 u12 12)⟩,⟨Z1351,(R (R Z5281 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u44 (R u35 Z2198 35) 44),(R (R Z5785 u56 56) u120 120),(R u44 (R u35 Z2198 35) 44),(R u44 (R u35 Z2198 35) 44)⟩,⟨Z3012,Z6740,Z3012,Z3012⟩⟩,⟨⟨(R Z747 u16 16),Z4370,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5401 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R Z5988 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3202,(R Z6989 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,Z7279,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4670,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1819 35),(R Z5560 u103 103),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2602 113),Z6220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3793,Z7568,(R u8 Z303 8)⟩,⟨Z1191,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1191,Z1191⟩,⟨(R u35 Z1984 35),(R (R Z5694 u56 56) u120 120),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R Z2835 u120 120),(R Z6516 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z528,Z4230,Z528,Z528⟩,⟨Z1380,(R (R Z5303 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u44 Z2253 44),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3038,(R Z6831 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4432,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),Z5430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6035,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z7058,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,Z7333,(R u65 Z115 65)⟩,⟨Z1114,(R (R Z4720 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 Z1835 44),(R (R Z5581 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2664,Z6354,Z2664,Z2664⟩⟩,⟨⟨(R Z352 u103 103),Z3855,Z7630,(R Z352 u103 103)⟩,⟨Z1232,Z5212,Z1232,Z1232⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5729 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2953,Z6608,Z2953,Z2953⟩⟩,⟨⟨Z550,(R (R Z4282 u20 20) u103 103),Z550,Z550⟩,⟨Z1414,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3060 44),Z6887,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4500 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6080,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R Z7107 u92 92),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7175,(R u65 Z23 65)⟩,⟨Z969,Z4564,Z969,Z969⟩,⟨Z1712,(R (R Z5517 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6127 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7496,(R u65 Z221 65)⟩,⟨Z1144,Z5100,Z1144,Z1144⟩,⟨Z1937,(R Z5629 u103 103),Z1937,Z1937⟩,⟨Z2734,Z6432,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R Z7706 u92 92),(R u65 Z440 65)⟩,⟨Z1321,Z5253,Z1321,Z1321⟩,⟨Z2172,(R Z5762 u103 103),Z2172,Z2172⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),Z4334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5380 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5958,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6955,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7221,(R u1 Z40 1)⟩,⟨Z1025,Z4618,Z1025,Z1025⟩,⟨Z1761,Z5539,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3732,Z7526,Z290⟩,⟨Z1172,(R (R Z5144 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1965,Z5666,Z1965,Z1965⟩,⟨Z2785,Z6476,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z489 76),Z4194,Z7844,(R u76 Z489 76)⟩,⟨(R Z1356 u92 92),(R Z5286 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5795 u103 103),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3023,Z6758,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z758 80),Z4386,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z6006,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3207 u128 128),Z7010,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3536,Z7308,Z87⟩,⟨(R u93 Z1076 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 (R u35 Z1823 35) 44),(R Z5565 u103 103),(R u44 (R u35 Z1823 35) 44),(R u44 (R u35 Z1823 35) 44)⟩,⟨(R u113 Z2614 113),Z6244,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3800,(R Z7578 u92 92),(R u8 Z308 8)⟩,⟨Z1196,(R (R Z5183 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u35 Z1996 35),(R (R Z5703 u56 56) u120 120),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R Z2839 u103 103),Z6538,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z536 u12 12),Z4242,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1400,(R (R Z5308 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3044,(R Z6837 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,Z5440,Z1552,Z1552⟩,⟨(R u44 Z2440 44),Z6046,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 Z3270 64),Z7082,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7341,(R u65 Z126 65)⟩,⟨Z1121,Z5064,Z1121,Z1121⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨Z2674,Z6370,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z359 8),Z3868,(R Z7639 u92 92),(R u8 Z359 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5219,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u45 Z2095 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4288 u20 20),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1436 u12 12),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2319 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6903,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z924,Z4510,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5476,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z7114,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7185,(R u65 Z27 65)⟩,⟨Z980,Z4570,Z980,Z980⟩,⟨(R Z1733 u33 33),Z5525,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2530 49),Z6138,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,Z7506,(R u65 Z233 65)⟩,⟨Z1148,(R (R Z5111 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1946,(R (R Z5643 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6444,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R Z7710 u92 92),(R u65 Z452 65)⟩,⟨Z1328,Z5263,Z1328,Z1328⟩,⟨(R Z2184 u108 108),Z5768,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2995,Z6721,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z711 80),Z4342,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),(R Z5387 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5966,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6966,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7232,(R u1 Z44 1)⟩,⟨Z1034,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1034,Z1034⟩,⟨(R u35 Z1782 35),Z5544,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u49 Z2577 49),(R Z6190 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3738,Z7543,(R Z294 u72 72)⟩,⟨Z1179,(R Z5149 u103 103),Z1179,Z1179⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,⟨Z2803,Z6486,Z2803,Z2803⟩⟩,⟨⟨(R u76 Z498 76),Z4206,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1360,(R Z5290 u103 103),Z1360,Z1360⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5803 u56 56) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3029,Z6794,Z3029,Z3029⟩⟩,⟨⟨Z776,Z4402,Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6014,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3216 64),Z7041,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7314,(R u1 Z91 1)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨(R u44 (R u35 Z1827 35) 44),Z5572,(R u44 (R u35 Z1827 35) 44),(R u44 (R u35 Z1827 35) 44)⟩,⟨(R Z2649 u56 56),Z6256,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z326,Z3823,Z7591,Z326⟩,⟨Z1200,(R (R Z5188 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u8 Z2034 8),Z5718,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2921 113),Z6550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4258 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1404,(R Z5316 u20 20),Z1404,Z1404⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3048,Z6844,Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z6055,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3277 64),Z7087,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3616,Z7354,(R u8 Z154 8)⟩,⟨Z1127,Z5072,Z1127,Z1127⟩,⟨(R (R Z1866 u99 99) u108 108),Z5603,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2678,Z6386,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z366 8),Z3880,Z7646,(R u8 Z366 8)⟩,⟨(R u29 Z1261 29),(R Z5227 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z5740,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z4298 u20 20) u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1468 29),(R (R Z5355 u20 20) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3068 44),Z6912,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z932,Z4518,Z932,Z932⟩,⟨(R u93 Z1594 93),Z5489,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6104,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z7122 u92 92),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z7146,(R u1 Z9 1)⟩,⟨Z954,(R (R Z4540 u56 56) u120 120),Z954,Z954⟩,⟨(R Z1627 u16 16),(R (R Z5503 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),Z6115,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3633,Z7386,(R u76 Z181 76)⟩,⟨Z1135,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨(R u45 Z1873 45),Z5618,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2694 49),Z6410,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3890,Z7685,(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1293 93),Z5232,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2138 44),(R (R Z5748 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2983,Z6676,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z5871 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3080,Z6929,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7207,(R u65 Z32 65)⟩,⟨Z986,(R Z4590 u103 103),Z986,Z986⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3684,(R Z7512 u92 92),(R u8 Z261 8)⟩,⟨Z1160,(R Z5130 u103 103),Z1160,Z1160⟩,⟨Z1953,Z5650,Z1953,Z1953⟩,⟨Z2778,Z6454,Z2778,Z2778⟩⟩,⟨⟨Z476,Z4170,Z7745,Z476⟩,⟨Z1342,Z5271,Z1342,Z1342⟩,⟨Z2189,(R (R Z5779 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3005,Z6736,Z3005,Z3005⟩⟩,⟨⟨Z724,Z4358,Z724,Z724⟩,⟨(R u93 Z1498 93),(R Z5397 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z5982,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3169 64),(R Z6982 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7249,(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),(R (R Z4658 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5554,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6212,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3765,Z7558,(R Z299 u72 72)⟩,⟨Z1186,(R Z5157 u103 103),Z1186,Z1186⟩,⟨Z1975,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1975,Z1975⟩,⟨Z2828,(R Z6510 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z510,Z4220,Z510,Z510⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨(R u44 Z2247 44),(R (R Z5813 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3034,Z6823,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z813 80),Z4416,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z5426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6024,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3259 u128 128),Z7055,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3581,Z7320,(R u1 Z102 1)⟩,⟨Z1107,(R (R Z4714 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u44 Z1832 44),Z5578,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6284,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3843,Z7609,(R (R Z349 u72 72) u103 103)⟩,⟨(R u8 Z1215 8),(R Z5197 u20 20),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2048 8),(R Z5726 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2939 113),Z6560,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4276 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1410 u92 92),(R Z5328 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3055 44),Z6860,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z904 u20 20),Z4492,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6070,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3410,Z7150,(R u65 Z20 65)⟩,⟨Z962,Z4554,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5511,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6123,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3642,Z7491,Z194⟩,⟨Z1140,Z5097,Z1140,Z1140⟩,⟨Z1924,(R Z5625 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R Z7693 u92 92),(R u1 Z408 1)⟩,⟨Z1310,(R (R Z5243 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u44 Z2152 44),Z5754,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2987,Z6682,Z2987,Z2987⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5375 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5935,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z6948 u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z7213,(R u1 Z37 1)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨Z1756,Z5536,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6170,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3727,(R Z7520 u92 92),Z281⟩,⟨Z1169,Z5141,Z1169,Z1169⟩,⟨Z1960,(R (R Z5659 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z6470,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z485 u12 12),Z4186,Z7809,(R Z485 u12 12)⟩,⟨Z1353,Z5282,Z1353,Z1353⟩,⟨(R u44 Z2199 44),Z5786,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3017,Z6742,Z3017,Z3017⟩⟩,⟨⟨(R Z748 u16 16),Z4374,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z5990,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3204,(R Z6990 u92 92),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,Z7280,(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),Z4676,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 (R u35 Z1820 35) 44),(R Z5561 u103 103),(R u44 (R u35 Z1820 35) 44),(R u44 (R u35 Z1820 35) 44)⟩,⟨(R u113 Z2603 113),Z6224,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3794,Z7570,(R u8 Z305 8)⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨(R u35 Z1989 35),(R (R Z5698 u56 56) u120 120),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6520 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4234,Z531,Z531⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R u44 Z2254 44),(R Z5820 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3041,(R Z6834 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4434,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6036,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3265 64),Z7060,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7335,(R u65 Z116 65)⟩,⟨Z1116,Z4722,Z1116,Z1116⟩,⟨(R u44 Z1836 44),(R (R Z5582 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z6356,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z354 8),Z3856,(R Z7633 u92 92),(R u8 Z354 8)⟩,⟨Z1238,Z5213,Z1238,Z1238⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5731 u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z6610,Z2959,Z2959⟩⟩,⟨⟨Z555,(R (R Z4284 u20 20) u103 103),Z555,Z555⟩,⟨Z1417,(R Z5337 u20 20),Z1417,Z1417⟩,⟨(R u109 Z2316 109),Z5856,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,Z6889,Z3061,Z3061⟩⟩,⟨⟨Z920,Z4502,Z920,Z920⟩,⟨(R u93 Z1581 93),Z5472,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,Z7108,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7176,(R u65 Z24 65)⟩,⟨Z970,Z4565,Z970,Z970⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z6128 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R Z7501 u92 92),(R u65 Z226 65)⟩,⟨Z1145,Z5108,Z1145,Z1145⟩,⟨Z1940,(R (R Z5634 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2742,Z6434,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R Z7707 u92 92),(R u65 Z441 65)⟩,⟨Z1322,(R (R Z5254 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2179,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2179,Z2179⟩,⟨Z2991,Z6704,Z2991,Z2991⟩⟩,⟨⟨Z696,Z4336,Z696,Z696⟩,⟨(R u93 Z1490 93),(R Z5381 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5960,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6956,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7227 u92 92),(R u1 Z41 1)⟩,⟨Z1027,(R Z4622 u103 103),Z1027,Z1027⟩,⟨Z1762,Z5540,Z1762,Z1762⟩,⟨Z2574,Z6184,Z2574,Z2574⟩⟩,⟨⟨Z291,Z3733,Z7540,Z291⟩,⟨Z1173,Z5145,Z1173,Z1173⟩,⟨Z1966,(R (R Z5668 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z6478,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z491,Z4196,Z7846,Z491⟩,⟨(R Z1357 u92 92),(R Z5287 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5797,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3024,Z6765,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z759 80),Z4388,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),(R Z5409 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6008,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3208 u128 128),Z7013,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R Z7309 u92 92),Z88⟩,⟨(R u93 Z1077 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 Z1824 35),Z5566,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2616 113),Z6246,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3811,(R Z7580 u92 92),(R u8 Z309 8)⟩,⟨Z1197,Z5184,Z1197,Z1197⟩,⟨Z2001,(R (R Z5704 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2893,Z6540,Z2893,Z2893⟩⟩,⟨⟨(R Z537 u12 12),Z4246,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1401,(R (R Z5309 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5829 u103 103),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3045,Z6840,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4458,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u44 Z2446 44),Z6050,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3271 64),Z7083,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z7343 u92 92),(R u65 Z128 65)⟩,⟨Z1122,Z5068,Z1122,Z1122⟩,⟨Z1860,(R (R Z5594 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2675 u120 120),Z6372,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u8 Z360 8),Z3874,(R Z7640 u92 92),(R u8 Z360 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5220,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 Z2096 45),Z5735,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2969,Z6624,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z593 76),(R Z4289 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5349 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),Z5861,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3065 64),Z6905,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z926,Z4512,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6094,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z7115,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7202,(R u65 Z28 65)⟩,⟨Z981,(R (R Z4573 u56 56) u120 120),Z981,Z981⟩,⟨(R Z1734 u33 33),Z5526,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2531 49),Z6140,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3675,Z7507,Z244⟩,⟨Z1149,Z5113,Z1149,Z1149⟩,⟨Z1947,Z5644,Z1947,Z1947⟩,⟨Z2768,(R Z6449 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z455,Z4154,(R Z7720 u92 92),Z455⟩,⟨Z1329,(R (R Z5264 u56 56) u120 120),Z1329,Z1329⟩,⟨(R Z2185 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2996,Z6723,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z712 80),Z4346,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1494 93),(R Z5388 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5968,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6971 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7233,(R u1 Z45 1)⟩,⟨(R Z1036 u92 92),(R Z4646 u103 103),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u35 Z1783 35),Z5545,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6192 u92 92),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3739,Z7544,(R Z295 u72 72)⟩,⟨Z1180,Z5150,Z1180,Z1180⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨Z2807,Z6488,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z499 76),Z4210,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1362,(R Z5291 u103 103),Z1362,Z1362⟩,⟨(R Z2241 u99 99),(R (R Z5807 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3030,Z6798,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z6016,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z7042 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3566,Z7315,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨(R u35 Z1828 35),(R (R Z5573 u56 56) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6264,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z340,Z3824,Z7592,Z340⟩,⟨Z1201,(R (R Z5189 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u8 Z2037 8),Z5719,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4260 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1406,(R Z5317 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z5837 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3049,Z6845,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5457,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6058 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3280 64),Z7089,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3617,Z7356,(R (R Z165 u12 12) u20 20)⟩,⟨Z1128,(R Z5073 u20 20),Z1128,Z1128⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5604 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2679 u120 120),Z6402,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z369 8),Z3881,Z7663,(R u8 Z369 8)⟩,⟨(R u93 Z1281 93),Z5228,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨Z618,(R (R (R Z4300 u20 20) u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1469 29),(R Z5357 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5867,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6918,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z933,(R Z4522 u103 103),Z933,Z933⟩,⟨(R u93 Z1595 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6106,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,(R Z7125 u92 92),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39604 ok39604)
