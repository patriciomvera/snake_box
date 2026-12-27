import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 1135007169977434128) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 882780298318929928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 792723703766220812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 6936804533563976614036) (lf 98967589650476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 1130511268676403222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 6789077440436839301140) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 16107044899) (lf 5704491029) (lf 5704491029)) (node (lf 1564827) (lf 139654889193596) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 972885277557686299) (lf 6241755165) (lf 6241755165)) (node (lf 66528440393833) (lf 11812503588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 1080987066810892384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 1135002771931168814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 16376004724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 1135039055815114768) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 16845438984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007367613317292) (lf 1062946278478807052) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 24740957921293) (lf 107212852920336) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957911) (lf 131953073193006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1071946881670430756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389300) (lf 972874286468104212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 117657878806662) (lf 13086916648) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548461) (lf 1144013269854748712) (lf 1548461) (lf 1548461)) (node (lf 17114587351) (lf 16845946950) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456473) (lf 7969885242734605287460) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88859811120685952352403462) (lf 783712100156669968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 9298167918430513791028) (lf 14564253833) (lf 14564253833)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 135252279214136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 139648446742556) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712333) (lf 10403020812) (lf 1712333) (lf 1712333)) (node (lf 140203907735727) (lf 792714907807285262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980775231620) (lf 13087506460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007638) (lf 101166881374235) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511283) (lf 7969732112650693017622) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1261056277933637640) (lf 107214463991860) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819292335) (lf 1008923970718318632) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 16846225512) (lf 876645) (lf 876645)) (node (lf 2089211) (lf 936845490657034278) (lf 2089211) (lf 2089211))) (node (node (lf 57727112224777) (lf 16107044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766004360) (lf 9298122895628379537484) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 13282196226605860028456) (lf 7969822176946659196936) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490077) (lf 9003074076237361938520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1130512368053829652) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792527921232) (lf 936845489046421518) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250851340) (lf 13087637548) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16711622837) (lf 16912449620) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 891813891691561016) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 127553416003606) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8117414155484147122316) (lf 1144026468625399884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 9371729710346070769708) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 792710509358055432) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 972885283463430212) (lf 2089087) (lf 2089087))) (node (node (lf 11068532865973856059428) (lf 94563637493776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114947140) (lf 9150593984532266614870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613)) (lf 3277107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 1008918473160097808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730827) (lf 1130512367248523272) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091597) (lf 7969732107153134878732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1130533258909286422) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 8707538824106122330132) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1080958476085461032) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295481) (lf 8560118002699601379364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 9298239972726016966702) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 108863999754296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 10469310492) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065127054) (lf 1130493675819008012) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574767) (lf 7674674273965792755724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 112163272884240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 100067638165556) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 828753601303609382) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 8707691946493453205524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675913) (lf 136347495456808) (lf 1543675913) (lf 1543675913)) (node (lf 12685058205) (lf 1116992771199516712) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 1130531064315183192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238713) (lf 114360215797796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035927981531652258) (lf 1008892084880637968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638143173) (lf 9150593966940080570422) (lf 15638143173) (lf 15638143173)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015)) (node (lf 3244303) (lf 129755526299716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 85767544438812) (lf 1466419) (lf 1466419)) (node (lf 1974481) (lf 1130522263255973902) (lf 1974481) (lf 1974481)) (node (lf 17114718439) (lf 6125057700878335901710) (lf 17114718439) (lf 17114718439))) (node (node (lf 25839664226311) (lf 878300893853155356) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825655861) (lf 139650191573046) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 138001998282822) (lf 778323) (lf 778323)) (node (lf 66528440148023) (lf 7305658333195195957270) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286299) (lf 1144021519816441908) (lf 1286299) (lf 1286299)) (node (lf 1564849) (lf 1080987063388209192) (lf 1564849) (lf 1564849)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 114360350015526) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10920940896786378424328) (lf 94560953106448) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679563) (lf 9150666036628746534988) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 108860778528776) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 135254426697816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593222676) (lf 11677319208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1130533258775068692) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074417) (lf 7674674275065304383502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 136353804124246) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 135249997512726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 123158389325908) (lf 319523) (lf 319523)) (node (lf 11953868503918561476612) (lf 8265060173910305767468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 1044949474571255888) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 97318390292645) (lf 1135001672419213328) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 1130480481410842632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930661) (lf 792714907673067532) (lf 68727060930661) (lf 68727060930661)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 1144026463994478608) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988943) (lf 1130522262853320712) (lf 14966988943) (lf 14966988943)) (node (lf 139104127590573) (lf 9076536751577721241612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 10066550806) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867123) (lf 7231862348601457147924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966046916740) (lf 17046683715) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150015983770) (lf 1144009971319816232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911)) (node (lf 66528305946681) (lf 9076626836764408348708) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1026919682631049378) (lf 1144046255204073539) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503777927) (lf 8264961099116549947444) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 7305586267904576503816) (lf 7986864231) (lf 7986864231)) (node (lf 3383707) (lf 9076734934150581715000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1130511268005314572) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541540398) (lf 107761535320076) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 95118293049477) (lf 123151745310736) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418967) (lf 123157382692916) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769429) (lf 972868789379727398) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664461493) (lf 114359142055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972877321) (lf 107213927120940) (lf 5972877321) (lf 5972877321)) (node (lf 16980091037) (lf 1080976068271767592) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401323098192) (lf 1130537661385048152) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1121531563521933496) (lf 118758262374436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31338833174565) (lf 11543085072) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564335753) (lf 9372080996614564446262) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266164902) (lf 936845488643768328) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 134153707094086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 7527055294175667142684) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 10403037198) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 7305649321597894688782) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 107212853379100) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 131955086458956) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608356753915930) (lf 138004279984232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113038991888536552793096246) (lf 7674674279463350894614) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164980977407000588) (lf 112163272949836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 104466222612656) (lf 1135039055815114792) (lf 104466222612656) (lf 104466222612656)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 882806693846089784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11611234443) (lf 5637472272) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 1135024762163740756) (lf 1663115) (lf 1663115)) (node (lf 1117024664621465828) (lf 127552476479496) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457321) (lf 134156257230956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 688168) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1130538756333289492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 7969930266636251168782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 136354475212896) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130534360702631992) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 7305658340891777351716) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 138551552344148) (lf 1400995) (lf 1400995)) (node (lf 13758931077) (lf 8265105209906579554348) (lf 13758931077) (lf 13758931077)) (node (lf 15906709733) (lf 792711608869699592) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678910) (lf 1044953872617767000) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 130303739125925) (lf 1144009971319816208) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 1130484879457419272) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930162339885) (lf 81373255860236) (lf 59930162339885) (lf 59930162339885)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 138546787287056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 1130534357481406472) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 8707610877302113878028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 112161863598126) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 96768029392923) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867061) (lf 9076536755975767752724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 107214463729704) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 1008905279020367912) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 972886381565771846) (lf 15101321431) (lf 15101321431)) (node (lf 13872496542763149099064) (lf 8560172045895129923620) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 14564335815) (lf 1116991671688134708) (lf 14564335815) (lf 14564335815)) (node (lf 7986798631) (lf 9076473698983914684424) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 123155772080156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513262256791060496) (lf 972862741059141644) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 140203907735783) (lf 8707908114877520871436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907278172292) (lf 138551552344080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010591510958326464662) (lf 139650057355316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1130533259983028262) (lf 15101272279) (lf 15101272279)) (node (lf 1117027414004498612) (lf 6125057705276382412822) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5973155861) (lf 878300895061114926) (lf 5973155861) (lf 5973155861)) (node (lf 8523341871) (lf 117653516222504) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 16846094424) (lf 15101305041) (lf 15101305041)) (node (lf 1121530463204868280) (lf 129753378816036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57728185999399) (lf 13690830864) (lf 57728185999399) (lf 57728185999399)) (node (lf 972891882010476680) (lf 1135019264605585484) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13282196226605860044900) (lf 1098975075229401096) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 9076843033735778336848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 16308920467) (lf 918820091528314908) (lf 16308920467) (lf 16308920467)) (node (lf 5704933395) (lf 138000521658388) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695761) (lf 9076536752677232869390) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 1135014318951071772) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639529) (lf 14362001492) (lf 8120639529) (lf 8120639529)) (node (lf 2056413) (lf 138005219508342) (lf 2056413) (lf 2056413)) (node (lf 140204444672231) (lf 107762206408726) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14832345237) (lf 1080976073842098252) (lf 14832345237) (lf 14832345237)) (node (lf 614467) (lf 1144052852273938472) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 5460866824533992112136) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 1062950678941237304) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8633859947400709554314) (lf 139646432772112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1135039055815114836) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 6051171644292049518604) (lf 15906726059) (lf 15906726059)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3309943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 16643981352) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 16845537300) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367650955440) (lf 129751902421006) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 138554572243056) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 16845832248) (lf 6510321693) (lf 6510321693)) (node (lf 9150697582724241866934) (lf 891809494249029668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139809902597) (lf 1080981571400237142) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468229559387742274) (lf 9298167914032467279916) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16443613413) (lf 78074452492296) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 14496956504) (lf 3162371) (lf 3162371))) (node (node (lf 130304007577765) (lf 1135006070465789968) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 7674521151578461880332) (lf 132507057873101) (lf 132507057873101)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 6936768500368374268044) (lf 1144014369366392848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 6789140486433576091660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2751602697) (lf 3219847) (lf 2751602697) (lf 2751602697)) (node (lf 9002857885867424759972) (lf 100067101294636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1130522263792844822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 7231799298206673846292) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (node (lf 2056383) (lf 918828887084204072) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1130522266879852612) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393817) (lf 7231952429390097743908) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274414891845003001860) (lf 1080987068958376032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1761479) (lf 1144009971320127534) (lf 1761479) (lf 1761479)) (node (lf 15369543845) (lf 7674512142180183867400) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 16510222454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 1144046255204073488) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 698136016963354636) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 1098975075497836556) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 548880) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669491) (lf 136351119769646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 11007123492) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 11812372500) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117659959222418) (lf 117660831105064) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548445) (lf 963870381587218472) (lf 1548445) (lf 1548445)) (node (lf 2089183) (lf 13959913552) (lf 2089183) (lf 2089183)) (node (lf 136905775456441) (lf 8560181053094384680996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100617059360903) (lf 810733698323546128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995657) (lf 8265060179407863906358) (lf 15637995657) (lf 15637995657)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 108864805060676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 16174686383) (lf 774704900767809564) (lf 16174686383) (lf 16174686383)) (node (lf 15101206733) (lf 16845471756) (lf 15101206733) (lf 15101206733)) (node (lf 16175194287) (lf 6789068429939049660430) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828892453707908) (lf 878296495806578716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 101166881923128) (lf 778333) (lf 778333)) (node (lf 69827109511255) (lf 8560027923010472411158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1261056277933621256) (lf 1008905279020490804) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325175) (lf 1080981565829988392) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1130534364192292972) (lf 942187) (lf 942187)) (node (lf 2056435) (lf 1044931881714122790) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999369) (lf 16643981328) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 8707691939896383438856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 129756868477016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 1008892084881096732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089988771729391762) (lf 1130522263658627092) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107241) (lf 972874286065451022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023080250851336) (lf 13087653934) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136351858475188) (lf 17046683732) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 1130512370469748792) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 129752439291926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843357) (lf 117653516222531) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 6789032397843495747592) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 13154779204) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11068532857727317475340) (lf 1008900880973791248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344237589254090412032012) (lf 9150666042126304673878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 5534689831825006821388) (lf 68727060930667) (lf 68727060930667)) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1080976068271767568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730823) (lf 936833943771676680) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091565) (lf 8560027917512914272268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 1071941933532561430) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 16644595832) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1400987) (lf 810743593928343592) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (node (lf 66528440164409) (lf 8707691955289546227748) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 125905692565637) (lf 1117024657037197347) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 9298276001523035996206) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 6124994647185017716744) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 7969930289725995352120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 94568469331996) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 1130494775330652172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 7969822179145682452492) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017446539126980612) (lf 5637693456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 112162266251316) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 1130504672680280102) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028069) (lf 9002839851673342902292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825393685) (lf 138551552344104) (lf 3825393685) (lf 3825393685)) (node (lf 16980091061) (lf 1144014369366392872) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 1130533263338471512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905641107641) (lf 8560262117887677497380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035923583015338118) (lf 1080949679992307728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564237449) (lf 9371954895824997842998) (lf 14564237449) (lf 14564237449)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959)) (node (lf 3326223) (lf 114362497499206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 1008892084880736284) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 1130533258372415502) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 792723703900438542) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215980696489771014) (lf 819740898585133084) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 66524279136309) (lf 13690896460) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 138002669371472) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 91269531746326) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 1548473) (lf 1117015860944044072) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 118758396592166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 95660598951952) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1008923970718318676) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 7969930263337716285448) (lf 16175145189) (lf 16175145189)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 12080021544) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 7969822180245194080270) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 138552827412566) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1130531062167699512) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 792724804888477732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 131954482479188) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 1008900880974118956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 8707493781512778776584) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 1098992670099800144) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97318390292621) (lf 1144008871808172048) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 698136016694919176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 6789068428839538032652) (lf 68727060930637) (lf 68727060930637)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 117653516222480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730767) (lf 1044920334828765192) (lf 16040730767) (lf 16040730767)) (node (lf 130307497500845) (lf 90169349013516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 139649520484396) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 10403102742) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159701) (lf 7305649324896429572116) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 810733704834072708) (lf 17047249022) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 918833285130780712) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 13154345028) (lf 6510338135) (lf 6510338135)) (node (lf 66527500640313) (lf 101166076067876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1026915284114751620) (lf 1144046259834699888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253893) (lf 8855355988668131672116) (lf 14564253893) (lf 14564253893)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 114361557975096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 112160655638556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1130512367516958732) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 7969930265536739541004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112710479093893) (lf 123158389325840) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1130522264866586662) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863588) (lf 9002983966861419020308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5973155863) (lf 1080971124496269356) (lf 5973155863) (lf 5973155863)) (node (lf 1564735) (lf 1117004865827602472) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1130538760896692312) (lf 15101321433) (lf 15101321433)) (node (lf 1121531563521802424) (lf 8707908128071660404772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 22542605918217) (lf 11677319184) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077577) (lf 963882476215369804) (lf 15638077577) (lf 15638077577)) (node (lf 1908841) (lf 972874285662797832) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 8560262142076933308496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 783712102706954268) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 1130485979774369812) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 7969732108252646506510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 1008892084880957468) (lf 11745222791) (lf 11745222791)) (node (lf 3825639465) (lf 136353133035596) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 138004548419692) (lf 1827037) (lf 1827037)) (node (lf 140204444672243) (lf 7969822184643240591382) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020038606868) (lf 963882483530252364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1597507) (lf 1144046255204073512) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 16375832692) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 936849889374634040) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15772000427) (lf 131948911853584) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1117015860944044116) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939)) (node (lf 3375405) (lf 135255768875116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 14362001448) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 9932333076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 114358739402766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 688195) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 138553498501216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130537659237564472) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363734) (lf 7969741127546529169444) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1466531) (lf 139646433132611) (lf 1466531) (lf 1466531)) (node (lf 15369543813) (lf 9150548925446248644652) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 6789041405042750504968) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443547838) (lf 1062968271127281752) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 130303739125901) (lf 819754091852234768) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 6051207673089068548108) (lf 68726792233005) (lf 68726792233005)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 97318524510375) (lf 139646433132560) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 1130537656016338952) (lf 14966907023) (lf 14966907023)) (node (lf 8855504637150434525356) (lf 828759097855115276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 11677630510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 828752501791981604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305913909) (lf 90169885884436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782145171) (lf 107214597963816) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 1080962874132037672) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 1130537660177088582) (lf 1843423) (lf 1843423)) (node (lf 136905775554793) (lf 9002893903664964468772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 10469212176) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077639) (lf 8265105214304626065460) (lf 15638077639) (lf 15638077639)) (node (lf 6912794663) (lf 82472499068936) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 131951865233436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884082704) (lf 1130522263121756172) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175194343) (lf 127552744914956) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 139646432993296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1130537658029604902) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135041812513980596) (lf 6789140491931134230550) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155849) (lf 918841538044854318) (lf 5973155849) (lf 5973155849)) (node (lf 1564855) (lf 123151745450024) (lf 1564855) (lf 1564855)) (node (lf 15101272273) (lf 1130533264412213352) (lf 15101272273) (lf 15101272273)) (node (lf 1024123) (lf 134151425392676) (lf 1024123) (lf 1024123))) (node (node (lf 57727112241161) (lf 688144) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476048404616) (lf 8265105227498765598796) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13282160193960349040680) (lf 1107982274484158472) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 129756331606096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 828747553519894548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171752) (lf 90169483231246) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 44531361898505) (lf 1144021518205829148) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 15033172052) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1441947) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 108861718052886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861581) (lf 1117004870861127756) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 5534653800828964536328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054572732) (lf 1071957878195994680) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1417261) (lf 783720896249823248) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1144046255204073556) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 792711609138135052) (lf 16040943819) (lf 16040943819)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 16912449576) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 130851414065166) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1946329107) (lf 15033720928) (lf 1946329107) (lf 1946329107)) (node (lf 2056381) (lf 139654083887216) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 891820483057057819) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957162926262) (lf 972874287541846052) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 1468220762288046086) (lf 8264961095818015064110) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15906676933) (lf 5534689829625983565832) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 15570698344) (lf 3187075) (lf 3187075))) (node (node (lf 103915728511117) (lf 918834384642424848) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 138000521560072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 8707538819708075819020) (lf 132507057873069) (lf 132507057873069)) (lf 3178821))))) (node (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (node (lf 8707709976289488486564) (lf 112155823800336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 891787497707888648) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 7231862344203410636812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9002857885867424759956) (lf 112161729380396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1044920335768289302) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 7674521155976508391444) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 963864884028997672) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1130531062973005892) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393785) (lf 7305739405685070168100) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274414894044026257412) (lf 1117015865977405536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1892551) (lf 9150593962542034059310) (lf 1892551) (lf 1892551)) (node (lf 9003074085041038983332) (lf 7969660047360073564168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 8707746009480191049784) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 1135043453861691408) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074081079438) (lf 1130484879725854732) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574823) (lf 11812306956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217707533) (lf 1597456) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091751) (lf 138550143057966) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 16845668388) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028083) (lf 7674674278363839266836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870385950048390) (lf 123158389325864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072765) (lf 1008906378532012072) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 16846028880) (lf 1843297) (lf 1843297)) (node (lf 136905775325369) (lf 8781541981979301953572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005875364007) (lf 819740897712504848) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335813) (lf 1008906378532257846) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 792724803009429512) (lf 16577847527) (lf 16577847527)) (node (lf 3162383) (lf 114362363281476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 810733698323644444) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 1130494775464869902) (lf 16174948557) (lf 16174948557)) (node (lf 17114718443) (lf 6051207674188580175886) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 138001058758712) (lf 761939) (lf 761939)) (node (lf 69827109511223) (lf 8707601875600417259542) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 1117010363385823272) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1130537662727225452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 11812519974) (lf 2056427) (lf 2056427))) (node (node (lf 10920724715757726105608) (lf 16912449552) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5167996939) (lf 9150593979034708475980) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 9076626821371245559816) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 130856380121176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 1080949679992766492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1044920335634071572) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107185) (lf 1044931880103510030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1225023080250834952) (lf 12080021539) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516157) (lf 123159664394326) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 972878684984377400) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 130851950936086) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1835164) (lf 117660831105108) (lf 1835164) (lf 1835164)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 7231754255613330292744) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529086) (lf 13288996934) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068532865973856059404) (lf 1080958476085461008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827885064449117683724) (lf 9372081028500401651824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 1117004865827602448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027382927) (lf 972852292208517128) (lf 14027382927) (lf 14027382927)) (node (lf 132507057627309) (lf 8781388846397831544844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130537656955863062) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 6125057704176870785044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 16912449603) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056363) (lf 1116988373152940072) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130538759554515012) (lf 14832738461) (lf 14832738461)) (node (lf 66528306077785) (lf 8781478931584518651940) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125906229436549) (lf 1117024662070427760) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909063) (lf 9372062977818008420398) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 792716006916276232) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 95667980976156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 138000521592844) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 8707691942095406694412) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95118293049483) (lf 13086916624) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 12080283700) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1130511269750145062) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028021) (lf 101165002326036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5972877333) (lf 139651063988264) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 112155823800360) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 1071975468972752984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136904835801273) (lf 8781623046772594769956) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035927981061849222) (lf 1116978477548142608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15637979273) (lf 9372026953419035902006) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 118760544075846) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 6420241642551826022428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206733) (lf 1130537656418992142) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 6789140487533087719438) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 878301993364799516) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655849) (lf 117661435084876) (lf 3825655849) (lf 3825655849)) (node (lf 778267) (lf 138003206242392) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 972874286602321942) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 1548465) (lf 1135030259721961512) (lf 1548465) (lf 1548465)) (node (lf 1876163) (lf 1130538762373087342) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 127554489745446) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154485291) (lf 100059182333968) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1080981565829988436) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 114358336749576) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 134155988795496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 12214255656) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8560117990604973473806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 139652339056726) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130533261190987832) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 6789149506826970382372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 136347495596099) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 1080958476085788716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388927) (lf 1107999869354557520) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 130304007577771) (lf 918829986595848208) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 1130481580922486792) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 7674512144379207122956) (lf 68727060930605) (lf 68727060930605)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 131948912214032) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681671) (lf 1130531058946473992) (lf 16040681671) (lf 16040681671)) (node (lf 139104127393965) (lf 6789149493632830849036) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 98967723868206) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 7969732111551181389844) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966516703364) (lf 94560953106467) (lf 98966516703364) (lf 98966516703364)) (node (lf 4094074909) (lf 98961684070440) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 16845930564) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466033208) (lf 7305793448880598712356) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026919682161262724) (lf 1135043458626453624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15637995717) (lf 1008905279020630068) (lf 15637995717) (lf 15637995717)) (node (lf 7449927719) (lf 7969669054559328321544) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 8560262128882793775160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 10469670940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 936833944040112140) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 114358605185036) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 131954482479120) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 136351522422836) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1044926383417786406) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513076) (lf 118757188632596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825377289) (lf 1116999921515298860) (lf 3825377289) (lf 3825377289)) (node (lf 4228309039) (lf 1135019264605519912) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 14496784472) (lf 15101321425) (lf 15101321425)) (node (lf 9187586568371679461560) (lf 9076843009546522525732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727112241189) (lf 12080021520) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638143113) (lf 1080976068271833164) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642343) (lf 1044931879700856840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 9076770976141740277840) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 8560027918612425900046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95667109314694) (lf 1080971123422527516) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279119913) (lf 138552156323916) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 138004682637422) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 8707691947592964833302) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164998020038606860) (lf 1008918477656555596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 1135043453861691432) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 16846323828) (lf 1990891) (lf 1990891)) (node (lf 139104664527037) (lf 972878686393663544) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745452171) (lf 136347495235600) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710789) (lf 1135030259721961556) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 5460875833932270125068) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 135255903092846) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 15033172008) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 10403086356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587504) (lf 118756785979406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161436819) (lf 1597524) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 139653010145376) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130538758749208632) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363702) (lf 91270471270436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 139651063988308) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 8855446056262632734764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 8559928836122088685576) (lf 15638241477) (lf 15638241477)) (node (lf 1148555359906676926) (lf 1071975470382039128) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 103915728511141) (lf 98961684070416) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 738675560167014408) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 792716007184711692) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 1080987063388209168) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 1130538755527983112) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368015970476) (lf 936845488912203788) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944059559947) (lf 3506559) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 972867689868099620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300565) (lf 828759098391986196) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145159) (lf 112155286634531) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 1116991671687872552) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554777) (lf 9076680879959936892964) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 88859811084653856798556166) (lf 85764591550480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382921) (lf 9150548929844295155764) (lf 14027382921) (lf 14027382921)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 130854232637496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756624) (lf 1130531059214909452) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192058031) (lf 129751768203276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 139651063988240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 12214501430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 11141341222) (lf 16711885015) (lf 16711885015)) (node (lf 1135043461982748852) (lf 7231862349700968775702) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1261056275651919880) (lf 1080971124630487086) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564847) (lf 136347495596072) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764496) (lf 1130537662458789992) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1040507) (lf 135250937036836) (lf 1040507) (lf 1040507))) (node (node (lf 31338833158153) (lf 14362001424) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044953874094915720) (lf 8855401037858544992332) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13282196222757368004648) (lf 11812274184) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440925) (lf 134154378182736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 792724803412082702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 44531361882121) (lf 1335336) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297269) (lf 16107044948) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 2056368) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 114359276273686) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 1135019269370642508) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 783720898799976492) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 1139548160517701820) (lf 1107986675215024184) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 59926403915789) (lf 810742494416699408) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1135043453861691476) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 6789041407241773760524) (lf 16040943787) (lf 16040943787)) (lf 3408175))) (node (node (node (lf 1140924423) (lf 3424633) (lf 1140924423) (lf 1140924423)) (node (lf 103915996881045) (lf 17046683688) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 828747553654112278) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 6051207677487115059220) (lf 1990771) (lf 1990771))) (node (node (lf 1946329093) (lf 15033172035) (lf 1946329093) (lf 1946329093)) (node (lf 1564851) (lf 138555109113976) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130512371275055172) (lf 6241820701) (lf 6241820701)) (node (lf 9372058511608756486326) (lf 1044931881579905060) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88253503491431971867082756) (lf 1135024766928781398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229558381068294) (lf 8265060175009817395246) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906676901) (lf 6051198663690790535176) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 15839133804) (lf 3195139) (lf 3195139))) (node (node (lf 130304007577741) (lf 100061195714576) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 82472767504396) (lf 139104127639757) (lf 139104127639757)) (lf 3195205))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 8707655931444491223180) (lf 963882476215304208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 891797947497889800) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823917) (lf 7305649320498383061004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9195012228) (lf 3391869) (lf 9195012228) (lf 9195012228)) (node (lf 9002839869819446395028) (lf 11543412780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 1130531059885998102) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 7969669061156398088212) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 1008900880973791272) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1130533261996294212) (lf 16980386013) (lf 16980386013)) (node (lf 66528440295513) (lf 7969822192339821985828) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413499013) (lf 1135030262339436640) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630343) (lf 9371954891426951331886) (lf 1630343) (lf 1630343)) (node (lf 1892455) (lf 8707529810309797806088) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 107764488110136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 1144052852273938448) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 738675560435449868) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856897071) (lf 7231952416195958210572) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 107213926793232) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 139649654702126) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 138000521805862) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641320629) (lf 7969822183543728963604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117659959222406) (lf 131954482479144) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685058221) (lf 1080963973643681832) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238745) (lf 108862657576996) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 819750800901554310) (lf 85767544340496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077637) (lf 8855446061760190873654) (lf 15638077637) (lf 15638077637)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 3211535) (lf 118760409858116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 918820090991149084) (lf 131953275027628) (lf 131953275027628)) (node (lf 1843409) (lf 936833944174329870) (lf 1843409) (lf 1843409)) (node (lf 16040943791) (lf 82472901722126) (lf 16040943791) (lf 16040943791))) (node (node (lf 25839664226315) (lf 810733699330375708) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 138001864065092) (lf 761931) (lf 761931)) (node (lf 66528440279095) (lf 90170020102166) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 221203) (lf 1080971125033140276) (lf 221203) (lf 221203)) (node (lf 1564857) (lf 1144031961552699432) (lf 1564857) (lf 1564857)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 10920940896786378440712) (lf 17046683664) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12175328511995280900106) (lf 9298167931624653324364) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16712016103) (lf 101164197019656) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 134154915053656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 11543085096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1130531059751780372) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 11812323342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 131955757547606) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130522266074546232) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 134150485868566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 123151745450051) (lf 303139) (lf 303139)) (node (lf 11953940565911115702338) (lf 8264961094718503436332) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902398014) (lf 972891880533196880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11068532865973856010252) (lf 1116987273641295888) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 698134917183275016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 6124985642184786214924) (lf 68726792478765) (lf 68726792478765)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1135019264605519888) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 972862740790706184) (lf 16040845521) (lf 16040845521)) (node (lf 139104127590605) (lf 9002749775282748817420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508531) (lf 136350985551916) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415303) (lf 1130538756467507222) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157))) (node (node (lf 98966516703378) (lf 16913031292) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056347) (lf 1135002771930857512) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 13153894427) (lf 16980353181) (lf 16980353181)) (node (lf 66528306077753) (lf 9002839860469435924516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810742502000967812) (lf 1135039060579942512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036103) (lf 9372080992216517935150) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 6789077433839769534472) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 131404458746023) (lf 98966515908636) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 882790748511567884) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 101164465455116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093899) (lf 117660831105040) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418983) (lf 117659824472116) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 1130512369261789222) (lf 8120901719) (lf 8120901719)) (node (lf 136905641205941) (lf 108861583835156) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825393673) (lf 918841537910636588) (lf 3825393673) (lf 3825393673)) (node (lf 16980091053) (lf 963882476215304232) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 1130534362850115672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121531563521933528) (lf 9076770951952484466724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8486322024707295297670) (lf 327696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143185) (lf 9372062982216054931510) (lf 15638143185) (lf 15638143185)) (node (lf 15503777959) (lf 828759097586679816) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 129755660517446) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 1130538755930636302) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 7231862345302922264590) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997189164187654) (lf 918841536836894748) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 66524279136297) (lf 123158993305676) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 127555161251944) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 11812388886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 112155823800387) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 1117024657037197352) (lf 1515697) (lf 1515697)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 129753513033766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745468587) (lf 112155286634512) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 1117010363385823316) (lf 1925323) (lf 1925323)) (node (lf 16712081641) (lf 118756383326216) (lf 16712081641) (lf 16712081641)) (node (lf 3326247) (lf 135255500439656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 13690830888) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 101164599672846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 516123) (lf 131956428636256) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 1071957876786708536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 7231871364596804927524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 136352529055828) (lf 1368227) (lf 1368227)) (node (lf 15369609413) (lf 1144008871808499756) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 6051171642093026263048) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443678942) (lf 13960085584) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 95119232770189) (lf 1135002771930857488) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 698139315229851656) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 7969660049559096819724) (lf 62129722466349) (lf 62129722466349)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 136347495596048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13624729743) (lf 1130533257969762312) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368016167116) (lf 7231871351402665394188) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 100067235512366) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 747687708499165220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867093) (lf 8560027921910960783380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 107213926793256) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 963869282075574312) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 972886377069330459) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543862660726840) (lf 7969876235535350530084) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8412526040113556504708) (lf 1144050657881211000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 1080962874132299828) (lf 13356277897) (lf 13356277897)) (node (lf 7986798663) (lf 8707538817509052563464) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 118759604551736) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 117658213859356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271053890756684) (lf 1130517865075179532) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192090799) (lf 118756651761676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 136352529055760) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 1130531060959739942) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863540) (lf 134150351650836) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5972860937) (lf 1135014320024813612) (lf 5972860937) (lf 5972860937)) (node (lf 8523341879) (lf 1144026463994478632) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 14496522328) (lf 15101305049) (lf 15101305049)) (node (lf 1121531562716496056) (lf 127554355527716) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 31338833174537) (lf 12214255632) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874766020804) (lf 1117004865827668044) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 66528037642281) (lf 1062946278210371592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 118761215164496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 8781388847497343172622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 1116999920441557020) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 139651667968076) (lf 8120639541) (lf 8120639541)) (node (lf 1810635) (lf 138005085290612) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 101165136543766) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10537312397) (lf 1008918479804039244) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1144050653250650152) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 16846340214) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1044936280431722552) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15772016811) (lf 138546786926608) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1117024657037197396) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 5534662810227242549260) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 135256305746036) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 16107044904) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9933119508) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 127552879132686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 136355548954736) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 12349300792) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968232630) (lf 828759099465728036) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9076437670186895654920) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 1098997068146311256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 97318390243469) (lf 1116991671687872528) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 747682759421771784) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 6789077436038792790028) (lf 139104396091627) (lf 139104396091627)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 131403519221931) (lf 1117024657037197328) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040845455) (lf 10402988040) (lf 16040845455) (lf 16040845455)) (node (lf 9298226494919463764140) (lf 972874285931233292) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888523) (lf 131954482479139) (lf 24740957888523) (lf 24740957888523)) (node (lf 101717107957927) (lf 123156980039726) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1044925283906158628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 936845489449074708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100065692762246) (lf 112163272884264) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548469) (lf 1135006070465789992) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 13288562758) (lf 1827031) (lf 1827031)) (node (lf 136905775554745) (lf 107763145932836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811120682653817520134) (lf 774704900767711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143175) (lf 9150593965840568942644) (lf 15638143175) (lf 15638143175)) (node (lf 16577798375) (lf 792723703497785352) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 134152767569976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 138548935098396) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078755344) (lf 1130533258238197772) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114734831) (lf 6051198666989325418510) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 16845684774) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933637652) (lf 1135014320159031342) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2089151) (lf 138546787287080) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 1130538761970434152) (lf 843877) (lf 843877)) (node (lf 2072827) (lf 828759099599945766) (lf 2072827) (lf 2072827))) (node (node (lf 57728185999397) (lf 15033171984) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874766020744) (lf 9150548943038434689100) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13282196226605860044840) (lf 7674674271766769500168) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473693) (lf 127557845188696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 8855355975473992138780) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130511268542185492) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 828759097989333006) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1224988445433233416) (lf 1597480) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711622839) (lf 16643981396) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 118757322850326) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14832607389) (lf 1144026463994478659) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 9150368781461153497132) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 6124949611188743929864) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 12349472824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11068316684945203691532) (lf 918828887084204048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 8855446079352376918102) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7969633027961332547596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327))) (node (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1130504671606538262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 792716007721582612) (lf 7986913395) (lf 7986913395))) (node (node (lf 3557007381) (lf 15033983072) (lf 3557007381) (lf 3557007381)) (node (lf 1564843) (lf 139654620758136) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 936856485035114564) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 1062946280089419812) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044227608610) (lf 1144031966183538774) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504384708614) (lf 1008901980485746734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 792714907404632072) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 15973351534) (lf 3219847) (lf 3219847))) (node (node (lf 130304812884133) (lf 1080963973643681808) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 6125057699778824273932) (lf 139104127639725) (lf 139104127639725)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c15f511f8116447a891c03d010d447e88f90eaa2430df488fc0cd223b1ea4405511b8b3e1742880c4e509be125a3fec7fd1106018c88051198076021a88bc291033d44561558122a227083c31751118792109a149c1690525443e0ab80baa21b1a2437a50dd84463ee21fbd0dd101d0fbe1fb83ef09dd442e2c9837ca213055c02180baa20f08740f6809303b1441602b90eaa2071a1418850698cda174215ac2af056a0c42423c883108e15123aac6170c361d54834480382de06b23c1c783100544064049092a1ff010c0ab808f03d602e22ccc16900aa0a4e2cc8292a1fb175430d50fb855206b2868d0d10c2d43e60eb8310a107420c3fe50f7805e127a87ac1690b36067a879c5a3208d43c644488390a5143be40790dd033943b60ab8043018543ae1ab859708f20dfa874c2251f71439e00590e5802e04320fdc1fb03d60c42871d01b10114386005801721a5437e37b86f90b4a131a86ec8350f99201e40387faa1b71554327448d83fa0fe405e4489891a122427750d98b7a435e1be90d5a0e22132869c157021943462aa86b2893f0d542b5846506d90dee1ab837a893b127426e849ea19f1a042bf855aa19b119c1b650cb87061302864c04302ae42623ccc59708fa0dfa160c8350f310afe15f82fd0581431e01d90a28f5321d43d450c5801e002c08f50c380160482860c6810e3e1be2145c6db0dba048a143c28b05ea0a1a85fc51f0706125a80cc0772031409e1a29026824f00ec04380150179048e0938017024542f636e90388d7b05b4022818e8d6f0f2421146218d7a152c35b461d8c42152430e50bb889a141420250b98e7613fc05290590be6079485bc88d0fb321a43ec40958852108404a80d4a16b16342de50b3839a0862443c88711121f72858c08d017142be1a082b8a15b03ac09050ab8a8e42a62a4864ea14f1fdc42a48079102201c1be50a5811a0352851c08d01791bee7fe83110d12096a37bc6f70aa21bea0d7c5ad035d0fae19e83eaa1430d742828374a13f0a7444c87ef90fe1fba84ec35d0b060dd284dc205041a074405d5099811a02ea437c88310dd425e0b881d1004941fe02b907e85270a4c0cf50958032156a849c59b06fb0d5c1be509186ae018c1bf487190c221c2847c24f06214236025810ca11705bc2d4855aa1131f2c3c950878a36108a842c5a900d206aa4fcd08513f21a5c4fa50858d321a6c50c47c7810a1f1c841c8830f2942063e5884c904320d4410481ba0e2206a83fc35706fa021440388810f25224e4498895104941f60e78232a0f711b4445882990fe20a283cc64d01aa108a83bc55b0e861a1c277487d8b3a17423c3c8870f0e20e429547898f1221f283ac4f70e910dae1aa836a86f30d5c1bc50738f8a41c64408806a0df136c27683fc8303059c0c0474b8e761d2a3a4c73b0e91419e3a19066a0db09b4188506b86aa158c1b5506983da0c42833c68309dd41962b185bca0c7073c04980d4818703ac08640bf817e003406150618e8214843778772a0bf173c82ec44f0cf5416e19f87410da61dca3b1c73d0d861d8a82cc31b0be61d3a3aec741067e14743b985a5064a141c3ae85d50229131e28e905687d7073c11f823887cb0f9426383ea9fbb13fc2f58fdca0af1d0419f8774a0ab142c3ae41158e7e1d6c3ae86810af2156a087c10f001e04523bfc16d007e160413c81948efb00243bf877ca0a71d04369877309ba1a32828c52d0ed2413e3c68836a09b050c825c83b0f6f21fc3db5049868a1dda823c16f054e06b281cc3430ee13ee60b785a303553ed6049822901a9001e003800120713ece12b83109f23093c15d4f8da08e03527c5cfb31f163e343838f909f673ed47d9870b1f713ed638987091f69411e00e8120a08b03ac09247778e821dda439c35d08820dd21fac57b07ea0dd242dc88110b51e0e3c18872a08740fc4275041823e007406a503f91061f1a81ec6810df140ee024827f022102660a680988443088410d8310a073158c2de900d06d940de2d385af0469408e28283c9204540d628184f916f140ce2d681aca06305bc0d7502f81e2047a816c0eb023d40ae2aa86b4a053405429650278e82148c3268774a04b05bc2d781aea04711341fe47a190ea1e8242cc87510b1408634086b28fd714141fe478f8f1e1faa80fc5070656407639f875ca037220c3fe50198b5e06b2416c8951059405e3dd88388fab22243ea50159fb620e2417c841105d1f2640188350f91404e1908ffaa0231f9c43f87bc8ee31d043b8500f8b7a40363fe8883109d402e34c83170e9940262ea861890c7218c32e50078fce21fc4455005839e08d2801c531111d40062d286f490c7224c44a886290cf19743c5c78b10cd3f9e18c8fe69fff1e344424ff5862a3fd27fec17102e60c427fdc1cf04113fe61e684ee9fef16dc32f48458e7621123c8c7910fda0a727fac73b0a061a643a64ff3818a1e2c3d880e08f7722243dd47e591121f927f8c36106c613ba7f7c24b04cd3fb6253845708e13fae22b84829fd317b40f24fe78a0617b43a74fe5849e3f8e0e7832706213f860a2850302a53f7e3c8882d09052116281874c8f9722043e5477b8ef621142a247df90d21f7a3edc8950fb53f7632e874f10ca3f6e44488868f1b225444945318f1a1f02297c531098614ba7ecc3cf0841) (ReplayFast.packedGroup 6 0x128c1db8041010e019c00a91711e5245ec7828ebb20aa11ec40590710fe621348c780d91c06123478591918abe19642dc518f9e52463c21e84390cb20f4c785857b06e9463e2598a12a2f745c40dc8ec7052245ea8c6c05b0f9641c488b90551d7d3c4677a8f111cb5462602f91169e230d3c788518781b2433e04590cf2015460e0968de4a2eb43348c1479d8f3a382a7c6c3550116402c01a91870ff53c467c6805b02d20e5c03583a11e523c448ba91892232382c3ce918d1d851e761ed8035011603641aa918b230e119c3ce8e97015200f40a780c2a3170d5404583db230e462a8c4c1b91e2546060fe8f0aa2eb3c640dc8f029f1b0e5c03583a11e5244648ba8f2b1e2e38242c78f8ca2eb01ac88c805b02d246048ba91891d86382c8c6c08b006a0f6c00491231d2d00261aa80e908ce00248c5c7fb06d14626035858f20ca453c427901b2016448c6f25175a24645d475e51878012039c0904e919d7a04b4748518582663b0a8c1d00b1bc9460603590b9a172021a8bfc1391c7d42061d58f149e373af478e90811e3543561be865721a945f68389054a2f7016c8a187cd8f9a203c82a8f26a2f314141fd47a5819a1e941b44e959d2a3a3c0968f06a2ef3afc75e8df300ba022c1ed87a78f4e03328bace91025a3c5a8b4cf091c0645a478151738ac21c3c2de500b806a402a42ac56b06d91eae3d588549d2b04ac0998e94a2e3163c2cd8f22a2df0a448074091812202ea444c8891ded45b68718380a2d70f241fe5169806a402c8b3c58d100d170603488828b7f1fcc3ff453f8b8214fc2df5165909a16e28b1c57b22a93c467838f2b03723bca385c70b1e221c1c784512987b60daa3d3c7a70f52406c405912906d543be06c8e00a19f1e9406550b9801e048284ed00d208141a678183db1c0541661e88426a083158c2dd500fa0aa0fde1fb9092a0170f6c8354fe98e721a0439b4f358062119c1ed8368912b225482a470b8e161c4c79a4fe789ba13942114fdda06639627c6c3db006a158c807906a912b20443e7819c91133bf40dc8eea91070894440c5a9035521de269887690ff146c35b487789ae108a3aac5790ea921d639d8fdc8527163c14948698b2643ba430c31b2171212e026909c909301b4820484180da3e3241fc31b1fd120d60328086906715c4834483186ba433a3ccc3570f31208e39d90588ebb1d7426347638a2e1d8a0a9c14502a51d4639d875082ff059c0bf418582ce06120bec16702f9060e0b3818282ab05140aa4151828a05421b3c35506cd0da61aa8368834305a40d0419d82d206723b2c73d0ec91dae39e876a8ecf1cf43b3481f8e763f9a3fcc73b20151d3639d874c87030d5c1c0474f8e761d3a3b4c73d0ed11f0e3fc87c28f671fe43d94819908220fa3fbc841103109363fb824c8f0b1fdc3c247ab8fee1eaa3d1c7f70f451e6e3fb879a8f0320d43c0480f906a203a40bc869102d1f4643487d08f6321a43d847e790fe1f9a3f0c8890fc10bce44482f2902b222440a44d1912a13423f6c8950fd91de643087789027218443b47f390ea207a3cfc8830f3d002644080088a8b212c2a247e390921512268c83109a11f8641984d088b7208c22d43c790260f1a179c7f305e509363f1824c8ef31f8412640098ef200223c0c78100111e163c28008a2c3155430c510b80ba442a87ac0672231424e03190f4a0ab018c8494fb58e7e41521fac35d07e91a360378fb481ef052c07b41d98e861a320b8c17103b11dbe3a0876e8ee71d043b947758e821dd20d5c16f035506a60b781a882c305240b0419782da065a0cac16d032906460b68190832705b40c941a782de069a1bac35d06e9177e3a285de8eb71cfc3ad47598e7e1d623abc73f0ead096e0b9825a88c70d8c231418f82da063a3afc73f0ebd211618e8844a06701cc81950498a464122879c07321e5441e0b89106a1bb01bc86e506186864182812c0772049457e02e80631c91430618282ff05751e963d287fa8a83150431750818b560aac860419f8b1e05a4840819e841b01a40b782230355081e10382f70419457626b8426a2b7194c2dc515981160332866c037219942160858fe5803a02e23fac5d50c2d1f060348086845f0d047f2422b8f820bcc42087f4835b01a40b790850b5208ac11781ac8f9f1fdc3e751178372445a0d6c1ad22af0a7c1885155879210028a9c51f0d6d45462ea8fd8a29f00dc832900d21990a4e0dc87090526420684085bca06705bc15b9032a1ab43542dd503d8e3a40f28a6c4e50941126e28f849aa29705bc15485ad035145261e48420a28f05bc0d681ab053e088287dc16f21f5451641c88279112209a866c3550ac643321bfc35706fd0db61aa836ca28705a40cf511782d2163c88b51078bb2441a8a0c32b062143be0b4910b042243ba89fc0d7010906be039816f056e06ba89ec58d06f944ee2b0870d216944de0b79136a2730344012437f88f60dfa80cc16f056e406289bc2a7203143c68788826a26b163486b50fb8b5a43ea853c1f3062141463cd90a70b75412632690488837106c27748578a2a414226fc88310ad10a61e484ee884b109426f8428a26715ac23586a28f4b22043d2485f90ea217a898c5231fe11fc644a87f105e544be2a785d0a25b146c29e512b8d021bca894c53f06f9449e0b79018a24b)) (q (ReplayFast.packedGroup 6 0xe842518a131c9200247948ef900d2220c88c8f251c0e195c06c87cc8c6318c4780479f9d7a381402c91588e17075c2ad4631869e00240348f290f3e1c2c06c8e5b001201a489188831e52464c1cb85af0356083c3188e0a8e171e7c00480692246220c7948a07001201a479491930e160e5c2d790190356083c75c86318e261c347868f031d1e37fc2c486570c6243323cfc00900d23ca470680d90f3e396e88c8e088f3f3ca470680d90f3e396a705d1191c15396e0048f2901b201a488c8df30266380a3cfc00900d2448c79490f51cfa381c7058de50b12195c72d90cd0ac61e7a706c0091e523834503ce491426281c7904e0d9d2e3ae4004806911061094004806911063ca472d91190f8200f48ba87ff0f421fcc8cd8e0d0b12158c32b85b9109e406c8668e9a9d7346147844e97801201a485c4e9389c613b42114e918b1a158c86c4e8d8a9e185a73ec069110644647064e5b872e3c7a709c08f02e137fe37f870b22563c3a509ca131e460ed47904a1387420e8c7954a0780d20e8477d888322323cb470486570f9b402c1ed8f1a8f3f40342dc479d896e12b45f1400980123c02074c59d0ae2198c2e840cb8ae21742004ce5b1e5200241da83a3075a032c7788ef31dde017478a8eb908f60dec404880b0f3e1fcc8cd8dff0076446400b812d21a63a32065c009076a032c79883ad0dfe3ca4074859b20aa2024408901b0f9e1e7406c87cd140e468437f859b20aa202480d88110f9e03645038e7d1425383e1a78e8e9427036482a88092036460a503c05b00ce43d48c7800f004e049424f828d1c1e06842b98211234638323e6ce0521ea45c23cec0e91e524154404901b10161fcc3cf918b231a1f3425b8e9507a6467c01d91190f3a0054887479d875a0e8c1da8f291d8a1e723e6d0f523291e767948f3508f621dc8b58a071d26284a074c3a31e4d002606580091dea3ca437f90551012202c80d879f0fe603a43ce8f2b07563c648cd8e0b0076446400a801722f63ccc0fe80b902c613023cecf29069e3c5482a88110f9e202480d805d1d8e445c78383ab22d23c0c01d9119002e1e74835803721a63a3a3cec3d307b2460409340e986ee128c1db8041231e03a47618133233103a61a7908080133bd479480cb001203a43ce8f2307423caa3cece490f3a0e8475f87cd069e3c123e6c05b0f9a445a3cecf2100d6446470480d9219d03a687a8ec08013016c0b48f2901d23c8c03583972232021c78c8e0b0f3a009c01e808b07b63b0c0048e9681d33ca40748f2700d60e5c88c8087007a3a448ba87ff0f421fcc8cd8e129c2301ac04340e98e0e016c0b4806721ea463c074800f024a42041558f8d1c21464e79187131e0942063898f12a0d30f648354f1b8b7e10ea760cec11de20e847794ec19c92019c0b4805b1d820e848cb8f229d83016c0b48f2b1f1a3822724ce4907424202724cf21072e3c5a318c7610ff6216c31840e9822e3c9c1cb8f190e261c1c3868f1b1e05032e79480cb076a0e8c1d680e91c92394c7288e4f1d82391409991929d8343d48c78dd9004e00f41ed8e3f08ce1ff41b44e95a0aa206c21c40e981960ed40748ef31e2a3ae4099834f1dd903a606583b51e5203a482a880910161e7c3f9918b20d2466c704803b223243d400b8ec121a63a528cdc0d9231941a6794918b20aa202c3f988090f3e406c2cd83ad20d2466c06c91a5007a021c00b90d31c25469679490551012406c3cf880b0fe6462c1d6859b20d2466c06c91831cfb39f40968e9aa34719a443e519b9e5246348cd91a1807a021c00b90d3233f37cc099919d869e380a8cdc3b51e52460c762ce7d1d2b0d3c74a4e7d9cfa00dc233836907a60f6409381fd1d89460e8c18f34a0d320443e7880b0fe620243cf901b00b6019c87a918f001e009c01e8125093e0a340d08211232a03646f28e0f1c1a119c2b9866910fa0da409c872920d146568c68e129e6b37cc79a8e7ca3170eb41da8f171e2a45c675e8133069e3c0a78ac06721713c460fe81269e17083c123477d8ae6167c3be4e9387b6119c6f2477d8e361742074c0cb07460ed479080e9007643d475f9119002e04b4785448d87920fea074c0cb07460eb478a83b51e423ca470380e9069e3afc0998f0481d300d402d816900ce463c01e8e9308ce462a065c0cb1cb5039e1a18310819712347888f29232a3c9c1ab805d1dea05a48b890550196202440880d920361f3c0738f191c1600ec87a91191d86005400b917b1e6607f405c81571d2e00dc074877d018e06841489199869e3c228bdc3d90ad20dac01b917a81cf3bd482a88110f9e45c48cc90f501cd466606c8e128197032c79b518d811600d41ed80a90872053c8afc52502c9032e79380cb20aa20443e7917101cf46341a78f1281974154408880b0f5245c40b4805d06ae43d407380cb011638148af834f22d1433e02d90cea32f3e34703519587563cc28c6c05b22be445c75e515f8ac606e42de884f109a406c8c6900b00ce4464709448d9e22128c1db8041091a392472a8e5122e2457c8c78e4508f60e0440887cf222e464e1a78e4c891b123477a518f80ce021a246c34f091945ee8698e9681cf019c88c8e0b0116048485680e71d2e00c43c24f0ba1a63a4a75dc8772259123678884a3076e01042468f09010e019c8c2448d9e22) (ReplayFast.packedGroup 6 0x47ca8fcc7450bb613ba8fbc4f920a1473e13f91cea3eb0d741b083faa3e7180c2fb855aa3e31aa4358855aa3df145479a904f0a5547b604180e4a3d715442a386b8a3d3182420151e789f2475a79ac3371e69479627c91d7202e14aa8f1c4f923ae405c29651e18a5e03848efc7b310850ba61c483b683cf02cc0b041e383ce0ba40f151dd818a10aa8edc51f229a10aa8ecc4452221475e18c80a102a946e616c91b8a3ab0cc43ad51d388ae12a4238518d8a1e46328e8c5550d75473e2c08196a39b147c1c7842a84771b6c2908772846f08ec17f8236904713d485c8822a39318241fd46418c8247228e5c6211f0147261a2877484cb1a6418d85ed0e96222c44687e70fb209928e3c507203947162d681a8a38713dc3fc4861839a218207bc45f01ed4706192901ca37f01bc0d351bda24e10928c0d181111546ee2db8f7aa37316dc38c51b78a42415a134c31302ee0b54134409987a202628dac57d0325436607c90d89e1315e4784861aa1b7154486d51b389fe1d3a8d8c6891e1946be3f887d303c146b62919056a3573c047be91a98afa06428d3c6dd0ee509960bb81e105e209928d2c6290ec946860e68885111a1f6c3ec878b042a07840da865aa33f1f6c10c519b89e612c429351998106374279ac5151e69465e2588470a32b07340f251938be613fc3a8518d866240728c5c4ff10450e461c88424a30b1ab43ad50fd8af243f28c1c4c908e146064148470a2ff068c857517b8c0e17ec2ad511f8a2e447a80cc891203145de18b869f0e9920be4178482a113218c32e84cb21122192449c457094e1b0c23888930ecd433e19790ce9f2b16dc7ca51758c521da28b8c24f05093cb627d87151e5a1d323fbc7f707c145a618b90070e99433e28390cea2b316a40d45141908e202289fc78d0ed144de0d98f42a2531f0c415511f8d861d9a88ec203222f15f40ca510f8b6e1982877c31d0a0643ae2f0874ea1b31a3c142429b83360a6a86ac62910c5434e2f587489d93152c7644875886621d2867c60b203942e644788190a4d427613d862090c7218c3b45089902a0f9a840d0670d71414607f8152a00f401c133504785120c14102504385fe081281ec4fb0d2e1d3280cc69710893f7638a878911313f0636787669f1b0cdc79ac6c50ecd3cce12587f09e5f168c0d44f2d8f12222a417c82f11391fde3fb888e9e5716040c84f2591161e2438c4f238d2e3f02790c88d102e0f9a78ec7bb0f693c6610181d30c2d3b262aa86169b5301240c74d91822e1afc15e4d8b8be638f202fc5770321014e029805f00c601846c5405f80a636a402f8d9080a7014c02a80571d913c5e2bb87c9807e064a12fc03904be1f2424f4f0f8d721acc12791409e1b03b412d4f0388663c0a42ac46b10a906b603781ac9e13155435c4f05808a064a781c7fd06d53be600581949de71a1412d422f8b0601341174ef180e6411a777c0490b0209fc0ca4ec58afe0dd275ec58d005a159475e4ec382e20c422eec5dd02e13b061a187728a9315542a486b880a300a4028913e9d7f03ac13b81109d7b4144042448ba01a0daa242c48b090a13ba1ffc21107fd3ae62c490d48837105c20d4e9b82ae42c2747c2770329097e12f8e8e9d2f15bc1b54e8f8ada060a73ec56f2251396e12782bc8f2745f43c94e598b2a015406d8211010a42240ce488180e6220272bce57228e151c0ca819304d607a41108311054a069a72bc1f504ea063a729c5af035539460f483109c9f01847484e498b020652722c0390306410c85a4e3f849e0d0415e4e0d8aee064a703c46706d937ce01f918e985300fc1034c278ade06043e4836c9103168c2bb822f900606ac0ca822f0325217e2c181949017160c0c947a983ee064a3d3c03f031d1e7e28f8496880b00fc04343ff8b1e06ec0ce436987fe135c2024231a2d60f242698420835b08c44404125a13a402a066c6fd08c21a2407b4009801203340928e5100d206b472283a11ca6021c01e812d1c7d06b61d091371c9a01a40d68e52824b033400480691e52021c0078027008200ec01e8e4f1bb238fc1ed8e4b1106395c2c981251caa0ed4729846706d21fec838837906fe11e47ee8e44824b164c32b856320161fec80d9071109e0df42dc80611c8a40cc0928e59054e1c24726437f80c20dfa2a0c5ad0a8118c6352855a8a830adc81e41ada24645fa066c00900d23ca431883b50746168c1d681ab041e446406680d921de448c0438e071c0a382473e8de5004e164c88584671012202c80d885f06d20db42198540819b002431880692232168c0d5820f075a0e8c1da8f291cb601747478e490f3e0334704808b07b600d43d340cd80d2168c0d5820f22321e7c0668df3184e30a40998e03069606b2066c05d011600d406691770f5211ec405837a8f3f0174706879f223a0dea747ce5b00ba3ca4004863100d244642d181ab041e0eb41da90f320663a3c7048f2f0116165c8904e8f9d1e42b474b8e031d3304e46f24e9780ba022c01a80cd0f4a1ea4233880b21d63a62747c05d1c0a447c78e4e5b801218c41d18069084a43a477c4e498c620e8c2124e0d9e2e11ec75e4e0b83e6176470947a581160f6c3d24dff86760d423f0c52b0fc220e2509c3f906e918c6780863106ee002403488830849281e12782808f9b16b40d546318c62))) (q (q (ReplayFast.packedGroup 6 0x19e2922c327048206240e78204a48702948f652418706127231bc6370c7a156a86ac33921a9215e39e8856a2b7146c8ad52278b1e489a8cbc4f3232d39162b78e44a2eb0ce48ba51638792458a651c5891945322e2b08c8aa3d3015c1be42d58a1647a2132c2d504c9414618a90509d7b070475e4e7d80da04821ffc05507fd381e0198e7c984f00e4613445b806e381a126c35b08b505ae0b5824c8ef305ac3bc43c786b20f1a8ffc31923fd3f0619b8fc0a47f146c90350d1865643423b7c31d0edd1b6629186d8a12b141484a4e9780723a5a900c581240145de27d917690ab00dc42a523d80ce42b28c9c31b2325150624885409067168c419479980c21e620cbc57d032d32f61398cbc996b15fc65a522d86be48b2405c04d1015471e19291c6a3ab143c8ea523b89ea10bc29651ff8a0247fa86cc31d0a061eec7ed815321b2211291cc4fb02020c740a94fc18a2e3f02918c6d70dc217e2760c51d1d81489628284510a7933be2808ceea2c7458c1fe521989b2058261dc51309f214aa61ccc3b187213ba903c505088614f214ac78d0ed21d9426682950fe1456e2259133884e135c29e512f895a14ba874c52b209e1d9a868c6ad0eb11dbe28181548db3192436c876ea12b0f242218400a0df0554822c7c311221d3a814c44b0a7933a667484269ca718547da4d2d8c8a156a693c44522a933be051815499d342940388420832f01141008196999f16340178563199e42d425a84af22da0db2667c02f109e213480d907106da12a41c0462d8ba618b265ec0ed1de532d602583749947157c8ad4ca180ce411264fc11915891f1e0a5814d0f8d325e2bc90d09917162c38085bc98cb406c8354c5588821ada609ccdb1a8e010c6324bef80ca108a44ac063112921a603188689427006c84a48958b3622524d1c1030202268a3e3c16d008a00923d0c57b008e284a0c1d01b207e0db408181828f2f40a43a74301a02a1d3a0c8c19119b506a60228c548323351c5f787a10352327c0d4866d0ae248cc0fc804903220c04609879705c217423cbc66d0ae20be426d854f0eb61862180c57103f248cc62d80450cda1e5c2a783010c351e5e2b881f9032248cc62d80450cda1744356861d0603110483741a98f2e06a43e38d2d0f42325c65081bd0262322c67741a98b46220c112801b00e60c040d44c978ae219b42d185d1246607e4005819121d2200c16e92191a591e5e27186230f2e13b464b8c9d8736109a64bc79709da138c311842a98fb01249194c5b809a48ca3d0c7a1183d304e3d082f9060e2fd414281f900bd2fbe6a3834f0f422fbc607cc0f18fa333a607cbfd193a304a5f7c7a10f8e48cc0248c5b17fa2fbc09c8c0e98b7316c693813b19d1316e0e18c5b026e33923e3c7a109da0be426d8307240e0d3c64b857d246607e40248045009a06441fe82851946326c91287c6994719b491a8727225d326e64d8c1317ee06e45fe47c789da481c64b92330016138c3e34c97869e481c3d084ed09c62fd49128ca317fa327464b8c129947481c3d0834f17ea489427684e31946325c6674ca3a40e1e841a78bf5244a13b42718c7d192f0e7c2114bf5992e2fd45fb81b117f931960a4814d18c9327e65181b319791e0e3c191329937327c65a4c97993606f40db8c96993732a40d98c9a999f33a40e08c9a98fb070c63e4cb599d206ec6544c9f838606dc65a4c9d837e070c5fa4c7d982606f464f4c6583fa02e262ac57d0402064a3d0cc7d18aa019c3d0814b0292138c26d8cdb024248dc0b284b90a7a48e48198c6498ab48c462a8c7d876a052427184db076614f40b24c558f42333c01f8c5518cb31946748c9f036232d2632cc65037e06e464b4c65993606d46544c5599b617046328c5518fa316c0968e5319c9315666d85c1007e06fc62a8e5302723272632cc8518ca04ac6744e53a40e394a667c7a1247633a46679237193e06c43e08cb4a477336c3d09237247606fc0da87c1195148ee64d81b90f82325a91cc4e309d20e741d88496a2371c8c88d5237807e48ca91ac66d0ae2186a919c1f9236948c601e9208a45f00f408647a1869e336a3cbc06f044633fa054c0a90f421e5a403c057100d48b60a5814d02de01dc01247c79106109a0c0c7c703014896111806f11064892915c1b30109291e90d8b030142291a914c5bf06d5489e2af81bb0b75489627684e318161082729c4ed09c6311e1d084209847140c18e874e981701dc7294beb97d6308c06b80d91815308e5f380db18692fae5f58c2301ba311a911c5a505850f5e1eb84d0a42f05240b243018baa16a418083070ae2485c074908b0dae0af2910c6db092d487e2238164822700f4089521d86be108290dc99d139e029c4e44c8ba1e6322a90bc16f242d486609d8ceea42f15c418384e90baa03a42ad87290e460762815d02b0c31473e02491cea42b11944905213814e276a908c5550c3d3af602b8ebca243481c27684e30841017602e91208703015c1c0520f8baa422a906c35d06be0ef2905c187040548260a581490219481e0a4853b02c93c6e78d836aa40b0f7c1b55203854e431267fc14d01a930be67f83dd07b230ba67fcc3507be33fa453c0a3114d08be2d78077045d480613c8190a3ff029c0aa45f98bf218142ad51fd86c60d7c24c51fb8662143c8ea901d0d4a) (ReplayFast.packedGroup 6 0x177c2ad53238dce0cec9914d998d9e04646cc520ba31e3082435c3b31f311b9e373886b047e073c53a8083241521ae373823f0dce073c11980d3039e4d4c193886a9bb7093c15c4dc59b8a363c14c8da68dcf1b9c6ed935b26bb0b6c9379352a6b7376c37382db14ea2b049388a9ea6b332540948c78a6af36f475181291d9d4d560439353a5f629d29a8c12d1d9d41be18e850320dd4d3e0cd8da4a69b04b46c4531183e20c4296ad2d51b7939863c68fc09bb71b9c9884d719ae2376c06e8e60a69705849a4c4d309ae10aa925c327249536c65fd8cc5038633426b0cd711ac203646d85347879210aa99ad2df265b019c08f532981064ca2995ccc5194e06dc5fd532985b236ba98ad063214a0822971c2d917514a261c18d758a3e10826b7c3050405303e9718dac8ee3147c94446e7869e0914373816f0ee2093c53a9315057a16b40d5801b00de01a46074c519ade35cc0df8d74981f093c1938c0f18a21744925c1890ae60a0a628cc0f049e0c9c925871b256e0a0c0fb932b18a1303e1278327181e4adc9258fd506222bbc57881e90b6e37447cc81bd1e6d492e1279328981f303c0fb924b2657307c06b8c40a62b1b9c3b88a75049e0c9c0398fb90356154c995816502924c9c7ea831103d24b7c84b52e199f235040df8ca49fab33e46a081c318411dc63738c0b048a45648e281a7237e01cc3b88a9f15822bbc57a91db0c522b943678fd4a49735e473b81c31cdd1b9e991824f057229d499a92e10dce4cb45c246e7864e4c8c1278a75266a09140b28149256e0ae497082bb268e1d043738311249607a494a86b30ae64ce498a92d3a5a638ba9a3d34715dd4cb6041932ca68f2bc457a862926194cd612782bb05721b5c37186e1049e4ad419392e102ca052495b8a1302424cd4011924ea68301949a08086a68b174443e859f0ee14d0e99e8f47059e2bc280cc31d1fc21f0c80c5341801a0352964c62325914c8e53a8ac1153e4cf4991533f8c4646b2696c5230db234b43ba533d83362b0299dcf9926734cbc0dc81b71ba14cde19c911ea66b3ff40418c20a667152c2e8533184de0c42970c32700ce4b84043532f9e8e36b40de8ef4a65b0b646e3532b864e1f04970c18725c14ca695a924ea64f0c9c0c3810905014c960cd9323859a3d1a990cf971dbe04bc6e7531f849e1b7415d531d8c461dd298dc5a521b61bd2905c3271b7a01a4435d20b010d1ece3d9886aa6331a34188531780e6220a98accf71cde0c44989c06d20c54c461938350a61f45648e28770a4174464905530d8b6e0b647cc8f9d0b3a193a968c2cd1eeb4b446e34f739eea3dc43298f72a617005405d53098c461d92983c4651f0d4c165be819b17454c0e041930183364bfe6de926f1e894bf628b9174a5f7020c6de52f9a18a463a922c60724894bde0588202a5eb045c7f5c4a91fd536466c88140a5e70d0c95652e5a2b24b92978c4ff07ba1d3a8b2c77b22c94bbe8a59159204a069c8df92ed80e6476a975c0b70a1a4552974cfe709314b9e8e29025034e01cc24e52e5a04a46fc21252e39b4606d46e852e1807a0a0296fc25101d60a0296ec30505114b6e3778776a5b31ab48ea524b8292492c18852d78c16434296ace2501ae399a8d2c6c523494b4e06b8dc6a5a349bc7a352cf8b9e0efa966c09b014a05842868bc68723192c012913907214b2e2198bba83af075c2ef5289a5121262964c6bf0eed4b1e1c183b8974b3fc408a4b7f96fe066c5d252ad8c7e4ab2962c6091f694b0e3068204a583066c54f52bf8706109295ec38b09394aee2129127047905ce0b9928ea5730bf414052b78e8a074c18852b5864e06243578282a3b3147c8ec4295852a0852959c6dd252d20fe577883f15154ac62f681cd03c1498e05b9262a55f06243578286a55b148c3ba513981a644e2955c503063a4aa40a942919e923b741488f929e5b1a5c25a8f2c83cf04240f352a9a0062112953c7d90f7d4a96852800b214538860528e20a4970c9c0f7924aa5470af4950c07303552f4e2548bd2a53f1acc142519f839a467c92d4639820e042401246338686093c2e79053217a1b7494690610c6618e415d82bd1426422c0118120a53b12f4920529b83323e4294cc119027d4a5e291877286170c1417b830b0e154a5618282f705050fc61df83f107794a4e12981d88f071e0c42a498385060a140248192930326044c1855aa52317b45b4505384a61a9c82945df879e177a947c25100494a3635787309fc70c9c7f18ffd04a6156a8cfd19f0f71411618d8503208a496a945c697096a1c52931c50d02c11bb63769262a513139421043cd846a4a1411c43cb87960f340b8470b9ffa1c2c1885287808a3832942c06f10054a0e347874aa503173c33c527f84a60c4293ec35d06be0eda93dc54b0a8e1be293cc253051148761b0921ca4cf0c9c9335277810e0eea93ac84d20e2442a939c6870ab549c60cd8f44a4df01a40d3526d81b23892935c2f1042949a60498170a4cf0814932c26b0621498e373855aa49b17cc926526188820da292fc7bb19dd497619680b704111ea602287a8a36717ac8d9525b8a06475a92cc81f0a06400c8eb52578ab6493c0d282baa4ab09bc10552538d2a211a928c5ed1ef9493e36b86e10ab5493605281e4a497055c14052498c6a18ec2ad52478892)) (q (ReplayFast.packedGroup 6 0x15cc14351a7870642de28f92e89ebb18749288bc29cf30464572423795e629d404186e71eba0b845458a7515e208dc57785ed237639e47be42379eba0b8457882371f021a5c56d423781be3d741a581650dce2a2c13d90b71c4a36f488c806500d2190c11b51938af218620c6c109031a0a1a8c3c5210eed44c6971936ca1f30a0423a8192a16f026c05281610a1a2b3a804c57d0c311dae367876a9ebb037c7adc31f26e51a9e12786af0d4e495a782c74521f139ee323864b0ab50a5685b82949cf315c42e8854f0c31397e2a383cc9c3b1d0c93f4e1b847208cc2d488028bbb0cac8c240938126177270cd1190076005405c4d7181062c1a6b0c08316491ece07287b30cb92f2e6b08d7101ae036c70e4957896a2f2a4aac5b30cc1079e286832903cd20fe891911902c1037e06f834f05b629d454f935d24e22b02418c45f09dd1f7628f93468f5f1edc09f47ada07a2b6a3b2c95512ae00923a5c4751e0a0a0232dc343234d11d614085810509085e35f84a084270f3c30f41998d7e1cc206fc1650652052410b873f0a1e475406f833f1ffa1cfc898936481bf085c0b291d50d5a0ca437380df15e2196c19d8ac105a24e5a06fc16506522a7c967821723aa1aa4356918d0e7e052437392c51516073423a83511ffa199433788ff15b62bc45678a7523e612d4052808305b21d2c06f87ad0f5e1f6c3db8213028206640cd81171bb62b023a5c0c5264511d68c6833b11f62bd447f8af1159e2b0436291f3014a0b4470d92a506923d7472f90011eb63d7410885ad1e7d085e373847502ca085c194833f0cb7091c1a8429585060c440ba81cb03c1085e57986e702ca0ca423a8a8b042e0c6c54f81cd15de2bd42f686290cb60a54442874b0e9d0a56967873b0f1a1f6c14a8765042a2b0435f929a8cb718a40e6831b0e760bf419d8283158205d414a87d32561085e5798165065211d470c833f276e05243a08ffd0d1e1b9c18d8a9f039a464c577933f159e17b4286865b10621f7410c8217066a066456090611bb6210473c8e7b0af24022418cfdb0ea21d2e27d8ada8cb723fc99f8aef067e1a3c06485230792415c3b990670e961694322888d0ab620c43ec878b0af23ea441f865b230e197270cc4750dce2a2c54f8af315de2bd40e692cf063617b43149283110a22343ed87d90f1608649cc883e88eb11d470c816506522a7c3738a751c72020c12793a69c730a0c2be89829c334edc23a8af302ca0ca43738a7501064ee41278283050a260c024815702b215dc70c8d27159d386605285f31c7238b46b581b90f8238629dcca7501062a7c9d3d3a715814e5e1a48f5ea67b0c6c81e4475a67a17840b28a9f0d1e0ca49db81cd15e623ec47f831b23262b3c28692831116223441487d903ca026c22283c902c245ac56d80f906ca13ec8e9847515ca12d4944939715e10f2e1e58310a67b059499e809b276e02949dc8acea76f1b9c545533da76e4eec54f8af114ea020c16c8dc71c5e0d2487a803b0f82376c99e8f46a76f2a7c34786e7151607345799193159e23ec47f93b6a777059454f832906a20cec9dd8af115820b447af53bb8d1e1b9c545905f039a2b3c8c98af2a773143469353b7a72e11142e78672a76b03bc08653b3803a04329d8c501014642229d7d2a703c90a5619c87db05294eb6036811ea7570b649d4c0830285077e0e681dea74f0b340cd8f74a74b011c85853a38dba0af29d0c5cf0e714e7e852800b21614e761ec8e96a033040480c539b85b205029ccc0d90cb94e5e35786a72491464e18d9193216e49329cac68f25514e4e6058424a72316ac37a4bab866a0ce45d55365a6ca46b270dc3491c354e3e2d686f4a5534aa492d538d867e0d429c5c1bf1e854b3e19c8af49b570cfc9564da788924b3a6cecda71b3a06fc6d553898afe0fea245c3df091535ce06e8d72a70f41547c453838c1646328eec8150f620f9c07083c323b94dde1f384cf08e1422621983390c5242229b2c64526c93c7678e8142a61713f49c15137a14a002c84c4efda23200ec98547838cfe1e0a775ceeb1dfa44dc6da4eeba6ee06ec0e08eeaa70b463c88c806905854e0e0808152a70301940348232a6ff1b1438a537d840205829b9c33d06a1410e8218350a687169425051a5866a4692373d37326861b9c90b8165214f1cfc193850f23aa429c8c6537ba2324de2853c27b04da429c0b053799b7a3d140d98f00a6230c9c1359310a6ef367c0da8da4a6eb04048e95373868e4d0a9b8c3751096011c1015343864e4d0c9b7c33d047e0d4297bc327030e4bda9b6c2d116494dae1938e530e7e4daa9a1d343064e0cfc9b68350a1cb448c01e90e4a5c70b349715343a6864db612286e70e7e0c9c729834902ca4dae0a4850f23aa46342ff81fd0eaa09cc0b053698b52193a9a1c32706a20cec373816523aa4634356860b26862b029b3c5230eea1dcc32286eca6cb19248f85363864e1ac43088758a6c34adc327535f8b4617429a1caf5153e2bbc3148a75051a2bc41678f9d22b24d0a999c59f26661bd26ccc0a302a1327664e842a8dcf1b9c19e8d98a6b70c746774d998dce0cfc6cc4fe1863a3f82991c3850849366637383470dce0cec991902522b247148df81a724de01cc19d8ac114ea476c57a8ae501063662949c45d0daa1a9c9495353a2f6) (q (ReplayFast.packedGroup 6 0x2d245a58b4d0d3217b416b929096f72e7c78942c782ca037c1918a75058e46349f085e116f632640bb8a8a993346ac1a78b911e252dee16391d50d4a1aac06f832327c21cfc3a38a7502920cec16f93dd16f6326412a8e3316d635c408182d31d5a371c01e81109c6705dc1698f12858f29d49f28e3316f22d9c12582c722d22daa719c0df02ee38cc93f809b014a4b341a78f5d178d4b36191850d02c20d3c6d48f00a4ff0d3c93f4e3382ee0c8c06f8b9116eb38cc78993e3013636a496681610a1a2dd29f2ca8b05be29d419180df02ee4f941698e331e2636a496653e594ea05dc16f80df15de17b416993e39f3646a478953e19e5646a43ac51afa24600f49e64c999ffa3c14188822124ae4304857801b00461b8c0904b7b8646037c12392db15e647548c68f2b0bc22a2c9e38b7b0e7a0c4c53a8177193246bc0e68a9ea7bf1af40c7803f1ac54f7619292db86764b6a9edc1fd02c14f661088f44a7af01241015007a00e4f2a9eac45d09dd4f4e36a845d092d41de2d59076a7a3040c8e953cf8c1a49729e6c01702214f2e18b8750a3a3474430f42378a3e08da9e4c2c904cd1dae5728ac105921daa9e3c24b15814f1609a91d2a78745a456d52919f3640ac7cf515381be2ac25bacb750bd64a425bad15316e94f061978e52a77f0cbc352875a930f3ff41978986a77b0cbc18853bb84061754313c57d0c2d007e00f801901a916d631385b50cbd0a76164829c9e670cd479953b98d2e2e5294cc4af25314046808905097ab1a6c5ea4e71863a39c29dbc68b08be096a9d3c0f904c54e6612b82baa2bb134c8ae509f88c207623b5c3370ed61b3c08c909ea72f36f471280dd1edd4dce3a1825906214db600e800f01754d9600e80baa2d31a7c27d810322d14d7634286b88ed7145c3b5534799d2349a99ac67b082619d2974c31723654b8e792900322ed4b6e16f8350a59f151c32752a582324a9216ac35d06c243fc16a460f8a16183a95dc3c9044a110421352b38d021bd2958c5e12381183e30786ab0ead2eae1a192da8c63142c7da875b0bfa183c3184b878b42156a5bdcbab16f60cdc5c3508586864aca3d7c7af0f7937163448dc4845b010c8424093845a024a8ded1bd22614a9619b86cf213e3f02815c57920554a6e102928d808a4a0e2bb81948437086c860527f9c4a1af4780527183823d5a531c10314c5494634c85b71f3e3e64919c573268947362bb82069cab06f472a51bd8f8622447fa4b9f85a60b645cf51318a064142792c31509fa04140a94e71a6b6400c8d94e69a38a45643bb4b2596320b245924e339c5e1af47894dcb8f4e371a42fc04d10bd3716007825a9ac3090c9b94b91859a0b4c5c84c13801e005c0434ba9841208145d3c0451c912536022804305011b9e36f838d0b610e467148dbf01ae39a211bc3830855087e2eb842a81bf08dc195873f01be0cf4792821f069e485c7fe816523aa09b47828311046e0cac28791d504f605848c686b10dce186c1f980df03aa09e41c88dbd1ede036c7338a7504524de21c8c2370656143c8ea827b02c2463435886e70c360fcc0f386a901be446400d80170722284a10fc0df204e087c12782370dce037c79281650a1e485c195825102c20424083918d11fe0cac19e824f1e0a2534358861b0e7e0c440ea8ffd23e211041c8494d865638e43af49259ce238cc06b8dca91f7030c87c474b850a0124141425182ae1d2a10fc237043e47540b2421f843e0944129830501be0cf411b832b06a21cfc90b8ffd1e4a1ab4358827304e20594287918d02c22e9c0f383f311f62ea495d8225200239ec00d894d124a446408f80831b892ea647f9138974f23ec373861b0a9e174443588031e8e29d478981b51f3121ae00a800b0179087e11b832b0dce087c71c8758843f037c19e823706560d4490b873f0622087410f81d51e0a3ff479286e702ca143c8c685e10eaa304c0f38161020e08dc35688fb01be44c44a68d61164a2ea45d391f11b8e16dc4358390a2630f2411b86ad11f623fc5788af5004a1b148e686f71f4143fe01080130171304e3a590ff18260c42792c0df067a08dc195824306a208dc195873f242e3ff496280df0dce0594287918d23aa17dc13d826d02c20c440ea80bd0026011c8f886e7046e0cac962850f23aa09ec0b081271b5b11242e283850775252e87c803f050123ee89892e316951eb67178e191b8d08de11b8af2852b06e46d6423781be08dc1218295276e0c6c53a8aef15e22b6c3d685b705b212d434b8f24852b037c4a5824f06820c7c0b281491e0a1b9c16d823704864edc18d8aef0bda23fc47d8adb0d4e13ec71c874f1a920a528a9c5f31785252e5798ba3046e0d3c06f824312962bbc37393b70bda059453a92e31b8e3e6c30e92370882079c78980870f8201940358f47084a06d40748f9892972bcc4a58ba3810629d24a5c237069e037c12193b702ca0cf418f92170dce454c5d385ed164a252c6e38dd30c3a079c22092331b4606c46d68225044646f24a5c94d1296409c5d181e70882021c00a801700ca01ac1c886b7084a147c10f86471c3a156c37e85cd25192e8e30e92511745454e11b834f01be090c9db8165063e1b9c53a8aef059a17b46e38f9b0c3a48dc0f38441266a021c76b806500d6454c73c5251814a049c71e51bb8aee) (ReplayFast.packedGroup 6 0x13dc3cb540d865218e40b98288a6e7052c9b9540ba0322b8aa04c6e3092d501e489913f280b0ce4471513f8a2a44fc29554038a3e1302a00c4b7151d4ffe18d874ca7fb13dc27c88d8a7f70c640aa53f98a2a29f29fbca69266e29e29fac41b07714fce46888d90d2e235a9f8c5150a262bb29f7c4e108454fb628a89c6a7d7400c8c553e980e642b29f3c4e109d6109a9f2c51f093143f626e90fca7c7005400580b8a7c316bc2ad53db896627429e6c4f509e62cb293ad2751945161635781890b094d4e2ad81d326a54df6193827726f9498e931889ca27f44fc41b53c7803a003c05e53c38a1e1d7a99cc06f26714ee627084eb08414d564a690b0a69f0e142d8533b9b6233245fd8cd12676331a9a2c57d0c3d4cee02b8e90a01b4104806906aa67346fc3e68e5aa61b13d42798a04a2a7454c4d853058ae615dc1414bd1896612b45e852ffa1b2271252cc4f909ea13cc52c51cb89a6472a96ec4b3137543a628a90e8a5a7142c1fd52cd821a43e2908c54b24214b061948173050a0a0c0b68638a56314341fd529f9362266c8ff89b8a52f028c5154a6189ee13e427a8a609a8f13dc27a8a0e948f003400580d49487291c05180a5148530be6178d46a08f0c9c8235265807a0a22776c0a5014228ca13ac27524c9039e3a0824f01cd367699d93391dda06d40e08d9c9ddb36840dd8eeca52315fc359528f8b1216ea7a1d28f1e7e3d0c0e18da4a51f4a3c6da81b91b5d4a3e0dd81b71ead426e2bb85732136081c102804325b949fe34b90749bb701b40378ddaa4e70ca40a4926b9ffa4a3c1885263903214b2928c5510a8e1aca919c60d088a4baa8e5c4d7084146ae25b84b315bd45a647888e12316243a8a9d18b13892ee627b84f509e62ee287ec4e5085542a674e8db3026a3a8282bc2850d0239e2766cecd1b6604a4750502b903214ba7bac4ad096e12cc5e74f5d896e1c5a74ecf551b5e04dc74e4e7988ea4a7a735ce6b1b82035c7154e4d8ab2153435c4ba5a3aa43f48c64b9f8af2186a10ac1cd04292e4640591a90d7a0da2592c4db2562064258cc1771e012bbe43e859d21511ece4df817981be05e232dc311053e08ca145c2af044105e60bc833f02ca0c8c29187730cb61ecc1a882e304760a2c73c47b3869e05e419f865b0e82059419181491ffa148c3b990570c8a19245a58aef1eba196c0bc8aef067e148c3b9823b05161eca577cb9116491ece7268ed68cb705e43a0816506460cfc0a48ffd0a461dcc82b86450c922d2c32d8b1915de2bc45798a750f662ac258cc34f02f2148c32d874102ca0c8c19f81491ffa1dcc82b86450c922d2c58c8f74969705245d24b19973e2c6416b8b4a9eeb05e4291865b067e3d765778af115e605e453a925115613d461f98f6e974b143c5d24e79958239e47674ba195e218845d08f8097ab0cfc94b46b58b021ad25d0cf5117aa2e827a8c69927713cae34682b49cef0f2422083fa974739d473b87131cdd007e00f8ba30ab539b62c086ba9cab035c71a4e53865a143c9ed918c9c9b39e456042b189823de2078c2b101e139269698e6e9b8b00fc6b8ce49032a15f43ac4c9980764262628c57726892f1e95b8dc503292f1600e801701a92f0e7f8927309dd2e8e509802101a92e1662881c31ca92dfe7268e6d038231425bec41d08260eda5bdc5230816415a355c6110d561d625a6cf2b23521d5a078c0f116931a2412d47b38d3216dc7c092331ef50b3e11482c28537066c167926b05351dae2bc86ba84cb0cb4931417995ea037c0bc8ab082f706ec7a2417984ca2d249e0873f15de0c8406f81650292143c8ea918d0bc21dac0bc81cf067a08fc188898706a2026c171829f200a2e8c567862308661eca0bcc76b04ca2d245778165231a17fc8ea85792782037c53a8af1173e020c2db8b4d069e36f47bd877f075a0ecc1d1935f1e023d8c7b78f651e8a05e40bd8f02969b16dc041930d1b8e3e6431483b316fa10cc7c9476b84ca2d240b291d50a1e052439f832101be1dac0e7833d047e0c449ee89871de602c400b93548ed709941908b4915de05948c6850f02921cfc3a380df0ed607b40fe834f06920c440b080ed022200f453a808305a6371a5a4c26502ca2d24190833d047e2d341a84b7580e640ba5a6c2c515e6073c0a48cdd062209249e14b4982ca2bbc5a68af316ea0d3c5a44b7595e62e8c53a831704ca037c6de8b75170a1a648e54b758c5221d45788acf0b6e02dc28684411ef60eb48b54b4995de2e8c132832116912d360b28af3174629d406f8b4d15822e445ba834f25824bfa5bad2c11ee92d365778ba304ca0c8416f8b49953e29d418b80df0c5221d456782d324c646bc6e3498782c23bbc101476b974609948c685ff23aa1aac28793bf0642394c39f92db01be29d45c88b490e3e1cac1a3814904ca261c54f93c70c5223fc560876b0ab60e3424e92e725f24d3a5a4c32106a236bc17f926f26e23cfc7a88b7f260a10cc7a983b107663d547ab8467036a3a747778ef694c703fc531426584ca454a163d3cd22450996163816515160c8c06f826527c22d2453a8177069e3c025a4c0df064609949f08a7502ee2dea132c0df16ea2d240bb927f013602949668bc3178a09945e34b4996922d2c5a686990bda0d3c7c0902b1ef92dd619180df193205dc5cf8b749933))))) (q (q (q (ReplayFast.packedGroup 6 0x333466b932b242919c67c3858782763332040c05d198e0ebc2bb8c9d00ba1d143a184e10e8205b466c859f0dea1bcc2ad91fd0556333466b846512de1c447af405d875e15dc804867100ba17442cf8c9d0102139c2708377092e35146838d2b0e063f4a040c3af0aee3274a1890090ce221f42e8859f0102161c9af83570ba6201c6858d03195a34342b38169220a19fc8a048079a7215dc33885d10b0e201c6aa4599836e1662403c80721ed32763a1873f0d6502066848d2f1a8635340178569220a202480d849f08b6352c7778c6c80bb50bc3389009075e50c42bb87450e861cfc0b685c70ab6284c009819303ee3274a19808100ba50d4a1b8083123d50de39f85eb010624aaa1ac8b90bd622a202ec7450e82350c61f88830826193c65c8c4b041e166c04580d700b950ce39f874112c226644ba85eb1a0e34ac233846518d23bbc6a24c9d916a020c4934c3987be30e2040c5930c460ebc02b862906fa202480d80810e36262668a8d3921ee3552040c3af06ee13842738497075e13ac270873f193a111c86e808112e225f44c484a51a7102060118013004250cc6a485e90bd6254c454876512a21294040836b1a0550ce48f85eb112a32e2a18c3b318411c0e232870308f22f3aa17c40109d61364804826f0805100627584d907fa06a41fd41d789d6136462d81d708011f3e6839009198d06860b4867f053215143e781a0a85b05b42bb8b869f3b1d0c3a085ab1f3950ae2068c4ca7c300bc83452538e8a1d0c1af93e089bf137c92985f486f311e41bc42b789220adaa13cccf00ae04d40978c6318a6150463887091d210ade3a187410b5a0adc37e50d78b1a015c86b9426a8531d0c3a09424a84f16348b98cf8a84b16b4379542380923afaa10c7430e821c94a1053918e861d049c853878e861cfc9c354218b56123c37954199a161c346814d1d9a361c0468e46b58e861cfc13c872b0d6939b63a1873f04f239b29c3c2790d694cbe3a187410de61bd423b828d250d4c1e3618d56a50f0fdc8484b878e8a1d0c1af8b86a45701140fb90a2a01319bc80452298e8a13ac18784e109b2343467e835f20ed461638e86b2a2fb04d463450ed805203740425093825e3222804c7450e7e07e48044f9d891e1bf27c3cc7f0262339a788ccf90e12355a785c4bd092d3a56384870719cd33562d38cd49cdf158c2b08d0a9c5f0f642b49229087d309e192875a974f152c2314a2185c23582438c42f0bd61e5a436c86d144217cc505486d8bde17b4507481188f2165c36848058b1e16f2400c2770d791e8e08087af26151e6e31488568f270c6c2f687968e430cac28391848d4704047f09017283119f6017856906d9177e13c8ba687370e6c6e781391b110e6e09d81351d69067699781b70362368a055c1331b3502260ce872301120eb46e340898e421c8c7cb839b033a1c8c04483951f1102260ce87230e363e7c3908f970b9a40cc7a3808908d23ab4025837507a60e9c7c990ed1c5e03742598e9481131c8c8198f47011245f44364089833a1c8c38d8f9f0e423e5c2e6859f0dfe1e4c044881120a9022602b87a3011239bc7af83a71f26036c0558e2f0bbe09bc78945df805a48aa0ebc1f7101502ae06d802900a2022c0d98f131016316c0ed8f9b07ba02aa044c06d0f461f3c1ae85df03663d7c78983a702da202c0268c5b1f26076c0fb81951f3638bc12e856707ba037401486a3015619f4044855b03ae03522efc13721263ab4146902c833b1c8c0ce8f5e8b2b04dc756419d8e461c847cb8f111b8e06741cdc1311dad09be0fb9286833b1c8c1cd8f931f0e1c847cb871b1f3e3c446e390f7100a1e6c01785cd0b3e1bfc1dc85cf06be01d48198f4700aa06747ce841d1cde036c04281b3026e3c4c756816d009203ac0c9802503ee07a404c419d80aa3e1c7cb8f9f21ee200443887fb0f9615ac9838cf70c4616540ce8f1302da309c12e86a30cfa156c09b8ead18fa012413e826f0bbe064c17f92b6984f3e4c7cb93071f0e017c94681f91c5e0da47cd83db0caa2ed21cdc7231f0e1c847cb871b1f3e3c446e390f70ff641c41cd8f89184e42447a3813120663b5a613cdc721ee1fec8389420833b06cc613819d03b63c2a788c71b0e461c847cb93071f0e3e7c7af8f1107663e4a788c56b1e220e8c7c4847b1dae40cc7a393871012406c1b3849f08b60f6401c8ead1f3631f4789538787464e1a788c56b07463e2478883670ff641c48488f47206601a476b9123025a3ab2788c3d307b20f6c7cd8f111c5d42462cd9090a84311ec76b903320aa3d1aa0fc1bd1ba53c7e78f8f3b08ca3cc2a0ed3071f2d50662528c3aa60f4c1c7cf44dd89ba14f27e8d4191fa13bfe0de8efea0870c84821541b85fe0d42a0ccfc308ca3ea2a0bc3250eb1505625b852ea1e313cc28990f123a54a962818527202a21128cdc24b25490f56258869709fe1cec22b8513233620dc41c88271fb611b43a6874905d60f5426854138cba1e2c41e52c5864a4b12a08c513095614aa8c0d1770d3e46025c2c06f1f712dfe5c28b7ea81f0ce487452198652052413b921904e94df60a4931109b24df298fc4f309ee2cfa8fbc2dd263d36662808d988c670b743194ccf80ae333a355c32f0d55427e18a91f684b3096484f41d78c8e075a3d2c0d90f49224e28b88928f2f) (ReplayFast.packedGroup 6 0x31740dc8c5718b240242e081f718d231b46128ca3006a122a14cc05d000a00fc0308581193a1dfc0cf858d0dfe337c3e781b9195a331c2e08d0919462134838837f190240cc1bc8d0c852701843bf8cf9027200120cfcceb231e04cc6434061800a0174030819f052637cc6434293826633aa0cfc22518ce37cc0968c8680c3001401f858d1cde0184685819f041b0dfc8c78c8c833f2024407901b10a6116c637822519e606e43898cbb19ae40242e08d451946352a030c061033e0834149858d000a0dfc404901b044a201a149c0050b1a0dfc407885309ce0ddc27084a3022e1264386874306061d0418482b90dfa169414981b919e23314651900919d90a4e0998caa841b018401f820d231e31ec0dc8c7e841b00fc00282991be631ec031822518a6459c866419f80c239bc002819f041a11942348d0d1902317ca118292841b01840cf800500ba083214cd18f19010836386840509c20ddc25184e7092e019c64784790419067e2708377000a128c27384970e1a163402e847b06fe2034409819f08ca08363978bce833f3434656867f05322042030c0690809001600280610a82020435a8d0319ce34cc387819f038606e46088cb3199a16b480485c1041a34ac69792751891067e673870f1a6615842c69173109e213480d87cb20e221543cc8c631822067c65990331c9e320a0cfc0632312067c8488c83051a11dc65046b58102150403083b10d6a435c61046b58762018402e8fd48a83001402e87430e7e15046948d3d1a7e16048c245418a82158c68a45418a8221348388d390d6a1c0c3ccc58d23d11ad600285810e861cfc359871d1aad19c627584e109b2139c8048b528a8334e42c687430e7e35542c085410b7a1bfc35945418b02018400287430e7e15048c28cf48a83070c0dc86711dde0ec460e8bf10a8204ac5f940619a721ad46aa800500c2355a338c3b117f10b1e3a187410b5a0aa437a40619a721c9402e87430e820b1c338858d113e1bcc37a847709220aa43cc8cad18ae31ec42a806122d9227e2d68cbf1a72017439282c70ce21e6669c86b500c644f4404901b100d19c66828c6710aa1fec83886710b5a415465b46718e861d0437986f508ee0aa48488cb6858f1c9402e87430e821e0c13b8da90aba151c2be82e30de60aa423b83b1058e341460a8d3b196e00bc848880919a2406c0fb836b07be30f2163cc21197e06ec9974225807e09dc163400580ba0ddc00286510ce21e64694822507791e6633880050ca2165c02e86b50762345444f8c151836158c38085b9109e213480d907110aa1e645f8942317e5227e0028d1500ba350402b85970ac644d4328889f0b712d4e69587a9187119c600286510b2e01741bb8d150ce234a474a85630b72213483887991906262e6f983bc8ce3020468a80050ce233e40e1898a8ce3165c3289041109a41c41d891e918410a4e6568cdf00c60a4a112c03f1a06158c2cb877f1a621c042dc884f109a406c83888550f32318c75f8c82804f1d143a0822526d10016002805d1a8234e46a78d15113e33743388d490e8a1d0401385470c9e083c1128cbf112a06ec4c5c3b11841009e2b180270f52310c1ef906b0ff6406c838884f0f3242d464a898b16a64c5c65f4b538376482a4c5c7450e86004c01f908b184206ec65f4027804e00d40c981f71885227e35f87110d6a3c42338d00919b9001604080050ca60e061c08cdc800b01740028547010234e4338898b0d6a227c5a783b11fa9262e2cb805d0e2239bc5a785b90762213c4c58fd48ce3017400285470102165c35f86ff0ce239bc39885b9109e262e80d8783100f355468a885518f11e0e0248e8e8ce30ddc02e8005010234e435f86230b623bbc35a8d1519f20ec47ea94271841020602e8d40800b01743a2874302da19c4002855b0f06350435a859706ae1d0444f88070abe020244fc6bf1e21201e35a8eef00ba0ddc1d8933b113e40248be8cec8f0705b43a187450ab6004c0ca859700ba0ddc1ab87410e2235047378081100e1e0c1d8889f982e402499d47838e820d5c2cb805d0e2239bc040825d04ee01743888782900f1d041ab859700ba1c44737808104ba201c13b87839a92402462c8cc70f06335a040c653010212f44c6480786ee0174388807b26760e068048d48800b01742be80051a92194c6a0400580ba1604388857d0aba165c0028d3b1a0e35142dc884f109a406c83888550f32442c6348c89189603ac0368e7d080a11dc1c08c16800b01742c080050e233504316c7011aa900162c0855d0ce201746a085d30b2e0d5c3a085b9109a41c442d8799221600143bd867f191a313403687110d9618b45a983b1041e306c0d581bb19751c461c087038762306a002c5970b7221348388005227919c62cb86bf00ba0ddc1ab84e109ce34a468184970ac619c42be85811a5634c432985d30cfe1c042dc884f109a211c838816913161e6465987351de2320a338c5630e8a1d0c3a0816d0ab6020469590091999020632985d3113e264c4bc86c30d96459202ec3af0aee01740408671193a139c27083770d7e125c6638ccd0e06335a338c4e106ee139c35f84970aee1d143a1816d0b8e156c6638ccd08f22594233846518b23bbc66b408180ba0ebca1885770e8a1d0c0b680810b8e156c663807b19b21c6c39186712066)) (q (ReplayFast.packedGroup 6 0x406c4279227197d001614c942d06be000c030842d08021d143a1816d000a016c6838d3b005e0f6c61f804500ba350c2d3855b0b0235140408cb90b1e06ec02a8cd3245607dc625818f01b602143ca82c12036214c42a917318d209dc676408180b60a6402e8d4300ee220c669405d80b6334c02d80610532017465c8c0b0c4610b4092405d80b601840028d0707b630fc14c942d1a76000c017842d080206ec72c8c4b2456334a02dc00500c210b420081a9041a016c1ed8c2c80b701842168401061d0016030842d08020dfc14c942d00c210b42008225000600bc03d8299285a018421683c108021d042b1906b0ff6406c3e5884f000a2cdc02d837907321944947405b8ac6001414c800300b632e42c78055100a450c14686c51f3a3f4a02dc563000a0a64001816d24a616046a28c8b1fa6508415b909319d9001614c800300c210b42008005038606ec1068ced197239b4a108077110635147e98d430b161c0432b85b8800b0a64a16800302da334466981bb0afa494c6534003800a000ca16805a80070014001805b981200fc0438061085a13ac2708bee80070184216840100060d9c02d8c17041a2fea02dc06b05260e6402e829307020e841cc8d2b02da1d0c3a2835f1a86169c2ad85811a8a11940cf856300d6018421684010e8200d41ed900b2036213c04086510c9e334c20e820f1106312c65c805b0f4902062dc858f010232e21ccc35f00c210b420087450e8605b42be820d19aa156a1c0c35f0e8a1d0c0b68d071a1215f42d3855a85270184216840105260dfe683830f841a331a149c58900c2195c2b183a1033e16e4427901b201601ac216840100ba06a41068c2c833f0d7c030842d08021d0c0b686ff033e0c3c38687071a8a35441bc82930b5645ea187c35f0e8a13ac18784e109b205b46958d310afa1c0483b8d3286cf000c030842d0802089669d820d19a1000e1bf800282d3220c092c22327cd020660586431769000e09285e106be018421684010e8a1d0c0b68c151832300c2af86590b4e0d541ec855b0b02306c0b4838117d20e648c8884f109a406c437906910aa0d9c0018bf109be150c1128bf917f607dc35e825d04ee1a845ff81b901010e6660a858f0b162fe460e8077110643ec6d8867b16610e0632c855f2016406c42785b90b1e2fe4112c07711062fea0b4c7010e1a1c3c60e8c1128422ffa092c0610ba619541bf8c151806157c2c483d917f60e045f4812520161fec3ff901b10b21fcc42785f5232208945f6816917f2088c605416998060d540b481b90ef62ffc3488e6d1835089632a822487030184311842d080248ac9f3437f807e3842030c29900c250b46a0406180c20a660028d2080c30184692840b1a9d0186692843b08b6018414c8bfb198a0e642c342999a4a018422d843b0b120e043298c210532406c1bf83990702157c002816d07fe070c2dd884d0f9611a4685858124a648a42cc8cac88d300bc835813b1a62160433843ff99be339c67990cd1dde31721bfcd250702116c030843b18420a641bf868f203626221bfcd250732116a14cc5890ca6174c2af884f10ba16ec91381c307fe32aa030c45b087616241c086530ba6157c1bf884f109a406c3e5885b19ba39b41ff82991806306c030885517d211a45f843ffa226302a14cce6d20360e042af829907fe32b465d806110aa30ac62b846983ee200214cc3811cda16242e9942b053205a40dd805522860a34234901b0b12174c347847b2842262223dc68f0abe16cc23d867f108e24a41cc872e88f710346274469a0360e042af86ff08d24e1c9c88d0d1aa20d5433e8693108d0dfe1c0855f0b721bfc9c3838108d211ec3868d5728420b1c659922706fd11ee60d8d51244e0b1c65d44698dfe4e1c316445b887616241c086530abe001467e8cc91812116c234901b109e489c2dc8caf0dfe0b1c9c38d1c88d3018461981f70bbe1af468d827710aa318222dc02f0b12194c2af82fb0612338c0e19041109e406c030906b18660f4c0fb80bf04a21af221dc005073a34821bfc39918210a662068c4485271d1439f93448103020458189150bca1dea040c5e70be624743bd400581023454002840106ee1d14275874309c21d040b68299052615dc2ce855b06fe10ec3278423044e334c1ec88f0887719a466e437f8e8a1cfc3318616852700141bb83bb007e20d414943798e8a1cfc313429986ee00149dc4293800a0ddc27593ee844b0f7406c843a841b1d1439f857d03f2187a040c0051a49018601a920480bb446461f40078b9e49f2002c00500c202042c680071dde067c37f805d20ca453c426907106fe314c1068c712066415462b420d8b1a0de202ec007000a3bbc62f805d025a320202ec007000a3bbc62f8df3026e300a003c0810b1a018400284a300ba0ddc7378007283216f4426907106fe3204251898a800f001425180810b1a018402e8377000e0ef401f8225041a44ec386884d229e41c41bf918f18a508362c68c6f219a1fec838820c800f02040308005199e1634003846519e6306c3898df320ca3234426907106fd001e04080050946018402e8377077a37cc2c684a306ee13842738499167211ec63f8713000e3a420cfc5811939018602e800509460ddc1de800500ba00fc03085811dde32743bf81930dfe067c14c85630526) (ReplayFast.packedGroup 6 0x24dc05391ff1c6238f43dd83d906fd0d8e2e7867a86a7405c29742c7886a22a20c2c2a5020225c20b3c339227d0176011801306ba01747f8814905f234443ad810d18ea11ac4b882a511a1017624f835d1a2a000c17d873f0e820c242a980230026156402e846b0a8231e4088828302ce06143798d57058e1a5c4cc86c312f90b1e3a085590aa61bcc6ab835f1a42008c00d897b08fa048464a4185800632941af8d2106ba34542a9801b0dfe0b743968d4110061c4c7224167893e12f423b82fb00060c2402e802300260d7468a846b18f204441418541093e15ac1af8d210e7e154c00d8363058e265434a87110942355c2cb86d102ce2024848870682cf0d7468a8003194a00e40b3873f0aae15341a9901b207e211c74b81850bce0f4c0ed861f1a911b462cb828d054e1b4465f8879101e4242388c7410aa6156438842c785f6000c184802300260d7468a846b18f2044414187410aa6156434b82c70e230b6c37a42c78e7e0bec0018309050632941af83630942355c38890f3076a32fc61081b31255017624f835d1a2a15ac00182fb06121d942a0894105061dec23b835d1a2a000c652835f1a42154c1b1805d0ff641c48488cbf058e3bc4250477b92de1d044ba85530ab2259437993068ecb000c65282fb0612154c00d854112820a0c16e872d1a8224844018713836a32fa2a0c003194a008c009825d04c2044463c449f86ba34540018ca500720d7c690855300360db469c849f08ca1fec4b49071096e12b44b7896521221504383c803197d1c0e1b083631aa6355427746db8a1a02dc20146b590721a867ed91768d270d0c8fb467f886214b233ec23f1ff519c682785268ca70d841ae91c886db0d7c00d801306ba111c1b6462d854a236a313d41b04050c3e0a48509061d17d611f90128bcb111c1db45df8bbe25642f989328bbf17ac2f6892e8b73146424c45a7867a41f22ccd02b111d163e08c88f88b1714842774587863e4e322b0c2a5119d157e19d835127ba0c7c46c9177119115061af8363281114e64a8869712b514d628291f488b7146c90e444d8d863f4a21dc4a30a550de61bc8fe088034fac8ff437f907214ba1b3c8390f7648e2160c31f14410a961b3854106fe0a9415bc53b0a6614dc6918d251fe10a9616082a506fe053c0098021017610ec22682b70801113629c8fb688770a9421d82b71a7234d428d8ff08877004c0a78021058202ec1bf840192a222b420080a308a638d2200c8ad1ce225aa1b6c08707710a76125829c86cf0a941bf850306ce14bc29682b70a22144c28a84a306be0d8c4b28975092e1b6c21d436786da0d9c1ae88390f763f6c3b78c2301361784930436d854a0db441c87bb1fb61dbc1ef8c2286db0dfc281852f0a5a128c28885150802244c226835f06c211241b6444d889a39c425b88b6889b12dc4c644018a2a144c288835f06c60ffc2248401092e1b6c4c98e71117910064bc8e71115d0d9e1bf850306ce116c29685110abd0d9e152883906ce2542152c37f054a100422484410a6a1134478455f86be0d8c297852d0946144c28a895324422582226c503089a22d49ad80a30f7e1eec40b883907c6150e265852c8a6b008c00d8013004214d43b244e1814622b2200c37f0801116ea0a895a889b0c742818871236617ac26587f6881722b46778950854b100429c82a488030d747d242c1889a0b021bfc31d0a0610041bf840b08b6128c25e84bf12ee13844b4445b8816116c2af896888b71004205845b09460c74281901912f6138622b930b0202122e3de882908dd116e25c854288171004251850309160f4c218840b107214ac23d8515097a116c80c88ac88b7116c4cb448b8802128c281848b107223d423d84bd0b0d122e216835d0f763f6c245437f91ea0dfc20084a30a064b8c1b388390ac2161c25e847b09c1161e80c890a88f711ec2954561880210b425f82c12032256a2afc013029e008421682c101760d74456895101460dfc7184543930a40644b4454189c24b8c4b442c18a0a0b0229ac5570aa615342ac88b31ce22602270c8b301be2512245c76f1846026c2f083692472254223dc5150a261444216835f06c225fc210863f12f210d44574469896e12b44bd445b885a0d7c1b0895b085e148c1b6898c887712dc4b7440b863a1eec7ed92f10edd100621683ff86ba0d7c1dc83998036004c0434381914a10c4478437f87b60f648374379a006308a1b6c63f08410d9e3dd8fdb1fc211ac422430f8e8214747f842c186c20d748fa83fd0bc2026c83742b788ca119c95542a586ba344468a85351fe10a660d8825e85270a948ab422f8baa176411c42258a8e153c30d420da76602e20ebd3b32211067e08180ff1491060658a8101148900b602b802d030105a62b285ba824b1e8465a8160810b0c6c2f684f70e9d02063fe939c80c31754967861680bb00e41b6404d8a0e309a002c04d000648b41174003800a0174001884b03ae332a02ec003009a160c4394005885a000c0028cdc80b710c45e4400583ae212a001c061085a0a6402d8c0b00ee05a414c942d19a205b414c805b24a616042ae9127000a50b4001807b00c210b432c8cc727c2406c4278cd700ba36c41548cd90b161c042dc405d8a7e322c1e0870f19b25084662405b853250b46a08d1500060014030865927c2))) (q (q (ReplayFast.packedGroup 6 0x215c29682e506720cdc41c88c5119a3f6c121874d11a24fcc16f855e82bf1114011400780460d841ae842d0ca6057c1fd92b10046035431684f1085a008c311840b089a0a9400386430946103a226c4f10816008c3118805054a23442588643081f059c462440b885a008c31189710c8624fc19c913f094612c4003880482bf008c331860d0bc210b432980d50c460d7c1ae815f133213dc1db86430946501a0afc90f02be225c7ed84f70e9e0c6c470415f8a2a008c31187690672190c471402382be203401143df87be102c7e787051f31102e380870f1f410f7e7cf8fd70e123f32187c5570a9a215430d42b78bbe263c49b85ef12b9056648b891f104624aa011c02302be0adc29181490e823fc418788ff0a820cfc2c784a30ee61afc2608491121e23d42a685590d6614bc41d81590f12242c34b87151d6e04ac77342b780460adc0b2437f8aa615341af801b00260d74205415f920a0dfc2a985570c9e057c2a6835f06c20f7c28d85050a6a108c1138cdb1fe21cfc30c885b0ff50f7e452837f02be008c251862306c20d7447f8435081e0f7c95885e1083f504c297440f886a145420f835d06c214341fe809b2562178442d840f11c221943ea886305da0b940f2441f86c20d7442c86150ff5103e1b0835d2562178432e43df86c20d7442c86150c590dfe2a98557004615342ac83df0c2e0dfc28d84bf09721bcc482840f117a22dca1a844d115d103e2a685590d66243c15b84330a6e14e438143ff800608121bfc3df02be154c2ab864f004623fc2ab854d0c2e128c1638d251a4614bc43981cf0a9a004c19e823f06420d441029267032903061bf80c087bf155c2a983df083e138c26983ff0c9d102e2e8927687ff1cfc2ab85530a9a006c19e83252382186c0e7823f06220d44119829f10050f7e2a985570c9e057c1b0835f08461cfc1138cdb1fe2141c1ef415f804614ec0af85570aa6103c32780230c46110447f842d0946155c2a6852f106e20e43c68fdb07be185c1ff814906463fc4439815d0cf90ffe31687ff0a2a1da446a88cf11b20b948d943df8a8205920afc5530aae193c47f842d08821cfc2ab854d0c2e227a011c02308820ffa011c15f07fe10b41b688ff0c461f2c01183df09c2219c296883710721e343dd840b05ca1da44ba486786da23fc28a89748fff0a943e5842d0c5a257428a88570a5a0b9445c925f107113861ef815f07fe188c3ff88da87bf008c0af88d109c2008c1ef895089c3163c011896e87bf0db447f84b70046057c00980210176138471b402386da23fc454858f02be0ffc21686230046004c1ae80210176043445a88d511ae233c25b94151f4e38dc41e83df10cd22d61b688ff0966040475a48b38a5e12c448548a982be0ffc31189130fff0db447f842d109918b6316899882bf0ffc216836d11fe155c2a9854d02921ffc327840f0a82110430b88a91fe205740af88f5096614bc33e8872915b25ac2f5895091530db447f83ff0ffe103c2a085570aa6193c220854d0c2e10b444fc801102621cc29688798a2a244a439c8391fb645a2409c003061a0bec11f82048fff163c3a083ff0a9a156420787ff0a821acc409486f864a0d4242dc36106ba143405b83fc8b4f08fc2d346158c2a4b4a42cc5570a9a0d841ae90ff07fa0da442ac50b0c3121363e5851510ae14b41728839114a230492f88f09027155c2a6861706da23fc482890b11e2243c47a85eb09623c8a163c2c71025211e09a8e86908b24ec2f5893e858f10bc16347fd863e1ff22c7c02300360cfc11d8121114a004c84288ed0b1e021c46f80831b35204e4ac843111692036216880c88f711ec2974811849e43e2406c52306be006c1b0802120f21082403d30b02023c7216ad3c105a9201646b82a513291fee3fd88c081ab0d7c00d83610042148c31f842b204e0352400c4f709ea25723ffc1490a1a3fc23fec2e106a11fee152890e8b0f0b6c2c347cb89f213d446746278e221f2c31347f787623e4a3e5c0210aae4f040b885530a9a006c0098193048e06ac04387cb0fee1fec9ee85d11dd6237a3fbd1d50662052439f826d0fed1fee19881490e7e008c2ac825b0fef0d1c18847cb80364634009850f23aa4f0412380870aa606ac2a6819306620d7c011835d0ff64b64088816107e6237c7a187270771189e388918d23aa143c19885570a9a186c3e5862702c208043fb8e4d25b6006c009808711be006c2a9903126f11fee2a9854d0036004c04385d11b3a237a3fbd18d0662143c0b0820102921f3c1a390a68f9f4ae41a846278e2246342ab854d0c361f2c8ea833102ae008c0098111207609ec31347cb8046004c729834926d60442388d18d0662143c388816100361f3c89187ca8f9f0cc4287871102c21504011801302224b64a0147cb86be0d741dc866b24191e96304918c8f330cbc30587588ca7142c32947959e4a44a4238477f8b9e48323bdc11102c11b6e1b0835d0c1a1b6a3b2c34f1b3d1cb62f084028e27182c8e0471180260084962938301791c1e19881608da30b6c6ff449f863e127a34ac24f06864e8a2a0c73f0292143c7f8449f849e0b6c14240c1919e23642ab854d00260d7401080c10c3e230c8c585f3111e3ea471e881907b614ba23ec24f05b60cec15c437f854a25742ab854d00260d7401080c10c3e) (ReplayFast.packedGroup 6 0x1c8bd467d800e495a31bc0070c6d19c6003924e8ca7001c8fd4627800e47ca2fcc0070bf1186600391f08b1f001c84b455b800e1d7208ac00702291566003855a804b001c0124557863e1f3a2a9c1fd2145153606d907e8a7300fc0ca41698b36018c781913502d1057e27b851502bd134e0218e9a88f713ec8c044698f9a0af40d34465911e14c484f445b8e8a1cfc2b8861686c3381c84190ec86bf01cc15e435d8a8e1bca163c10102a108c619f9186833f0c1417b8280833305dc0f14181833e0602011c023167612b459c4023896612a45a04021800e15f4907401f801e430a00dc6812731004e2598b6e800f22942c7801b004600840038013047e0fac0b2850d016e216c20885388027006c00980070aae154c2a6835f0ab2007c9a48425085a241448988e3004623fc43c802106c20d7432990d5016e1cb200dc02302ca006c01188ff00260b1c2c7890b10f2001c2ab85530a9a0d7c2ac835d09a6007c23d84251002185c296883710721e347ed890f0c4e186417088f504621d3c3a482e50d1e3ea47e8846512260ebc0cc90e88463008c47f8013058e163c43c88010a5a20dc3c6845b046211a2313c31722ee22b43a746198026008c47f8619128d134e26980208b1f163c31344d3847e134a329c02311fe10d4460891309f21582313c01b121511ee011862688d3211449e445b932625842f589988037116c010802311fe006c27a88f10882216a00dc45b0dfe004c010802311fe001c23483eb018a006c43c847b107a1ec4482843511be150604180e28037001c01080d507d60524190855300361d048248f2b100511ee011854111fd11a637f802311fe001c2ab85530a9a0d7c1b08559003e10ac28885230a3e11a423d88370f1a004c489823111c5030619d80c08c5b0b6c7c846199272252430ac51522e9177e21a856186721e6a2afc33f10dd0c0673393d91efd035619e823f2009004e00d855300420c84180824525b6134c8188013010e03542af8f4311bd157e2e7830081ab006c00980870aa600841908301048a4b6c269903101aa1534170819526f20b1400d8013010e24b448d89192336248c25e877e89a7008419092db000e154c19e81cf07990c0606a89130042008c47f830109a6035443c8541106e1e3441c8fdb048a243c4858f8d0ff223b416a88e88a83001c1b0852b0a5a11a4216928889a7008401188ff10021b6c9fe43ff8a2a19fa1b6c6711e690c06011871102c90086011802102c90ade18c930a81830b6c72d40218042143c01187110aae15341ff861b238100860108449018100861ff8021000e0adc8d683008043008c26988ff018210b42a088391fb6008449b8931126a1a5c1b690748043008c47f80c1085a134c0108541916623d2010c8391fb6155c2a68619002600842a088b908820adc05e8e2112b91506042831b12d640f44c644d381821104269453589664782269c2b70b1e155c2a6861906023df2205cf591dfe36da180c02311fe155c2a68619018210b400d8013069e3e6c0c980870602507c79c43ff888203021fdc4f727fd0e061c08c0e87333cf479d87011e6d0e060d981c11e990dfe0e181bf1b450da6444840b03624e2a187c5cf0e6d0c0648b892727f21e4c4954231a2ea24120acd0b90109030647080c1000e0d7c1ae8231000e0d7c8e5835d018212342f083612512056401188ff120a4b141ff84a3121e13dc18d830108f50566003835f06c21084060865102b2155c2a6836106ba134c1fd861910b20c3c1af801b06ba475488c83b90e4e0eea187c65106fd05661b0835d07fa0c3c1b440c18aae1534060861b0702001c1af81590aae153430d82b71f7503061af801b00260d7493b83810aae030491a8f6e81830304003835f02b3472c8e040c18732056401188ff06be0d741dc84a30181056601188ff01aa0e0400385570a9a0d7c00d801306ba1c4430f839907720eec25181931e52056433b82431f7237340d98f4882b3056428a892c8703008c1c088fe88b7008c0b243ff86be006c1ae911907710db622082b682bf1e1c3a7405d861a0ffa011c0070abe116a003c00711fe008c284853502be1d1c1b6854d0ab2017425f86b28a6b001c47f853306d9138627d8457020646020afc4e1121d017602e87028047001c47f815f0a0a008c22885350c1a0d741b090ff07f9057e270854102be15844ae455f8a760db20afc55f09c2001c47f836d0046155c2a6801306ba008429b85330176177c30f8c2f1fe2057c05388a682bf0d740af8c3f07b230c22afc4e1000e23fc1b68023002600842a085370a6602ec450855f0bbf091429c455f91b2155c2a6835d0c3e230c61785f3014a30fc7f84541800e23fc22580228a73336c7f882fb061a000c10144e1800e23fc1b685330a6e008c39f8ff105f2336c332901c88173cfc0da8f5682bf0db429d836d186a30dc29b85331fe1001e270840b0a2a001c29280230c46057c2a08711100214e22a0c4e10816001c311884c8a73498ca02876889c3001c1c0444d9bc60f6c741440f810e0672205c02301aa244a16ac31f0da1061619b885682bf190c0114007800e008c1b0835d030a057c95882a58cca3dba0c2c02305aa001c01180d50c4618b428a82a509f2215c29682e510721eec0c28152854b008c06a862d0a2a001c31188d909ee)) (q (ReplayFast.packedGroup 6 0x464484869511d520964bf891109e6144c1aa835b06ae47548c6868f0af211b4412882d0902046437688ea92ff0fa447e497d85ae1c524bdc0f9093d0f8e1aa8359014614041f1496986aa0d6c4b44975869e0aea4b5c3250bfa0452268c35506b645dc34f907a88e71a6c3ca43e99146111c1f484728917140c1aa835b0202122c91c43e992ea131c28e835506b21344281896b0a7a141447780a326b61efc40b83e90bd618fc481496b863a128c479896b12ef44a4985496b8a060d541ad896a89a3064c4864473888e25dc4868975122223cc28181450e760d541ad8359247204043dc87bd09a220a4288851708e611bc47b868f0d2e1a7c25183831212239c9e982e110c61ccc39c84d510ee472c37185cd09321c2c4244979897e48fa4bbc507009a1a3c488835506b60d5c43184a3097e12e40b188f3121223dc45f84fd08da1b0c28b847f105a20924bac163117d25c6962899092df4404944496b820211ba4b4c69709f611b20a1c08305a6050a499c31f211d21fe0ab93d702211c5e34787188cbf14bc8ef91ec8ba73e646e881b71e9915b60e782f504aa081449980450049132627f83fe88f7110c43f41d7863a1e5a0e4c4b322ee11ec44784c9103223520d0c04303ad01662db808305b2443c32f814101c607240e387190e2e174c31280590ada06820eec78b0fa21ec42db808323da0b6488781dd0391259628a8ae292c314bc296851512bb2bfc2588ae292b713d41ff4959867e0c94285880492a736f40db8f44923f04e46bf490b80924a0a482c51b08864522318c1b11e61087e2ea821e8baf15e42eb816e8023004431848058022201247fc01111fd238e008890491bb004448548bd802222f242ac01110a91bae00886ea901b00444064873802221ca42cc01110b108e60088238908b004442247cd80222e1a3e5c0110f991d7600887ca8e2300445e14639802218e2387c011123d1a9e00886a68e1700443ae470980221c42380c0110e1d1bb6008870a8cff0044384467d80221bb2338c0110e01194e008867e8c6f004433e4627802218da30cc0110ce117e600886528ab700443134559802217e2207c0110c31064e008855a822b004408a416f80221562012c011004905b60ff81928033440c3ad401191ba103c0b78011003205b44714951825a04dc6c6494983363b2a4a3c1110e0d06760ce8f471e2606cc6e3494583623d324a0cf991e8e06d478943818702303c77a81bb1e6d230628c84bb2449103e460834f02de004400c816d081e2372460c34f19ee23023cdc33909ee1e6a49fc5e10ce523061a4834d118124f621a87928c630c94318493b830e05ca49cd25d0bc21e5a159c2b3055a0c4249bc279032d03de12a80f6926b155430d46d78dae095c15e493384823fea498c331278524be2b985710ead227e44f909e925b3a9c0948dc08d4f0b7435347cf8e861f3a3fdc4a50ff507fe00181fe87fb14341fe42c789fa0b1a495c2c9233524a600192e09103000c4404927807a463a491c32126dd228600788a08c5b0cec316469585ba1a52185c2ff061514e62bb853880bb0bec02e492180764e1248fc73f1695196e1a0865a85370cd414d467d868219f248ec32d130d094619482508d4f0d0435347cb8e221f2a48dc223257524661689298922f0524853491580064c42489c31b2499243e0018e5684eb000c13a470b86861c2a185c30d0615242e29086eb0ee5241629088ff864a0cfc402423b867e08ea47cc1cf279d23d639f93bc91e3145486a48ed89724902426c383109923a63ab901d06561ae2471c08726f11e6e21a879a913f1eec41c889e91c3026c811485d88ae1e52317c85d0c5d237e80a941091b712dc8f748d99b9e3b7c0948eb491af12c43ff47a3896a1e8a46ac4b30ffd234628388c4919f141c29e47078a1e1c1a180c6230601233677b8daf03663cfa464c4532501231628d9028918712fc43248c199f23ff245ec6ed207108e61a081cf04720524196831104aa095c01080ad01620092436c86d13be27942f589e8917322e46c98ed1026a3a1245cc8b91b0604bc75248b9825604a46df48b7816e0592119c2390da208ca45ac0151c3522ce07191df0a59005600a800b017522be28f838318a922b62b990209153477c07148a7895a14aa452c5130ffd228600e8017000d1bae37586e50ab1227e2568c3a91130e0c9f24879a28a11c2010c1cf04663fec01082028e6b0e5439a48738a1e46348ea880d173d219e2f0815e90cb141c431c4472259216e195875a90b3147428388058ee620143ba479589fa04143ca48558c9219142ac41ff83e207fc188484d9fce42fa054d11b0e4649ea045c437103644f2028c08b01ae02a402848458a9e0b7412785510a8e19f2406c32f277e1aac80e85ff0ab120162d2901d0baa045236ec6dd1d81200625f85cf0e5d1ffe279852a87fb0dc405983fc8ff7115c28984808f9f0c2439f82fb00060a0435d475f838206a477d457f808e1e841ba857f0ebd001e00392c08f9b001ca0647cb800e4d4a0b9c00702e51f1e003926a8eff001c9394639800e18e2318c0070c611a9e00386a68ebb001c73d4711800e4922387c0071a591c2e00393668e13001c89c4705800e3f8a381c0070e150c2e003830a8ddb001c3764701800e48c236dc0070f8d1b46003920e8cff) (q (ReplayFast.packedGroup 6 0x456a46bc23f0c86112c33b85fb0cf10d5e1ab8aea82a31d0c7d9405982a2016226fc15109bd1e160a887848fc705443f1454582a215123c0c1510f010d5e46b83569207090c2288643247e24141cf867891fb3f940904357831e0d5c51b897915d2406456c4357959a23f40c78a3706ae240c4de935b0f862244121844b0c8643bc33b45fb8486336c2b883211246073c1f580d50bf6168c942816f0e860a4a481cacd137a36ac225935b0f8622443df87d90f721e340518a9d15d22bb44778ff506722a24557906f048a178416a867711564c221abc8fd031e28dc1ab82430c8623221abcacd06ae26f23a8c4bf27410bae19082ea86af4d6c3e188910f7e1f6418e8503153a112c56c84bf06ae23bc54443578b9e091433d83570bc20b843a8869f155d23f651b89bd15ce39c456648f989f61a7c9e548f7848a4e32479c45306c523be0e6891291af058c0c74817897e218a120c24111f1150e2f980a5111a223c40b88190a860f9a14ec33505390d6e11f835a91a725ec7f048cba02a5052415c43508622ef23fbc31710e11d3e41b88390f1a3f6c3b4874f0c4624fa3c3c2450ff919d612790d8838f02dc2fa418f831e26f433a8178831f063c0e3902715d9071e33a818f02ca26f45738aed086a0cfc0e3834f14e6020c3c3908515d212dc16c8f970fee371a3c3ca73153a2afc9879324838f2a7421a832314e6020c3c38ae9282a0b642db883d0f621f443c580e3038e08447fb478794e62a7496d9301157d1c0604181771b3d19d60c78dab15d9063e0c78ae487d3190c06a418f831e05944de83e90e022bac0e7823f0a2a2b9c33a8435106e20e43c68fdb0f0e0b9418b8767155e3d6c17082db11551e1e8d9893915991c0657584f7099119d627b85150a5a235421a8bcc89932a742ef8ae687d3063c0b28323137a091438088f915d613dc19e81cf048a145456684c9086220dc41c878d1fb60fa455f8f8d030a2ba431182c1079a2abc2e1831721d619d21f4c24525b6234c1f4470182ca063c1228515137a2a74380824506464b6c415418f95ca063c4de85150f0e2baa433c4b317991e1e544893d15cd063e0b289bd0f0e0d3c121818f15d62a2454e8a730636218416982cd159a2abc55f850d049e094456c8d270966219a0c7c8cb04860d3c4de8aeb15122a74539886101062b346e3844507920ff42e7918f0f823e647a381b503363c4c55f847d031d231e7c092011e011e1e3c388c7119714545748aeb15120c6c1f18ad8918f0b044de8a89155e29cc45dc17701063c0442cc7a71b791e1e0b2878710b21d8437b8f8311572ba43628abe90b305943c3851510570b541f4cae915d62abc25b84f707d11e1e19192db153a26f4380cabf260629ca369c0c127d218b22b6c6530ad919f681e8fff1e69134619788588917148c3b986d30e01120619080e705b619f40c4929487d31e1c3fc43e3a07a405446b435b85c23d6a1acc7990c164d8c35487090eba1714339435582ee0d521abc30f0b9e19ec7f486790b4a194a1aac4c11e610bae12292da82a312041aa897f05d613e41ad835902a2243439d81450fc2144c47988f720320fa21aac2eb02a224341aa848b12e505460a8848107c61204175897f09f205141ad835706b21f844818d370726347a1f1c97f05d6144c268852f10722054413882b129e0f8c455482b92fe23f417544d18a22256446588ee82a312041aa82eb12fe13e44b98101118e20ac41387c31072054429788bb014610d44b8895e89030d544bf848109a10d564bf82eb09f20d6c1ac873d028a14541aa87e09223191446e49098b9619ea47ec101118d239e36f86d502dd234e16d8f5a917f0e0c1e484411ae9228e3c6873485d70bac4bf473587061da43b386230d7e25ba057c0af01660092268c4b3096e25b2240c4b3095a25cc11d896287d308ec48442eb85d60d5625988f285df4f4c1db836f0e110bae24083e912fe228c47b84f70a2a1cf41ad83590fc20bbc87486bf09ee0bac29588391fb61d34347882706aa0d5c47984d112d2239c48482e1097a1cd2451c3e912fe22fc48688f30a2a0d541ad84f323aa1a3c2368827107214a447e84311145231e1aa835b09e611ba377c41b09411056377841517550fa64c083e9121a231c45f850f11c6244220ac4150941231e24088f69163143c46943e99222228c1f48909118e10d4479897d12d10fa61f48943116126062408911047623da4b3c0c5115d250e06f894309a2259a4a7c94f12c614844ac497da28a14ba268c4fb09a11cd668b87351a01237e27b88df0ff1240e1aa835b06b2344c68787e08903120447948ff8d8625f247ec8ef258a228c21a890291d7148c4ac48d38a4623fa240c3e9090223f2412c68f23a915fe198850f0afe1c1c0258cb506ea15ec49845178e561d6a240c8250a2e0d541ab84f311a623ac6808cfb0742120460048eb904a234c279851706ae23ac240c52b06aa0d6c1ab8837107220b44138481025211ba475c8eb1a2e0eac60248eb87260e5c60648d389e6145c39e835b06b21f82465c3e911fa10bc463cdab120520961f4835506b60d5c41288d30a2613cc4528837107220b4413848108de11b408c80f902061a3c465849f118d2096412890d122213ec1f4835b06ae23f428984d1114a239c41b8839105a209c2408969022e) (ReplayFast.packedGroup 6 0x22a429749138d2e11c2463c32d02921abc13992b70c2d1dee00193308e4f193c030872688bf135422f877a90cf171c2e6816e90573e5c76b81311b8d072608181c8900b14bc8ef80e48f3b373472a8e728ebf139c785473581621ca601e87068e4f074c105471d88ba0762380d0fd27c916f605685bc8de7184435c45858ca61d742e48584842f106c10b46d9897a08d2335c4f309ea2b2a14dc6c5053508c68ac91c5046118f614981a50ca6204a264ca0d085e287a165c69b1e6a1b141658fdc846b112439a423388ba1aea0cbc52500460592071c615086a413ca0a40d785260544313823480470d5c011850f2382475438992c502c60c944de8197085a035c1218d6101c608cc0ab886b278e24dc09081270e024b1421886d9177d08ce1ab8023032e10b406b8243064a358407191d50a1e1c4c9628163137a1c1c8e7827b09821bcc39340e3a3aa17e4394863d0cf1035e0cb842d06ae008c2878713258a058c4de80e302ae21ac9e381270242035c57482330db22b92119cae9069e2b9496284c10cd5035e28791c11c1617dc30191d502920c9439f92d90bf21e842e18233069e0d2418880d71de5038e0cb842d06ae008c8ea850f23821c4c9628163029226f438391cf01c6130457484c90ebe1bce379871c8ebf037c13d866a8993473c2fb92c5064a0d3c1a48665099219ac5cd8b4116e22eec1698177014a380a335c431165e0b6425b8f96899310b439f8273081e0c44883932281c70d5c38380230bf2038c2e182338c7619e20cbc3570046143c38992c502c608cc0cb8127099219aa380c0df17362d043808b708cd74704121866a8db3130425b8ecc8cd713042b78db31ece29cc3af866b1ee113268ea850f23820c946b0893704864f7428b87290f421b620cbc35700464b14287871304664f1c435812102ae47040b18197024e1e742608ecd12a2112474f419784660d5c01192c50a1e1c4c9e3886b0242055c8e092d90bf2065c2e181270f3a4f74264479d869e19bc45c471d97362d045b8871d17751c9e5ce8b73168a2efc38ec177014a3802119c02302c61c9c260823315ca090c38e472786ae008c8ea8707064a08cc6b0827b0486143c38991cf258a32d49ee85170e5246bc36cca731dd6449c1de423386ae1c1c0b182330db21304572871d95d21bce25b8f788db308cc1ab802323aa143c38991cf25b217e49ee91af0b86122c264c1a71dd629ca245c01700160442208c31107e705c4006811084670d5c01192c523aa32d428791c10bee1c4c0b1834f0cde48d46d580e309822ba47c586810de616ac1db40e386ae1cfc19281490046143c8e085f70e260d244b792c5246a19bc1a791d5196a180c96c8111235e003400f8171062232f406bc619057e302c1dd402382c626f40bc8971137a058c0bc80e3129e0d5c8ea868f0a1e47044de816301c6035c383832504661044245833d06a2145c3948f6f00460fcc093448b82f23d44264441186ae143c8e091d50af20cfc245423386ae475435280e30a1e47042bc89bd02c605e406b8707013602dc40681f30db24fc4264897b067a08cc7f9883c81c70d5c06b870702c6143c4de834f069205e48e081fd01c6104421a8be30f3a2d0c16c84c11f2d104638381a923aa0524208462582523ab2208c5790e7e13042b78fb707e63c240cf86a90821038e1ab850f2382035c38381a903fa0d3c96c80e2882313042b78f0f1d6a3e5c09180ed82563b7a06bc0ed01ae058c4de894f02f103b606b816306ae143c8e0891302ae0c941a780ed06ae143c8e08c7d047e47542bc833d02920c9439f89bd23d646bc78486b912d61a1400c821b082103b663e91d50982052439f82730ade08847cb8f311e9606c453940d7900a244c19e815702c60d5c2878149064a26f496c91d50d1e25cc8d780d706a2145c39480239ef23dec4638dbd0382008a06bc6a5238215e41928eef067a1cfc1a780d70bfa00440768cbd062210461109107033a392459182c9162d03b630c8637034a03b415f801f0221038e5448a731c662aba06bc57902f24fc477785e101f220ac4bd8225107220f42eb8703102a209c3d8878b01da3bcc231811109de007c01e81790c4a20ac347841109461c7439382bf04463924071886706fe38ec06b8dd090cf2cbc5828b39014a4dda071ce47025e038a208c1790822219c0118661033a16cc157873688233edc71b8dcf0822035c73a4973847e073c48e480592260cf41ab850f1009244e0b18357137a25cc19f81790a1e47042f08971122525ee312852c92e70d5c4de850f100a058c57291c10bc225c44898ae492e310d4573496f803a03b47614957a096050a489d3f115ce2a7486a8aec9057244c4158bde8eab143c0a483250e7e47048ea85790bfe07b43aa801904e61ae2264c625099120161928523100915be7ba895717c105a69d2848c807300e42b7816892db15fc354840f0e1236b49918385218e0194210870707a218e23d5c1fd0e0d189627984f5176516f605880248993132457640cf819e18943d585bc92d3040c09f49638d36040c8cb495f814a17bc0f249598c2217fc0b7494f9eea0ac24a1cb23168a1b145a3493f8a964582288c5110c824fc23c0c7810fc524e627b852d202a462a14ac1c3052907d60f481f5062122ae4558aec922710d4965490d876a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239e7a28f7b036a3c02463c17d1ce51cd61db8735077d09fe39b827f0e711aee34282710d751cd60208ec48ba7250439a81b9037e3bd214ac5d3052a371c0dd8f46901b09c418846ab87064f4c35585c7101a256426a87590e3642fa355c6ab0e6e1ce437186df11ce1ab495b8b171671219e48581e90ef516561cd8dc70b2a3e5a426cf4b0c623e5a39ac9451e6d18963128ed68e4f08fc0e78321223a17d2391c405040500ce019915e8d5f42a474e813b123d18062a38e8c8bff13a4590422f867a073c19085f50a7208bc30b45cd9e32081a019c03327824754287857f231a262c352880d0bfe12f44338389077a1cd424e458fa79a14d2180ca7d06720c02019c0330927091428f84bd0b9e11241c186790cf64f4c31d8652834f40948df9159034e471497643018602215a142ca71020629aa13fc58111cd04461df83b90b9a0dd2044d1f90c9d00ce019811105c24a4c3fe82fd05fe4ad404480b70a1a4974300891d11ce219c398427389ee13cc5704089897a044417080330ffa0bf495a82ff06424dc45dc835b047602240ab828504e610b41d384b31ef109ce13984930efa0eda044c11117720b8401987fd05fa4ad417f82d506b608ec190820904064b9c4ab80610c2e09fc1e787390e664a2404483b3085a254c29aca7d14d2158453b43a795da2a6a139c84d214a01b495e425f91ce1cda019c03302220b8425e92930882143405b92eb22c6180447388670e6d00ce25e803282133e4c424812f1db900ce01981f7015a02c404d811105c22ee41ad823b0642055c9578281050e0dd41278173071e04243be83bd00f61c8c1db4109a5ce127487a819d14e20e6c2598f9680670444170835b069200cc37180c11f221cdc08e8fb880670d2408882e125260d6c0a4823b0642255c0848b0b0dbe124c139873910ce17340e983cf06ea1dec3938033076635d2019c51f25261ce44338149256e25ec10f80c503a61dec973825d03b611dc1d3804f0772067412f842d14e20dec78f80330a6909ce3578273256e239a1d3c10702124b9c0a48639205a163c1e8877b04161c9c0ce88c71aea29c439c83a7283a12cc12f8edf22de3d2a249c49509262222585d2930e661cdc13992b710cd255e088835b05c20c840b084d511122124862918f07363922391c42d100a03943d8883d046714b4259896482230c8411980b704ca04440e7823f12461b5e10185390f0504461198265022222ba00dc6e3003504465e28a47022108ce11984bd0dab0c8411f92db12460cf40e78149165e1b7c36a8723079a1c2c29c80b10dae217e9c091188daf0c841c183bd10be1e841024539841215f4101423384661b8c16f833b097a006e39987370ae61aec2a8801b25421b5a119c4bd064208cc4ab835105fe08ec29c80b125ce1a844fb8087231e0e3c0328889234e43f41d9806117521ce24fbc19d251a3d0a43fc39b011114e6190835105fe08ec104820300c215f430b8555079e1aec11b87390e662f1429c808910fe0e6a4abd2ef068e08cc0a4823b06421a844ab80b116621c8c5a09119231e01ac0328b0b13ee22225a0c3210702000c0f78b2106222ce60788888966308ec35092ef06422cbc0f79379231e4a724abc23b0d424bbc1a3814906422cc40b0848b235e40b494e87230702012422f8888846712f41a4823b0d420d3c0a4832125ce08cc4ab8b39016207ac0fb8b21033a463c4444b3982920c84598816092af46bc8d8819d00063942119c7330e6e15cc11990be8d432ee457286a112ae29c2598c23b0642135426b84d9217e1b7c36a8b31046e2f14424825b27ca0c441c7906296631c9c8558bc70c9d2cbe59090be9647068c08e91249643139c9db8310963713ac94448718a2a215c0c282e515862aec4388ac692fb2a9c5528a95154225f454c4b1788ba4edc587d2b702dd2c2e00b806700d612744738b49256d27de85590fc8d4329c458581c9161d0ffe5dc8aed146e27dc1ff856110722acc3508af8960b046c2c782b2960702c45238bca95db2b8c2b08adc95cb10d42188b3092af255c0e48b510ac22d624abcb1b0ac22c82421c24b01fe4f223c7c1030966255c29442638966040c29482630f1e210a1f7d3b507dd2abe245902c951310bc2b0436786ce235252fc3b700820efa529c5210c812926418867e8b931abc2e48738948b4314061477187061dc251bcad11532177c56b48f1886a23c2510ca6522ea294a379c4350862297a258c4b10b3111ae750846b1ec10cbe19784d508ba1d6c379901c94370f24222842094333dbc73380db1b79284e0229098930327e44c042ef897a111428f83830b9e0bbc45f49f795c62ae40e48b009303260450b49f59f263ac409a8dcc9063052c418425f9f123eb47d88f2704be3e8a4efc4b315b92666218843509662ed24cbc9a3134e03fc4fa4995877e0ee42ba8374932706dc9434991944a285c0e489f6931f082410380490b1d26364ac8ffa882b148420a405b886a016a4c5c50f0dbe203239ac735231d26264dd91771369261e2598a1a930b27e47e34981944a1a7c4fb497f896612dc50b497d8a2a1fda4bdc30524a925ce309860102dd25c627b84f3143125ae37886e91425217e941885f07790a5614a85d282fb49b47b74033806641cc0be494f9cf2415c22e84a0926f3de49a88ea29153) (ReplayFast.packedGroup 6 0x9c20e84130a3e00cc1908525021205f40f6835906a2059442482fd05fe2c0c9c1829901d2410c10492832192253a0bec41d082605f414c833b035a03a42e5805d0e122c4437481d384ae0b0a0bec33b035a0c8457790ab02fa0c1418681d31622488c32743598066009c209805b02120b8c0f68359004e104c02d810903da107428f884917720a642e5870908ba4f9425084a30d7e3dbc2188b2e85330eec33d860707bd07b6013841d082600cc577840882130cfc95681ec80f720343ac405b804e06b4122841300660c841a7838f23462bbc2ba85770ae64184424810900f601941da8b3322322cd414c843508622b9402d86f31332121a14cc2991e510426019838f048a0d3c577802720c2104c5878108871f0d3c01381ad048a107420980c5071e01ec0328087080a010421183b6890f2e4c5da82d9062a201a211c4a316b22b94454438f804e091420e8413071e102685583bb07bf291c1ba438f869e009c0d68245083a104c83080610776160c6ce8ae5021304246e6433380ba0c849338350855f411c0ab909a855b12dc2598bb684eb392c73281b51cb903c67a081b51ed1018619f8910804f14940b2802700c203c4333866304ea286488c83b500ce469a13acbcb162e0e8c1da90b684e30cec0a8417da6e20eea078c0610c764e0c013844901e236ac28f8cdb064219ec50c865303e644643a1845d0706019c25090b70d7e1a245dc84a306220ccc8748ad708623dba078c449013305f4733406180660264855887d0132436c855802719b6188c019827100c21cfc8ea918d04021b440f980f106763c3a078c321161e03c41718347122d03c61a8836906664f344a2406184e202c404c80270a4a018407890ab06420b5419d8195040a03dc509830503a64da44b582c281e3009c04c82710162436c855851f19b600cc80081a7161e03c40f7819504ea4be41c1849d09420ec47f3427589623d0c1a3827481e3069c013803301e109c604c90db2156009c019832104e24754287891d05fe0d4448b86b884e3026485580270a3e0c8403085cd04120bfc0e983510c9e1e0c1c685a502c2135443b849707624b520f6cb0f1edd03c607888e715c903c647384b08133009c28f833f0ee62c3c3a08cdb006602640ae8f6f081213bc8d584871ef1026601392d50066231c1d891ab1ef1009e8af83490a3e0524019824501e242ac8d181ed0642026404d81f703fa463413881a726d2302c01382b3079e24cc2d6842309461a84216865e84e309141a785d304172b942c740998292091485591a3064219148c6820b00060c441a78099034e302c15782ad110502660a480030622026486d90ab0a3e1924127877b127609c48008161071e2ee41ef84d510ee016c586849707620a52324c195007e0a543504645848a01843aa870681e314940b286450a3e0cfc3b986eb0c924184118874103da0914019832102921c3c18888dd03ee02b4078834f221246ec5a940f183ee00cc12290610a3e0cfc3b986e504621d04171825b1e1a03c4609815d033a20c45728409117123761908741067e07b40a483110a3e191432487730e1e1bac37290610462091401988dd18a20624171825b18260a545a848dd83da0c8419f851f0c8a19243b9870f20c208c41228033041603a41a78b5283db074c1228525155e25d446e90ab21b605940f481ed060a00cc190918d0d660d3c14148dd83a60bfc46e936303d20c141228033069e492c5a9c5d316a12abe0d3906126d125d60f681d3048a00cc190852516a6193c1c685a516de059417f830512ea147c0f481eb048a00cc19082e316e62d645728aae96e7127424b90c508bd2dbe8f5875896a707a40f682450066149483082e302ca46345a98b5116b306741da85d296a700cc12281eb03d21494190906105c605940f6918d16b22d4c59ac88909aa2cd25acd06105c64be45a9c19d16a32b9425842999e923edc7de8f9305323e920d1c51f08322922010c33d047e0c841f585a70042068c07b4239847e169c0d1823892af08fc0e7832112ad2d26036902e8adb190c2b680d107d515b61c1851f067a08fc0e783210892190c8e5928907d6035458d84e501a60c442b6902f16921a243774b4b8a3e0cf40e78321164213bc5a880d3083219fc5a580d496a3147c1f585a70c962dd488684a096974dcc5a4456d84ae06942b64b49a05e4e3c2504b478d362b82587c43508622b42258c4b114f10a8e1518b0e9107069c8ed8e5b110642ac77c45ad8a3e127424c8701055e16b427493608b171d042c54b45a3d61742586cb57169e158458644b1968a12c45384b4594ee29c45378a7b0bd649fa5a1cb57030a2ca25a0c4b709662cf259cc57123992cde1c4859f09392cd68d781609667448c202828696630efc1dc857510f92c4e5898aae965f2b5c596d40f15312c4e2188b12962f43d4614918e96272cd45898b3716660c5c28a83e316592c46523832110924c4c0368933262a429488e4b0b981606b40378094955f4fe498f8a790a5a20e47ed8a6b238629ea532c5c12725284e08e80f693172abc38344158a3e25ec21284231fce128420a86f1011125ee1c1887681ef05942de8157023603da485d0c5002a242a4abc5f5142608124a9c4b314c9251618088571621250694d8208923f1cd439c490ba6ca047a235c46b1eed)) (q (ReplayFast.packedGroup 6 0x3c479440818a4a013c03d82b5030e432c0ce88bf01022bbc85583810f060c02040c4411ede22fc830806105c60dbc3098189010106761a38525009e01ec15a81872196147c90b819d0546000c15783af0aee2bbc95f911b25122c448a642af809e01ec15a819d0546212c292818721960eec013842d12e207aa151c07b26f20ad20cec3470a3e0c8483087730eea0b8c030818907022ce445680e9055d061e013897f1ef105f6171936300c101ee013804f069e05f41a48525242e01ec0ce818684134f041a4918d0eaa1eaa0dbc04106e906765ac897f1099061e9e0851f004e275415190610eea238c4e6806113a2143c1689363021e268c756417d869e0d240278525242e009c19082b5030e25fc1c1851f242e05f40ce83b116b210140328067257e3f9c20a931b094106767a58f97037206c47df8f3107662bbc2028065084905f61c19217052a06740be8aef03ee06dc1d791cb02c205920dbcdcf1e9606dc7cb4187804e147c190874120c21dcc3ba818700c2304c1998b5904110cce0f481890df508264bf82091e963e5c0c48630856b009c4d7404f804e013c25e92dd1ef109fe21681ea809f149490b8349069e0ad428f823b06420ccc25e86ab04fe0ecc2e39341009d09fe39c85d304fe160435d92b68667149490b8349069e147c190833306f712f43554359a31a0592199c525242e0d241a782b50642067414a817d000607a42bb83110d7612f443f8732860309940b242b58476009c14c4231899200cc8f78231085e27ea14cc9d109e60a62151c9d31396273c4ec84f515110a664e989cb13b24f6c148c62902cd08c64ff8a2323de287a117c7b50f6e209c41d91830a51082e4c8862113f23e02104c9910c4226120f5c9c1136615844e3408987063a4c027c3830a3e4afc4bd8fe7011100ce511842f1421009e013823f19b60c8419e8923009e073c01981eb03da0b8c31e802707d2013a0f6c33d047e073c92283330c4e17ec92341eb82a23874171404f804e248c11f81cf0642149402781d382ca099405b86d68317073c9c081d2809f0c84013823f067a013c06981d30315042619081cf04e20cf411f83110526042406a85390e15074e0e7885f0e45062e0278027047e336c0198525035e0c840e7833d0622034c0688923047e05940c5810905c6486410141af847e33720c5c0d301a2248c19e823f039e0c84188829302120354209939682ff034c0688923067a08fc0e7833326fa4bdc64b87ca8213059405885bd0efe0954171404f804e169c1f585a9047e336c19e81cf00660c842928165070603dc117885f009d03de39f918d0a1e0422027c5a712460fac2d48ef10c8e188c813833d047e073c19081db08ee4b5450c8cdd0162055c0ae842d0622196c5a5880304ba1c14199937d122e07ac136804f0aba17842b88bb912c220f43c580f710e22bfc8878afa81ef2d0c1cc817f0f8a41c41bd8dc91db604a475740799cc6036c6d94027804e4d0403c402781ee009c2928441116e4e5a040cf451eca3df47b180811e01061e8308231052a31440ce417d852a219c0ce40f7804e22bc9a08027117e22bc0d680c5070611041e4824500661494598834f01ee10d40b2824525d607e40748d9d14ed03de25184770a4a349469180f702ca143424440f79f5622a47a48f930522264a03cc8af004f05f403c82d5004e03dc97c838326824afc1d8870081ef062c224817d00f20b5407b88490a4a05940c593830a3e336c01391b716363dbc218838325121dc48e58bb909ca128c3778ad70d7e2cb207bc17d00f20b540d38027236e286421692fb279a0c0453440798a4a05940be8cdb004e46dc01983210a3e0e0c03c8a47106a062c9c184490cf22c4c5858095250603dc036819d0676061a0c5c027236e05f497d820a81ef46fc17182952506067203cc3830a4a05940138321257e4d2403c83b1107e019c3804079804e4afc224842d070605f48db80330642149496a818b067603dc509835123b60aa403c418ba5aa163c17181a713ed061e33c8677170a15c42e2818703a6194a0c3c6e90de20a8a03dc73f064207e40f4807b0eb20c440c5818726b905f60be9341035d07ae37a92b324f101ee39f81f903d201ec6b841af82fa291c0d78027006614941a4834f242e091486e91ad0642082c0ce800303d215dc94183110ba224cc3bd8b49166e2c3c1d789f4835f14940b2834f069205f40d7840d085a291c0a48027235a147c12283210b1e0a5449491bf00de1a347958b05214a24cc22f84a0835f05f428f8b0b004e46b4122834f052a2b9414a858e82fb009c8d6851f048a00cc190823709ca135c0be8383084a10b41d983af27ca125c0d7877d0b3e1d6c2e8854b0aee1bd4155819d096105f60be8245004e08dc26b84e5235a147c01983210706109421683b127ca125c0338927035e101488c816114b20d3c2e98b0d16822e8c7a58fad10d23f120bec52502ca09140138525046e13ac27684d700660c840be842d080e07b40fe91c1096207dc0f58381034e0ad450991da83db135c122832102c20d241a781ed0eaa12c427584ed1c920a540d3820923b60ad404181e906fe3742104c4eb09da01cc58241ed869e0d2412280490eaa12c4724837f233105f601392be821300644ac405b8baa1674331864e804f009c9a0805b19b6) (ReplayFast.packedGroup 6 0x6c019852f106e20e43c68fdb054a145419c823486db128c29788391fb636ac00d803309ea0a9419c88570c46128c27a8033003636ac29788391fb60a94a0786bf22be0524292808083132a3c0c48a82858f029494b42a59602462c549421f95f2462c5464217896e2bda105cb8f23162d82100c4b7171907b65808ab925d22bea0becaf9156605b60e48adc828f2bfc58087f9157101fe18e807e805b159401641098b524a8203fc317145d01ee2f585ef152100ce03d803308920802019c07b097a0e0c28f93d302da0c9439f8147003600cc084814900fd00ce27a803309662bb45c14109821210bc218817c8213145427a852d106e20e43c687bb03da1584084832f09660b1c8eb8a2083db13d429688390f76254c1bf91e31b3204045b6414780f612f41c1851f27a60c9439f85251a6a006c0b2807fa5b2143c8c691d5044a082c2eb821f09de291c851845e80f746ac0a3843100fe11241c1851f02da1cfc27a801b27da14ac41c87bb03da01ec31189b3253e4afc94491cb012a503c0a484e500da085a0f6c16d028e10c44e34147a35601fc2248d23064a14947db81650a1e46348ea81ed0bee47ac08a82a5010101fe03f80c7885e10c44e0407fa35613d41c1836d02da07ac00d807f154213d428a852d0a3e0dec53f407f89ea0db428a852d107a1ec439e801b0706147c0b683390ac2503c42b85910c4618ac0f58a8d12022bdc05286c1100a061c070807d00fe17c406280c70a8a08dc3c283c3028e2bb422c87e086ff26ac8ff89e486db05b44ae816d0066006c1c1851f0a5e13d41b64033886200ca1bdc5ef014a0da420f436d907a1e2c4e38afb152606742f780a506d3188c0c34333951a47fc51d42c7949a0b1c5ae410982122682197c32f01460294526432fa42626820b6c8e30a1e457a028c57d02d900a60148050862b0c54421427d84fa1dea180c4a511490ad619d8932856712a427042af8036065a153c06522310a8e38d88ac853f08fc7ad42998682211213fc56709bd09e625690f08463146c899420b8bf221ca102c4f90a51080625e83830b9e0edc52f83750af61cd46d38757106a25ea04bc09702e107b68c685f70c06143c38991d50a3e25b20e9c32b081e1d6a0d1c9db13da068c4f841af896612dc5ee41a79272462c2f984cb1e41068e28a8938833b17bc32e41898a2a0db20c3c83923ba20f20bfca0b142218a44f64109a3fe276a058c03b0e51008628f90808037149400d823f06420cf41a88021011308fc0e7832103a5008600d85250042294c04482eb242e15b2044c01b0042149490b823f06420cf41a881cf004e190c0b293831a8e0f342a8808903da0b8a044c01b047e190c06a81cf067a14940b283cd0b4619e42169383004e294c9f682c1011214b2010c01b0a4a02c490b833d0642073c0a88021047e0d4496d80d101a606bc08440b18036149490b823f06420cf41a8818702ca02c40c4891702fd062600d80f7847e0c8419e82e306a102c600d8525030e0594069851f242e08fc190833d06a2073c1708b21016203dc06a83cd21f6449c2a3854f0942185c81788f481ef009c986801b047e0c8419e835105c214940b2902727da485c0e7864b01ee1b54044843a81630cf411f81cf064217d44098205016205740d18e5f0329061e013801b204e0c840e7823f067a0d4429292170a3e169c1f5864b0312059407b8d47030e271a0c4c33d05c22c84778912709421c9424c4187804e25fc056417d89662852030c9c3136a470c4e2401b80c2006c12280270a4a05f416a818712fe05949c18971015a271a0c3c01b048a0b5429283210f0e4a4c17082fd05fe059495a93cf26e21c2494981a70b0a170c373417d80360914013852502ca4e0c0be820a811320e47ed808882fb124c00d40ad938647bc4db408993122712040c51f2196112404a8b1b25124afc8e5806d09ca1bba03dd13f067226ca030cdab0035013e0e08f008037013c292801b00c2069c19d832100f60d44104816480f7069c16d832f034e147c605914b054e1282030c01b004e013c0d3833b20c2149490b832112e20a64030835100f6020486e933912524c4c1594081809e0c842929217034e0cec12792b7155e4184605802704fe109203dc621132227e416c8f9e80c3013c0d3833b0a3e302c29292170642452c153829f09424adc2738aaf05261a3487e401b809e069c19d8525242e0c8416f801b0a3e0dea00dc04f034e0b7c371832125b60cec28f8c0b0a4a1d7c00d82df0dc60cec90b8933018205940e881e9033e01cc31c401b834e12f400d404f80c24f0415a807b009e0c84292808106a2059417f918d0a1e475448e8611040202b488483690aae2d12040c04f00c20d1c040802712fe0ad403d8525242e0c847bc817d07620ed404482d51b8a239a044d3c1261a25fc1718231011203c20bec02712fe4f047bc838301024c34190817d075e2bbc7b791cb04621d6c49782d5168905f61908381011235c402280491d461c1c4cb4089922a09e43ac40818a3e41840be877480c3013c01382b500f60c844bf897100c20d4419f833b27da26cc4e0852b106e3d143c6819b22ea280a030c04f00f60ad40c3834701020ec40c38525076a432c28f806111ce10140328067084a3f9c9a1808880c3147c830877500c20b8c0c488e681e3))) (q (q (ReplayFast.packedGroup 6 0x4c01083450a42006c292823b0c820384063807b03c602940d381af263a107a0f1c5250036008406780c70026148432080e1047610c427a8a8f282a20e47ed8a8f00f62a441bf874881c308ec2188217151a14bc0528839034e1eec57c80810665033e01080130a42006c11d864113862704217941510721eec7ed929f0102454a063c08102c9008601080c70466008400d80cf1526271c0528ae30966197c53e40cf8026006c13184f50a2a14b441e878b0f6220e440a87d50dfe083c1568237014a490c2f781e301ca0f9c070865d0cc2159403e83c5019d08de00d84f50a2a14b441e87b104c60ab427a85150a5a20f43c587b11072205400d8a670106150407280c501360b1c19182a50cba198431185b3046e0f0c27284d7097a0e0c1f0816127ca0d9449383bc854b17848c6807a84c713d428a852d10723f6c3ea87bb13824a7c4d891530bde4b644dd89b504c626ba119c021082a008400d84f5107220f440a87b10f160a94218838f152608cc57d438f854a10c441e878b0f6220e440a84f5071e08cc1c78013003620f43d887d10f1620ec3db8789054a10c41078380871f006c010883d0f620a9421882ac87032a3ca00805914cd0a9641e878b0042006c4e089b1138610bc2f7910f135d08ce05285ef07ce038432e83c3018a188c11b40ad90761e2441e878b221e16dc16c85e108b1008627a8021046610c49f6803391aa26ea010c02122be006c0098839107a1f947ed87b1006610c427a824305820c8c96d8d61058a02b48ea868f04d2490c5368a6b050a0c4c7f7426995262a045338a870a2a1e3a056c431054a1454265924307d22a42019c8391fb6454c19891d51ac24b7439582431ef1008627a848910761e2441c8fdb22be006c009824306460084216843112fe270c8a986430cf247546b085b30d1e00ca010d15f0026090c41d87890f6e20f43d888391fb620543f2801b09ea104c8ea868f015a09a401081899526490c53e4021a3aa143c8e085f70c0617841918149003613d40c480a507ce0f941e18365071e008406981d3107e36b20c4d401031109a627a915f10721f9441d87890026090c7ed883d0f621edc209850f2382475434780ad0c06178440a814900360b541c08a930a2a09a21c0c0a507020f9a134c01b1502299c3c78a86815b006c4bf89b1138e270c05682d5135e26d413481031375104e00d84f5054a454c209851509c2121c0c491ef10462bf2270c515067a137e26f82db049e132c9218083150e2a3c54882d91b224a2a26fc51509ea137c411924314f5137e5478a910ff22a02265ca7b1272299a264c341211d12c6891894a846708cc29744979336029c4d84493934a0294527448989124fb42188960891313d4295852d086225fa20ac4f5082a258428a842f15f5121e5418939158d117e9d3870684c70c4c0bb82d303c20bc413144598e2e24c221dc50f231a08940e9442385ba38fa20ac4f52476085c2954413835e462ca00440f896612dc5cc44099e6a2b7a203cabd23de2b7a1f4ca8103922a1a1d9c2db053d085619a819b04290e3e39f851f0042419c27781d30e120e3487e4205a02e08121c0c3c300410db68ff80a7275d080625e82008457051411591d6855b29dc9218a8c82ff024c7ec92688103143c471401380262a6433580130102457c0bf82ad04762b5a156c2ad13720db456b88b115a90db600d8a8515a208d621a8599010905fe04080130ec205fc2598a37140905fe19c8761227e28dc0bf4081802636ac56b8081002608d42598aca846b0ce428a83810a5502066d5801315ae004c156915f06721454292940f0a5644fc35f88370c461e340a4808104690da628a8ad307c62b2a105c8a30f710806371820080670b1438c4013802610bc21889c1002610c44d98013086200cc0d1cdab138d00ce0d18013086200cc19c89c50a2a0c6c8c585f3110a057c3c684a30469080616f830e8347004c218801b13610676a058a40802700cc27a8013033a08040d180a5034e2e242f7820b171608ec5c7895b107a1e2c28f838306d21972105cb8909ea12dca0a91e11072107c06288150c460f9c1e18236834f13d40d341a38402067400d803313de068c11d836c8403067400d8a7e833b004c01982010416067411d83b30476006c549419d8066004c105820100360e3c43081af03390e662598bd8833b13d4297883d0f1602944308af9160201ec0ce852107060da21c7c01b1522500429788391fb62a3454785eb20ea0dfe34b8a868417080400d886d041608ec5118a2713d64fb43c9420b8036082c1b68a2506f650521b6d18b111e20644bf852e8417006c4f489e7282a20e47ed90750d2e2782100c01b09ea14542b0852d10723f6c10f4013803600cc27a801306fe080411d836d171e082c2a18b6086db00cc00d801306fe256c41c8fdb14fe462c55242018026006c019836d1b5608042cc820a86ff36ac0d1436d8026006c01984f50a2a14b441c8fdb06da12dc019801b0026145453f882315490db65c5918b16bd068e0d189ee8027006c019836d04760dfc1c7839900260ece4308b0087330db411d837f071e145419c838112b50e3e4c384f50a2a0ce42968381906e1e3436c437f8a5e20e47ed88370f1a0db411d801b00660a9428a83390db10dee41c8fdb22a50db68d5836d1b56) (ReplayFast.packedGroup 6 0x1e2c2db8ff725923d7202cc0131379007602c915f0026008c00e89c7095a10c427a85130a5220f43d88188803b004c8af802309ea051c4e38269038a007453e84f50a2612b4295883b0f6e05f200ec35b05c2004c134832302920cec1279327256a4adc30c80c10c5a01cc9b490ad0242127c140801d178a1f3c3e38c0b03de4d2a0e2c4ad09ea144c295883b0f6e07ac21884f503da143c9ee91c123aa1a3c0e241ed89ea144c256852b10723f6c0f6426980460bac28984ad0a5620ec3db81eb94fa05f60678ac8828f29f40a3801322be008c4e3817d086213d428984ad0a5620ec3db883d0f16033c0f58baf175a02b488785eb176107ae0098023095a149416d84c115fe0b647cb41478026457c4e3802302fa13d425685130a5610c453e88391fb6051c57f80ad15f505f621884f514fa05f41228513095a14ac41d87b7019e2bfc56482db01c9033e08c80ce82fb4e0c25685130a5620e47ed814681cb0b647aa932907623d4a02cd15f01ca07ac4ad883d0f6210c40be84f50026008c02c82ad25b24754347826924860a1413c8a70855b004c01184f512b620dc3c683bd107a1ec4158911f05ca0bb44ad883b0f121edc41e878b0fa21ec441c87d508620ab44af8380856310c4547924314f101660728013004607ac4ad88370f1a3f04218817d0a1e13d402c92d92382475434781c527ba0ac20e2c23f03fa1c1c07c8279074d0166011895b106e1e347e0883b0f121edc41e878b0fa21ec421884f5095a0ef40e28ac3158a016453641c58e7e008c1918149067607140e7823f047223d413880c504aa0d143b1862301aa01bc0d285bd13190d162a08a78838b0ef42568aa11546016429a40e58026008c0f5895b106e1e347e0883d0f6220e4413843102fa12b4292938323aa463434781c525b20394158caa905532af411bc10304f1039621884f527ba0b7c134866f1f26029492180e5278a29c20e2d38300461e340e28243056107160e2924327ed07ae00984f5004612b40be85150a56008c8ea868f10761e2441c8827135e07ac4e186c305b21c520f5d2d9136a4f444dd418b8d9e20ba0bec17d03d610c4009802309ea1454256852b106e1e347e0883b0f6e20e47ed832302921494243833b0316187410f856100f608dc16f82610552093c78286a722e21d2c14180f904fa0754003917f022e04f404184ca855310c427a852b107a1ec41548a912486132a154c9390fee2a02130ca7f12722a9211bc4c11f85062e27a801300461454256852b106e1e347e081eb086205f4243883d0f620c8c11b82df1ac2132c9218a9114fe0ce4a0787690d7e062c540824f018218b400f8073215a43e20c5c52b10723f6c0c5423789ea004c0118515095a14ac41b878d1f8207ac218817d090e0cec41d87890f6e20f43d888391fb6137a0e2c237151d062e18b81c50e9905f60f5801300460d140c5826106b610c427a851502fa2adc570878f14f505f621884f50a2a004c01184ad0a5620f43d888391fb620dc3c6817d23661fdc17287690c460fac062854114d509861a281eb0862004c01184f50a2a12b429588370f1a3f041308ac30ac22a5a130c013004607ac1a2818b086213d428a84ad0a5620e47ed832302920cec16f826115422a944be85eb049e1d2495b92b50d1e186445080c10c5a01cc090426185be14540098023095a14ac41b882d0f1a0c8c0a483390bbe503c3b486bf0c460ffc12780c10c5a2b7495a811700e61fec09090ad06ee2f1445092df0f9e4d2415a81ef02c1062e27a8515095a14ac41b878d1f8220e47ed83bd0786062c5618ac704c22b120c5c923047e073c19e83230292062c1e286c30ec6188c06a82930552355a1e2d2fb14f10f0e41c8fdb106e1e345508aa504c22a8a1dec5df266e2bda1a2c1eb086209142248f6e83d7004c01184f50a2a12b429588391fb607ac8a9842f004612b41a289c083d713d428a8013004612b429588391fb6454c009802309ea1454256852b106e1e347e089b70026008c25683450a2a13d44e289c103d61fdc1d989b4868b008c27a85150a5620dc3c68fc1136e13d428a852b05d620e47ed88370f1a270c0309337076626ca130c345236508461f580d512ae06944ac41c58a4e20ec3db883d0fa2020c0a182d31166098410881c4871f020c03e8e90868b0b9488f42f19cc220da0f0c31305a605dc0cc81e101360bc422f43339f822a5c99b8ac4854b1b2456442998232327c3618ac8846f4cdc53f418d895e1b0ca0741418dc60d040a4832905ba0a64127929308462c8c782816f02361a9c23a818d004a0a0c0ea827c819f020c16681408027004c152823b046d004e152801b00260084292851515a219ac54289b9127a10d456a80cf15960bce555878f14dd0a96152801b002600845688ad715a62a144dc84b7086a14bc41c87bb1fb6479c0428a3301022b52152c01b0026008428a915f15a22b4c54289b9096e24f421a8ad50a5e0a3e0568a6e84672a1415b8aca802708cc0098a53046f008456b42338026008411b801b0582090c1194237846e19ac0108262846f004c12182d5046d098e56988db157508de010801b04672a144dc8aab117629ba10bca3320a22aaa0f1c31b0cf906be1648968834f0a3c17940e1933e41444ee40cfa5b20592063ca8d0be62be2010c0cf0862)) (q (ReplayFast.packedGroup 6 0xef608c86c91fbe20da14dc19b05350ece2278908871f12ac1c743538a2a0f8a15bc2d126fd04f619c84ad09ee44fc315940f0d961a3c34e917101f204f2126c4b30469082e2f688f082d713ac1e54145886a0d4c8f3409f839a0c6437f847709f2051439e85150672082c89f940f23de14ac31586c1106e20e43f887bb02aa054c04f80fb0ef205ac1e387e1056e0932105c515094625fc10591e6875f13cc5c043a7a46600721c7c6c321d10e0601d90b086ff142c2ee417b9ef605ec6de437b927e118a1bbc3650e590db61b2916a86d343749c9426384c62a2a1a2ca8b04c62ac21a1c57923a10cc6075908c86573b344a88e7f026235fa17bc5a502dd0bce2b784af17a50bc60e682e786320db214dcf45238a3e0a147c2db049e4c142e8935f0b3e18b2136c2e70f21005e00b800b2599098e0bb8a74847318a411c91a484c3115c253847284b7115c489419f8866067a11cc89b0fbe22643f7829a84671aa42ad42118ab64072104c04d238e15e419285070e7e0cf411f81cf1246336c47a801902c609b4385821104b6003c9b68726838b02846f2419fa1aa130c844418f888e12e496340e585ee414200ec2390a4a004c0c780e5003a2aec56a84f7095a07bc4dc8a6f04c220ea0c4c1191575039611982db22be061c131908501ca0714104855e81cb061c119915f065205240738263210a0b6c00e819f095a2b4c56a8ad11772504441c88271fb6021454280070d1e26e421a8acb1fda29bc07c818901c9098e9798186846708cc11cd15f1162061a119c013003a061c1ab908506862aaa10bcdab030f00740c38ad6831712b428a83370d9e062c26290e8830f00740098187159a00742568515042e13140c58aba842f07bc1788aba830f08e41318187042e0074568866b095a145400e81ef137210d4565828f15a64b64179421786f6061e131801d030e2b4452c8a3303de20dc41c878d0f76185410b8a99076608ca11ccbb9003a098c195833115a200740f788370f1a185454c8ad510723f6c0428a851f822aec41e87b10a2a0ecc4dc8aab086a0c5c3cb85e1102608e4062854114dd0cc6009802306572984131801d065628cc0f78ad115aa20dc41c878d0f763f6c7e08615042e207c55d8a9907662a12195c515003a004c52d832b1781098e335826283173f0408c818a84c70da48af834506620074009837725b2008c0f788370f1a098c56982db266e358454c4377803a004c198850f004612b40f78aab10764e0c49587890eb62aec347837711fe2b4a1bdc01300450d161a28369803a2b5a1a2d15f068a00740098369004612b40f7883710721e347ed8fc106f504f625681ef10761edc41b882d281e1afc3668e5b0fc6045c40787fb23d204f21bdc01315aa2aec16082eb15322a14a0793ff0d7e1a3c060862d27d2127a1b4d15f003a004c01181ef106e1e3456a8ad3223e0b941b44345803a004c0118345155607bc41b878d1f822aec1758377950a0b7c53782d302ee26e478980831b950d1600e8aab003a004c011834395aa237c569429da5ae0a72195c36717650c9e4fd80a116c90b7616e8674821342f434981090d290bde07f87ae85db0c8447b42b1877616bc15f82bb04aa0482156c2cd0336385214ec32b0d5a434416e824f1c710a1617b835084c31edc067421f819e29ea0f7c513114d067e009835680e7046414e405985b6281a00ec059003a14940f78072830f004c0cb4073833e10c400e84f500260d5c28984ad0a5220e47ed80730c3a061c37f821f00f63eec7e18b7b075e0ec41d28faf1f96374c1c78fa8830f01cc27a801306ae12b421885130a5220e47ed8815106e20b40cf801d0a46087c03d82ad04c2193482486bf030e01ec27a84ad0862144c29488391fb624e414242ad80f6148c27a84ad0862144c294883d0f1620e440a8837105a0cfc32e86230eee1afc1568187952202941f38187099e0ddc23f42ad80f613d425684310a2614a441c8fdb10c20a163a4837f151d067e00e819f04d314940f7c8b102c9067e00e819f09ea0abc25684310a2614a441d87b704d200740cf82af1b5613d42568431210a46b40f786230bd6107a134ca7b019e421456341ef895a144c294883b0f6e07b656180cf14ed067e00e8dab09ea0abc25684310a2614a419f8523033e00746d582af095a10c40f685eb267e107a0f6c2af08622bdc1ea8adc83d7020c9cd419f95f22bf4070c14714f501860678a9680b3007407080610026149402c84ad033e457c96c84c1038a048c76f81e9823226da0e2d1d50d6246340a4831f01ce0b542ec843b0cca22f2070c06101c2007400989bd1162067e27a8513095a0dec29540e180c213d400989bd017e144c256852b106e20e43dd882701c247fc0878997134e31dc6f88c7308ae0f5c237418983d2067a0bec2cd1dad01ce6d5801c80c300748138061003a004c4de833f024626cc4db89af261e04644a4406180c20c9c00e82db00b223dc0be80070d1e22c427a84ad0a2614ac41c8fdb1382434c4e2400786861d04193824f02920c440e892b705b64c9c2408007018201cc7c8417d803a018402c817d26c61bb20bec32705b613d425685130a5620e4127817c828f0b640a3417da5fe266a030c01322be26f400e9085003a13d425685130a5620e47ed88b100c1051e41d8789107a) (q (ReplayFast.packedGroup 6 0x4f3c0b2419789ee07bc41c8fdb08ee048c25681a715062b249ff940f0d1e1afc0cb41a789ee07bc41b882d10721cec2898335031604645718a931fd6324476b81cd0636069a0f5cac703162c02073c0e7095a09cc0f7829110762b243db89c7019e29f2083cdab0a4a059400e8007067e414c23b81490a1a07ac132810708c607d63a08523085107ae19f82470ff9078e56e8085150d063656180851505039e561818b15f5038e08c82d101273b3c1a78ed6800f0074256831f000e4b1413981ef106e20e43c688271fb6038c049833b049e0b6c07390d9031a28f44838adf15fe04f49ff9233151d06362899337033a2b8c1f1825b063603e41328a9281cf2c040c68afc81c736ac003409b83de20e44138837105a11dc29284c1003a12b428981231dbe046464f8abd07c6096c10a831b01f209940fa400788ee149426084ad000e024c16d809b09ee07bc0f18f97106e0b643c6933714f9026e003801d095a038c279809b03c64f0407341e395ee0a4457f40e7860220f441b878d09e64cdc57d8a93138e10d40ee85348127024c571818b1579024e25685130602115c41b878d105a0ccc57f83c31591001e00e84ad063e144c0f184f703de20e441d88271fb61edc3c480930416093c16d90d901ce001c51d8a35147a1a5c8dc8a28800f12b4132800701f21a3c8e98adf13764eac53840e7849e1d1c5438a8f1456096c0a4850d01f207ac073420b89ee07bc41b882d08ee1494260801d095a048c1058215157a046476f4215895a144c22b86a3147a0f0c518420b8a2612b427b81ef106e20b441c8fdb012607d441d87b7104e099407c820b15be246455e420b89ee12b412d8c9f1dbd07d65438a8f078a2a0a049c0850636024a0f1c4770a4a130400e84ad063e078c16d88eb15f22bf41478a7b05b23e520f5c1611cf2155470941e3803a12b428988eb04e62bf45708ac703de115c1de41978b9e1cc2009c013032d00860f18a408027004c1e9802083c728ac51f8a3d146a078c51841478792111428f8a1b19d20e340a2c5591a4d020657c89c51522051451f401380c202040a382ef0025051e009837f047609cc04d801b028e07ac4ef821704164b720f5c27d0025051e57d8ae3152612cc0a3409b95f227142ef8b008103018404d808082cf28f428a836715bd027e18d93ff07c61a3c51a88d31579026e00d8013258a01846d582732356026c4e18a8f15fe2bf418d851502ce057c8f286230bc207d451e409b80c2004c9628dab0a4a006c2229217235609cc18f809f1526236ca07816701362a0a04fc061002636ac0f5831b09ee12dc222801b063e0d4c10a824f05b60a5c28a815f02ce027c1f185e10c4607d451a429795c629f480c903d1482222c0f387b707c243e210acdab002607ac25b82150c460a5a10ac31b09ee059c5718a7d159240f4443821486a726ec9f683e2852f22fc00941eb896e11146d5801b258a0c7c4e28a91160214548f28a3f029209cc46d940f02ce2b1c04dc6bf0c460cec127862d23b22c6c98c4081a2be020400d809b03d62a3454889b10f362a4a0f5c2732356038c070831b028e2bdc1a98afa828f0a4411a89c681c32be41488b008137006c19f852101362a3454789b1086a12dc297814714cd026e00990610a42020428681490792162c22a80e104e60c6c39d91ab039a026c57b89c115ba2b0c81e83e30d2e0cd41688885111613343f88f2d0f6e20a43c486c7052e11b4238871903d600dc806409b863646ac0e685ed010a08d4445888d111e270c4dd88290fb2206434b81e5282a11b404d842d06d903868d5833f15f22bf44e2843501c214ba049caf707c62b72040c08101c613cc8d5801b01262a341488a9281c72b7456f8ae301c626ea049d1ab0026024c13ec339227e086631188be8127004c0e680810e7e052400d8afb138e2bfc21a9415106e1f6c45788bf018a024c3118219056a0cd456442798a2a2bfa10bc4b3150d07d61e484450a3e14349a3417d888a12320b5c4f909e628d2084d2c5042d018654a83af003a01841bf8aa502122a9c28a81f506fe2a9427b82e1063e05240f3850d02fa2a7425681ef031620e454b88270676093c175816b04a243e453f8a9b01f20c6c22b846f06ee057a0bec1490a2a13dc170831f00362a6c53f84b311aa20e47ed83fb0d1e05f419d824f0dc63e4472d828311021cc20bec2e1152e0cdc87486bf097a1cca084c2e1047618cc54e8a97024629a408c817c80c301845538515003a0dfc552810903eb28b41b38a9a821314541bf8aa515420b8418f814913660f5c49e8a7f055e099405b818b153603e40838a9704f20cec127868f256a0a0c95b800303fe07d413e8619131e0d7c8604061803a0dfc11d8aa5153a13dc25681ef10761edc4d98a69021201821ebc9b3086a2a821d7c3af0a4a2a8c10b8165258a2a941eb923314fd0f5e18d8dab154e14541f18a9a875f00748af83e515460f5c1578265096e144c1d780f90a5620e44138aa504b62a6a1d7c4f7075d0f5e55289b315420f5c53f43e788d211f21f2caa313662a8425b84350a5e20e43dd83e5145a479c9e08a7e87cb2a8c25b8aa1136610d429780ad14d10f8607c93aa87af12dc11a43d5821e1aba1e5c625026a04bc745425f897a097a1e3cd9b1b8e04ac6c443c588ae0f0e08c86c90905) (ReplayFast.packedGroup 6 0x2040098033086a006c5718ab909e612cc081852f10761edc0a185348103008401980810a2610d400d80850127018454d820b09e614d2042c4350c2a227440c912e8103144c21a801b15c62ae42528185040a2c045208825046d00ce00d93ed138226cc4e39175113a2064019407f89e60c0422b84a510f101f60e489e080e70464049401ba04e09a4003801b00e608ec1ab8513095a26d455b84f70a5620ec3db8a6b019e4214554407380360184003801d1b562adc4da8ab5156612dc21a82350a5e2a0441c883d055e209c3c585130b6a01cc03e826501f20934556407d896e10d429788390f76239427b8a2f00fe075c95281530ede17a42f1869101fa03ec04e878080e701f406488a8803700746d5852500e6006c1ab84ad010213dc159808503de20ec3db816504ca03e40a18a70810b0acc4dd408180360d5c44f84ad138a2be451f8a7b086a099416980830a5e03e48264073867e020411d83570a2612b404284f7056626ec0f788370fda05b40838a7f0a4642143b98073150505b60f788370fda36ac19f8aa10a4642143b9807315850216040823b06ae12b419f8085138a10d429788370fda2a9429190850ee62b1c039c6bf00e502166d58af8810336ac040808502da0a6421a81c9054a2b7a14cc01d0a1a052414c81c9142d0a668e1888b105207d422a8963137502160408dab15f2271457e8435282a20e4413801d0a1a05240fa845512c62b82040cdab053202040428435054a2a3c92c8a3c854b232c8e14085854a279c4d6846501090a968de899a81032bf425b8080853336ac57c8a3b237a2bda14bc1191d8d08161028f24852b22bc0044291a58a0d5c256817701060a443b29341089e0022148c17705a6020c7838da107624d0400441618d7a36a40b0428f8f7a1edc0a1422b839a08aa13fc067024106761058a66811302240ce427d945605dc514427995fa2b8412fc51311aa13cc34d914527a1096e570830115d5094618f828e849b13ec12d423d89fa4dd2117c6050765087e7ba82f284330c946b0400784ba001a009c25d0025035e1a080d6841713cc3c741ed89e608ba0f3c14b12dd00663a1801883ab0c94008860f1f6a17f42e3825e833b124c52b409b81362af20c6cb0115c22bf41658ac6830b1ad4180416795be237c5564159956e40f455a4141953210045524107886a0562071c6c30549027e1638eed1509026e2048ae28113028c193402180420974003801d0a4a022414f402990d61c1a010c01d0052097400382c1235600a412e800704860b5401080e30052097400382c1013e026c57f8a9306362b8c1f185110c8622fa04dc4f714a6026c011409f81c613dc014825d000e0b041e98651041e1454295883710721e347ed809f15be2a3c4838ac506364ffc19b815f227e43a42f385910319027e79a8abd267a2a0a010c02904ba001c16091ab01c600a4962802904ba001c12182c100420a34127858705b6027c0b38afe813f13dc18f819d0a2a14ac41c87bb1fb6436404f8a2a804300a412e8007067a0b049568021020e406413c836681c700a4962825d000e090c1608afd0282294c2c38aeb0246038c563414180524b1412e800705822bf412182d516022b1c13988da805300748af81e7047a00a412e8007030a2be454689c109ee050457384ad03de20dc41c883b105a3f6c3db81d503d9050618d84f712020f4c12e8007041e08ec0a08afb13be2b7456185150ffe057c19b88390bce44fc8748fdb0b220fec0c6c27f0c5d06168af81e7047a00a412e8007041613dc0c28023095a07bc41b8839107620b47ed87b7010a26c40ea818d019e299a0eac513067a0b841948149049e3c140ea81e2830b13dc12e80070476050410c8a9313622a0c21a8184843308649f6824d12c90866042888f103224f4019420b83ce097400389c5086a08645758513095a14bc41b883b105a1edc105821f158d082e575833d05c20ca40a4824f1e0a2b840eac6a7093e082c45086d303aa009435f92f522fd08664e2843504ba001c11d814104e62c0456381858432061211ec23d0039091e1e4867f071a147c385842a847b0dfc014c029003905ae18c93af27f504f600f88fa820f05ac2038ae28053097400390270051034610a88ae80530f4c12e80070a4a0c7c06884c11eea04f412782db05aa34d469c828f056a041c1108165043a007c8c78295029e094473a8dcf005238da09ec0d11eea149426081230dee3b7c09e81650532008a10bc6c3165505ce4578227117d034612e8007063e149445781650a1a079c1e480d101a6085431c81730e7e1d0c3a28003051211048c993890d65085628f83c91491082e12784c900060a0a03cc0791ecd013e7bd804f1b7907ae01f9264834f0f2c1e341978e1608f209ec52509823dd47e44107849e0c7c110847c81cf152c2a386fc81c3211c6ca4007803a0184009800705c20c7c23b852501ce093c07081a702ca14340f3825121f21b4c3388d2681c34214127833b003a0dfc17084ad063e11dc13981ef01c220dc41c90d90f1a041c09e8a4125fa28ea09ec24f05c24ad419d831f0292099495b86190da5041e0f788391fb6078c0838afb010a2a4a083c1ef10723f6c41b878d25fa2404546813d27fd039e00e80610026001c1bf82e10a4a041c0f580e7032e069e122878705fe))))) (q (q (q (ReplayFast.packedGroup 6 0xa020f3c3230a1e40742fb875b258a1cfc0a481e70e0e0d1c9e38e13062207bc16f8ef283cf0c8c287901d0bee1d6c39f8149068e079c10282df197a1042102c3230a1e40742fb873f068e079c1f981ef868e0c8c287875b203a15e40a480190d7102c605880131826049c4a341ed8592092c34f900680ab01540d9c1b306c1078e1908245258507862f5837883bb0bd46b741d794760b4418c8ae715ba04643d14007800e298a0eac00704c5022e003808a8393001c71741c7800e1eca0d7c007153d06960038438833b001c50e4197800e28220cac007087d0636003843c8317001c56d4187800e2dc20c2c007147105e60038ace82e7001c560416d800e2bc20b3c007137d057e0038b6282b3001c5ca4153800e278a0a8c00716cd051e0038b78828b001c5454109800e2da2083c00716d503f60038b7681f7001c58340df800e29d2068c00714b9033e0038a548193001c4d440b7800e2cea059c007149502be0038436815b001c579409d800e2bd204dc4bb247d01d603a80670775024e0e793bb1ff502162b887f481031d0c3a2816e80fb105c2424061800e2ac2024c049155a1a5c55b40498d322d1a019c0070689009e0138b3f0d322c52013c6970d362c7a011c0071741006e003801a8043001c0bc401d8a3613ba00dc71302f1004e00380de80231a0c2314007a2be001c00d818700260904008802115722ab454081090486145425988d5156e20e418d8fdb02be05642f0905e8027001c0108011003a009c00985150036061c559893d00922a0200ec01100422adc00d8187004e00740108007004600cc04e8092806714540088021081e00cc0404023800e006c0c385150022008401184ad03160204554806100f90206008802111aa14bc21a8b9680fb12b4019c02100222acc55a8435015a29aa013c011004226d200ec0110042004e00d8ab88023004c0e480070022090c00d818704820c8c2868021150e058458c8a708027001c008801b030e007400881090026008c4958ac7000e0044121832325b6008c0848278803b0524321801c8023004c28a807d0022072401384ad055e277c49e8a86804f004c00880070036061c18b815f0bc2071c27b85150a5620e47ed81c903c5004603e801b030e14340108027094612b425b84b3004600cc1cc8bd7002247040ea86df0b8e0e2416f849d07e243d44c540338036061c2568023000e10d428683c9088205cc4578ccb07fa0852013c07d00261454013808115b9009e03e8033004e021421a852f10761edc41b878d00261454010801b030e001c0498ae1158e0cdc0d78767022e1afc94e40938a3e0f24191833d0a1a052439f80110c1e13bc41885510dbe192c1c682470bfe1f74059821d16e6145c1a840858036063421a852f106e1e34049801b030e0f2428f80848127006c04d40858036061c28681490e7e13bc22a852f1072209c2798103104a11c2013c07d086a00cc0098515012610d4297883d0f16006c0c3850d000e1cfc01386e300224704325838d034a17844aa85b0804f006c0c3850d02920f2428f84ef08aa10d42978839104e20f401380130a2a02140578adf03ba29c2057c20b12c629e2042ca8712c62a3a019c013004624ac01980230036061c0038af915ba2b0c030825f15ed00ce0098023125601f421a803305522094563403380fa10d4003801b030e0084024808500261454019806101272b841058a7a80c30b7c008860f27ba15442a786e1034a18dc10d80608067008c191801b030e14340108161006629e412f8a70810b004c28a819d150d01f696e80130036061c003808503920c5c50a815f0bc217b40e3807c810b021400985150036061c28689bb138a26c446a91c1107217843ea87e503c226ba042c0210036061c024800680ff0b3c0a840138026072400d8ae28027006c00981091601004e03f801b030e14340038085085a10d45f283c90e7e0ff406880230036004c5ed408580360214580801b23aa1a3c5648ae314fa0b24259810303da4ea2042c01b1602006c0c380930046021404ec2df03a9021600d8afb00362bfc4ae80852829024e003833d0036061c23b809300224f7416f860f0aa20694370821b0576018612a80608127006c57d84ad0a5e006c57f8085815a29f2009d1d50d1e004a03fc01b138d012619681cf04ca02dc11f82030a7201240ca4061857e0d0473e8196806714947ba8354803b147c8ec80d31436111428683c9163620c41c684ef015e11740a24013820601fa003c00700c200cc55281c91535001e8af8149013a0ce4064801d0a1a001c011808505de004a042c4f7002646ac0424007813a0ce406484f7071e024c00983a7003a001c28a81ef019e03ec540831b088a173c3a740fb800e11dc0098185150e11145c8829114e1033e0b381c915690326009809d003a143419c81490192008c06792c504e60216222913f0c460212067c2ef235503260098093003a001c23b92c5156e2f44570825b020620ec3db814314f5027600d8007157200cc58081c915c5024e00389b51376004c0e48109138902161e4851f16364f540a34033803a4b14009c01315ba006c57d80330a2a008455989df0103040c46a883b0f6e050c53b4013803a00cc21a801b01020abc00985150126177c30a83390c5213cc44d8ad9150e1f7c4b390b28027) (ReplayFast.packedGroup 6 0x2ab204dc18b25fa026c56c419b94e226ec10d82e1052e2a1c1ad8a9b03360a3404192d0852f086c0c582a50bc2471c57085ed05662b7210dc28d03160a942f091c715c229c4556821b150e05dc2f685f315ba2b2c22888c117222b64091829684372ab40c582a50bc2471c5708a7104362b2c2f58add1b560aa4571421b8316471c57089bb088648fc97584a3043628d2152c18b054a230c57042a583160abc55e86dd05be058c5718a35063a0ac4543892305d62a6c56e862905490ac682289ba855f062c1578ae30a3a416c0c58163146a308c18e84c70c460cfc28e828d14e226ec956902710aa2b7454d8e6910ea066c19a91a11e9e2b2c3098a86855f062c4dd82b105662b741578a9b06b62a1c0b1925914690abe0c58629054a0c7415742b385c20a340c58a710582112c54d92e526490ac61548aac855f058c51a42a98316031c4958ad8854b26ec0c5887512f22b2a14ec31d063628aa14dc3f706f90a6628d816684bf1a0417b419785b6065a08fc5e1023d072601781c8805b070401640858cc602120e9c25f03a507be17d81ee843b087410542918e42082a01cc1b5007109e6040871083af064c1ab4111888e3aea085c1cf06420cf418840eb81d6058c08586e3003e030a085c163148903ae07582e102c6043a075c97901d612fc3998cb5124e063a075c01f01d6048c0b186d30215031e28c84bb240e0e0c40b844709aa0a4444490bf0dc64314088407b80f6031a099c1d7058e2d6a070c27902660382148d0bf11121b8c97c415d82ba02fa03ec53700f908ee1c8823b1ae63772147cb3705d109e6070892d025a04c46c04273895e2eca133c5010331004620d807d002104ce0958133025e361212fc5070415057e30083cc800302bc045881d000231920a3ca2b01f6057c10d8146849712fc2e7825e8477036c06c8d62840308ec71383d91c5101fe342807e82ab129c281831d0d2e40f422b888b111e20a4298846d02aa0d9447041e589aa13720e5c09f092e26e2014c7470ca200a407c84bf0e8e194401488d101f10566536811914e504962268e848053033c30185f70052049430c82df097e1cda092c0cf0bee182c304923527b900a60b280cf05be180c2fb861927ba19b439886a50ab61d4c14e860b0cde0d241928609024a00a441f82010561033e192901d0a0e0d62003c00702b2033a043c08700d60eda0cbc24f06760f9a0c2c6c50535016618f805882133c9480188f881930b1c064810880531e94245802881f302b4105819701f24e0c3cc87130d1e13c40b9818500c20666808831481f305140b98061032e059c96280f9014b02940bc40f984e60c4c1648197258a0c9439f8185029246348ea85e10bee03e49e38ef3033206bc70981cd232a0c443e98347069233046618f32833306148ea868f02920c4c164824b064a1cfc19e8311039606643eb87e704ce040c0c54199830a46342f0831303c903e60c291d50d1e46342f083130592092c38380f904ce1fa43ec819901bd09ce0a78164832f00844e04027804e065c5aa410594d60414514426d8a960d72134c0810e05099603082d301bd09660bd805f26f1065e3a38027167a1a7c58e41438e3a0964090401d8a0a0f2400e40d1820612a40a140c981a2065c05380c881a3029405080d0806b00d41ed80dd1e35098e7158df70262358a12fc7351001096e70f8de9025a37d210aca0f141a27ec508821514090956310810f132e260475b41398c42043c4cb89811d5503b612a80ed026604e474540ed81da3ad212acf971d5a04b476b424da50619ea0acc10102b107b608181ec848f184c1b790ba842f1b2410b424187ba0f6470b8e050362389a11dcf851f1e0f6c716423783122b3211ac4a910b90876283885a842b0b4410a41518402054210dc0ff051e3f8210ac6c5066e1a5c15b8f2d04da21ea107c1af0486071a105c01302cd08160b1939e82d3110c28281692129075e19780a114a106761c9890483231414246415382a63a2476a81351b2d054e0a98ea90252370a0a9c12f0256361a070c15301c204ec09c8d7a82a7363c76981371d0101ee03d8a850bda2b52063c0c715a1047e43691c7032e054c2f7819c8113022466d40d382322b0a044c34f01a6088c11f8243023e0cf40eb808902960be426d8307029a0094090874b215e485c340881721bd022610784ed05f2052426d83071f2208140c885e10416002c2588bf510162c94201886d01062ff45f382cd0111082e41a820a840b0814107c2f902920c1c9aa41d7823e089c11184ed0296138c274833d03ae3e449d684a1081a4a22102cc4114ce081405089ae840b052451441d7823e090c11f8223041e075c102848f044e4482102c4e309b613a424c840d0a7a485a0ebc14b05f20c1c03693ad092a124414686e304a212c464d81d6823f089c11184ed02960524183833d023e0d3c15c82bb00da048424a921f1ae9075e0eb8bf7201e301a0ebc1d7027632a48078ce083af346444a8cb0823f485c1a78243047e089c111820509da052c0a484e309b6034c223881710c6047c2109289021e0e7c1d08c1f19ee086c0eb8215025e32120ebcb27169e075c584421b826a31aa10ac6571a450816276814909c6136c1028165088e311c4314205869e0812105cbf51c1a326a102cbf500be326a0f7c3090006)) (q (ReplayFast.packedGroup 6 0x19b42f080ad0896146c0b18245016e109c1e780b3235215f40e9861e816f0e841218c0b0012059c33685e1015a058c1228a47236a02ce1a789b11b3a272c4ce82f1139d02b600481670896146c0b18245048648941e480ad0cca24146748393204502b628281691cee0e4c23d40a782ce471c05f89c9133a273c4eb80a71b1502960b389b3138a26e40e685f302c60b9c4cd409f803e4f8c47e4009813e0314004800708a2141428d88c5222211ec332839302f9027e00381630012001c9628245048636ac1a780a508a20f2403a851b2222027c332866914ce425470c8b7e814b00240038505118a1144122820502d245ac332819c813f11441e480750a36444431186650cd2425470c8b7f14d229ec5148a7d0672467a04bc123003e42b44084075901645e40d487ea800f025c12281d5048a025c00380090a1a0c8c1a7825d02c2090c06f808305a636849a0844f0529001e03a8097048a001c05980fb24b61f0c4489177016d001e003809702ee025c03a8245145644c43de87b700124b1481a825d028e041c34f80d1096a06640c3815101f9001e03a8097062e09741078009048a02945c88f2901fe02b470c8c130226027c16980071c1d027e05980fb013e071207fc0dd010602cc07d81df254e496a056c097048a1d946d082d304ba02cc07d809f014235f41168d5c814b1114004409f81fe02ca04bc20b00c101d600492c501590026122809f014a0b1c093813d00ea04ac0ac81351b56094404b80090f4e48dc18f91c7182648bc1a7894b0266092439e83391452299c2808319045504d6225813c825704f42258075027a049c122809f014a0b1c05f82430256050471a80db026a202c6ec8a47178a05aa09ac34f040204d45238bc5021a05120a0c12b00ea04f4122809f014a090c16380bf026a291c5e291b502d504ae09e8127048a027c05282c7017e35746b3880b1aca0f641a78d6b1ac619b48da8c7d0782003c0058d59097204840958d5a80eb04f4122809f014a0b1c05f80830282202c03a8243069e358c2298d651ace0f646b5866d1ad20eec0dc8c0b1abd01d61228141101604f404f80a5058e02fc3d392371e2e1f2401f8581080a1f042298075069e11f43a88201059a0b6456241418106049c122809f014a0b1c05f8d5d02b205048ce415984864d020a0c127048a027c05282c7017e04f40418d5d048a02fc22980090972439474c8e08827b02940b24127824e037c225813d024e05d4122809f014a0b1c05f8243028204d41a78d6304a205646ac8181025601640918d5a82b3043c873815884a312e41c1811082b342b46ad819702b104d61a7823b025e04d409d826501b6375c6ea82511bbd09966f68df9124a094687384b9215905060938175048a027c05282c7017e090c5238bc5028205ae1a6834f021a05146f5818102520a0402c8b491bed051609781350276378c6f784b9108105061218bc5148e049c0ba8245013e029416380bf069a0d3c0868d631ab20604095828100b22d246ad413d84864d040938245014a027c06f80971452299c0e682e70bc2471c2f98a7a812f029406f8097074221940a04127813e091405280bf058e049c041813d02d6051433291c70281025e04b8110828b114c1218239069e051211cd341084a0e84118416b8106091404f80a5058e02fc12186691ada4d0448641459ac606fc6b4413d8486027c0528245017e0b1c0938083069e114c09e8d63037e06c46b48d5f0cd20da209ecc13268205d4163813d04fa2994517922f00b20ab4518413d94ca01cc91781011bd606c46f34127848a004c01940a5848a058c1058033048a058c1a7820b028a029406f826501064f7c70181271b41027e09e809f02f104f61218a98813f058c5198dab15ae058c122809f238e178403984fd03962a140e6816a813f058c122834d069e28cc56a829d013e140c19c873d0ede1efc3ec8a6f150a08ac0ef824902ea05dc5559395050504ce5208b010ede1efc3ec88ef1525025e107816306920d341228243026602fc6d5844b0a6e12fc25c813d25ca1bdc0a0820f0a360914121804d238e17dc332866d269e156c6208019a0ce025c00c413d869e0d341078163048a090c11c824f002e04f40cb423986920d3c1a6820f048608e402691c70af247ac2a486b9022a1a1495193988473083c0b18141848a090c53f81411459081612282430409086e50689e70be628920cfc2e1048a1ff417e92b50416066e46484bf0ea223cc2ea825f061d062e25f9206814712e491f40738316058c04d8adf137629c40418073150e0b6451a80a101460d3c3d640a3a5f63864712407384362b744dd818b02c628d40398ae10326471c9e08ae30bc22b2c10480a3033e2a6a039c21b15ba026c56f818b02c628d48de8aad137639c4565807315c629c42db82d90106094455e82390d8a2a6c11f819a80e729c404d8adf04362b742db82d9031614741288abd240e12e456c812300e5094616d82511f31086e6d5818b02c628d48678ae1048a26ec538808301362b7c57191bd155a0b5455e86c5033736f47c192f921ca1bdc25c89368137062c4dd82a50bc2471c570819b157a0b7c0b18a3501362a1c2f68add25521a3c3a8409b8316058c51a86dd15c60b7c2f091c715c20c84175892315ba2a6c2f58acb0136225c3dd82dd2262) (ReplayFast.packedGroup 6 0x44da078d41703da186a06bc0d700f103be2bc825e81d7090c0d480de81cf03bc9da908d0086037a06cd3b50039033617f82848137327c57440238f3a036406d8d6c802736ac009800905be054c0ef85790335004e00980f90892008c0c781b101d6266a011c17f05320612009c5cf01f211240d7802300261cdc7f4891f0b560e0c37e40238c860912009c0f9035e03dc0bf84db09b2173c01484490012031c1a3834b048a1ff40a981230026043c04d820b038e008c20e868506860c440ff8e0b019a0604078825b01b209d2066c0f904ca096a04dc0f702fe0d1c00487fd021e11242e782450c7603e401480c706ae048c0a9834b035e136c26c871f0dfa039c34480cd2422098c188811103a2382c1c380251796010404d84a908d5099674f80d91c81098e07c81af0b9e2df420e81b71b4d0976521921a845b09b4979927a81f703ec116425982f2066212ac0f90401034e0698ae683f70d240fd42518266058c4c08eb2833306640b08184849b063c210424b80124172124d2c50e2602fa123c643148d09160048678823f271c4e2811f133508ce1ed8232848705dc73b424182f2045211cc18f030908d68e581cc846703644dc414d82ee05347fc42319c463dac06e8db882a3012c1fa400782a2001a0c8c191000d08b680f800682830504003418b8316001a05bc0b7000d01d603a80068457240c003419b8336001a112c239000d02460488006843f094400342179d76001a10ac865000d05560aa800680fb01f400340c7818e001a108d179000d083e903800682230444003420b8496001a0ebc1d7000d07960f280068413421c003401d803a001a0b4c169000d081612380068403233c00341ed89a2001a0f3c209000d078646b800683bf1d4400341dd920a001a0eac47b000d074e4768006839b231400341c79002001a0e2c231000d013602680068373456c00341b1a44a001a0d7d23f000d068e8678006833f437c003419da142001a0c9c193000d066628c8006831f146c00341898896001a0c3c443000d061629e8006830714dc003417f8a12001a0bcc507000d05de282800682eb14cc00341738b26029a0b6c46110a905ae00384430a361adc11389048147028c0034163800e058c16d899682cf1cfc3108741004e03146a8413b90c6001a09bc00707061792055d321105604ec055413191b204c49a68d9a826304dc0988e8a82cb111c00341618972001a0acc53b000d05260c7800681f312fc00340f7902e001a06fd023000d03260b18007800e059a02fc31f051100ce78088cd036206f46d240238ed61cba009cf2f204a49bc1df4007838e008c00980070066071c0118013000e21648d486bd00be0524712867b088a0322019c0331e0102766058b850849018688b824c8047071c03082eb0026059400d80070045018600981c7000e018417182ed02e603dc0d7816d01be061404e40f7802603dc030c1c702b218342f081c70ca203e4009817300c205e4039831709fe07b20acc1c7000e054e224836281a30344085402182c600820a4c1630106037a06bc1370163390406d8e9e8037058c0e384490a1e0c8c3ad8163038e004c8c6857902b2006c3a38153258a008419d835103ce02c40a4873f01ae190c95f822904b2037a0acc01b02c6004c0e38323231a00840a4850f0eb615e439f92c5016200a42bf84c1043e1ae403c868327e9054e0e3865101f1006e28781630035029e053837c821304240a989c103c226e20a9c1a3023f047c18e8153136e1b141688f2d00e5054e07589c2823f047c4e0800901d6053c16a8254823f26e42f583790213040403940eb8212053c4cb816701d627044dc811f009a1a3c0a989bd00e608d44da4153818e059a084c0eb138226e414880730202047a075c0eb0012042416a89b68213002401480eb02ce12fc2e788f30bc2042416f82eb06861ce2084c9fd13e6042450040eb80e6053c4dc815305220404075819f1382047e0f089c481d70b840b380bf135e0b3407581170232072c4de8deb0976439413140eb85220b840b38159023e187476a80eb1d51056600482e1097e17240cd415382b226d40a9826713710566461816682a71a7c4e241518a0e08420a3c063053505165d2861c828312e4431413d82e249a482c413587ba2b42099c4a9095e285a095c0370306213a093c41d077504862a88547044a23a2062c0c51285040e0808103145d0086004802082270e841cf8d9c820f15ec0db40ff9b76036c7b640f381e64cb207ec0bf039e22d207dc2330439034601d803f03b9024628d86b70122421a062c21716521b3c5ab40b381660df2045c659011502de0f285b88167206c0c640afa0d602b62df80ae814f206c0d24009848609140048167014e19948e380ad014b02944d840a78012059c2258163048608e405388c504620d3c26b91cb00e22f145239289021a048407040a7848600240b3844b047202cc33985cf0b8a172c1228dab02c602b405391c7017e146c25184b907520e7c4de842508423f6404a834d069e21045c2817f148e13b40b790e702a622e470682710482062410a40b3815a00240b3844b048602cc2bd83750016146c04a8a47072608c2059c66d0012059c2258243016e02cc11883c1148e021a05bc00902ce112c121842526820eea059c3850742090c605800902ce))) (q (q (ReplayFast.packedGroup 6 0x3b3c0168e47046637f400086510cb23b8c32b81fd008e3b92016c037006a00b41d08ee106ca2df409d8ee502fe195c64c8dfd07b602b4805402d806e10b41b2802d076d00de1b280df006e10b477080010cae3b940d7818f0076000c35b403b883a0e8472380db1b3500e6021820c806f00e401b800080730d9406f40379dc23b3c32b8ee50cb23b8c3288563192632540fe804707a6032400e81a501ce2074745901b006d0006770803907a600046cd802f015d000601c81af00720f4c77083a100023b6a01cc02d006a00ec2168365010d00d66cd80351bfa00e406d8e47219200b40984039805a366c09d89b907b23b8c01a8dfd02ba07f4767403581ba0f6c4dc4031805a10b40c78185075a15d4018819c805b03e42168161001e3b6401683b507423b8476d803500020f641ed8ee31bfa00ec76781fd0aa602f41e88208806b3b6c2c6842d031e194432c86571dc63b3c7729151246e17047638ecb036a00e403181471d2226f414686c91dd2169437c86f700ba49ec764876d01e100b60078ed91b3600b41cf8387070a3b8401a86510cb2195c7718ecf1dca107472380db13720f6c6fe81fd008f051405f40358ac6366c01a8dfd00fa3a2c1e58ecf0ac600d46fe804701b6020c723841d24563b947638589025616ea023c563006a37f46498c95039206344e08ee3104219940fe88531dca02fc2c4815b0b76451c0dd8eca805b366c007842d1db60eec0158ecf005a391c21280db0cd22702016c02b00ae10b486e8ecb0b3602cc06e80031bf900ae3288ecf00563b8c016800f073e0ed476c8edb1b360f642b4802f13723c0c06d8ecb21ba391a016c02d1db20eb42ba83750063012c098402d885a063c0c2817f0ca23b3c0158ee30caa3b941b283d90ad226e401683a30b823b6c08890e51d9632647458f03006237f2016c42d1b360ee406d841d1c8d00ae216818f0056061426b8179010a18748ae824d03fa07e486e8395074637f47638ecb1db201546cd402b8ae210b40c780f9001e0e7c1da88331db245446cd80531d96186c0fe81f91bfa06cc763400f8756366c1c98edb00ae0e9476e83a91dc2003c1e9802b01ba37f43d0808b1dc500ae007839307560ea41d283d31b363b6c02b8ee10b1a027a007c3ab1b36029c745802b02ea060c1c98edb00ae0ea4770858d074a3b740b08c93192a212c76381c10aca153475c8e471dca10642778047011a3af4016800f06e6194432c81db08c624d477140479b3603746fe9357008e089c1ba8bc5174d029e1d28edd07263b6c1d48ee10096029c04680dd01b637f48648e46814f012c0ba83a51dba324c64a80a701ba37f40ab83ee814f0f4c1c98edb00ae0ea4770858d074a027e0538edc811b212c1ba8ec70af63af432c8ee280fb010c6498c9502ae03640d04077992607040e181bb1d8e3b5c7658ecf00ee243a038c977047901762ea80ee80671a040cf400b809a0d5a002c0710066001402e85a30cc606b4321840b25ca302c0d58217001603e419d80c905aa0d44190832501222f2c10d82d9027101c6019800500ba168c04e86770ae2336c0408071073e449c0e681c502fe08a415a83d480e315c404e824d03c208641094037806e0daa037c1890489013e02781d5035e00140c3817700de01c48aa8243054e0ea40bd4071835e013c03781dd01f200140748071075605ea038c1d5030e05dc8b582a7077501be027818702ee0d3c03780eb0b06316c3d4915480df05ac0ee81d5035e03e4002818702ee000c9a0915501d23672027c1af000a013c1c980eb069e044a027c1af07260e1c002818702ee45ac075937a800b061c0c78177030a01bc1c9806f02ee061c03b807d22d602341d0800500e2013a046d119078101f61cf81ae800b01bc00280ea80bb017478081bd037e36d2038c06f1816063c48d405d80ba3c02037c1d5035a077202ed2711b5d004607c81b0800702340648003017e326405d90c9226e03dc0f3823f008e255c300801101aa248c901805d184232540948c5880bb02240e7832105264a12008c085024d000e0648003002201740328381214a192c0c5405d8022107400183f90776167433183b901f2032a008c003079205dc064818f03ba33a4115808900ba42c4007806f0ae21f3420d801103c901be0bb800307f20774064818f079233a4115808900ba0e04858800f09a60f040088b1b0192027c9ac8c20802301f420d8011009a0dea02ec33d00e207cc0fe90370315000e1e480c9031e090c0b4804701ea33a406481690486011c07a90a500de01b4032841d0006042c8708c1f192604a463a4003831e139c184874106060c343a2800300ba078c1a7864f057206bc2d2859d01f243842508d9d03de059a085c0c902d2090c02380f5003a042c345868703f62f5486d80152669042e00e80c902d2090c02380f5178a05dc0cc846281eb0224409867f021603d400e418b867a0c8405a906312e64dcc33f4015831e00540c5820f07920ea41cf821101d2108200ac0c9031e02fc00a913701ee0c8466d81e720c6255c491857108b6021430b80d51fb20a4c89341c7948e26520d4c1c5044a4a245e28a471cfa043407041438d5e0cac1a3834b024601b442082a105aa0aac13486210285066e0048bcb01920682058c0b11afd054e1da83a3022103de06480bf03c2) (ReplayFast.packedGroup 6 0x2bf4738802e802b005c0048a3d151e028400a802f95a6013c53c4017805e032402a8761023e266c00489c3009a1a3c0bc802f1372140402a8141137a005c0394055938e00bc0c980c9138a04244cd405382c2047495e402f8012270c05189bd019201cc4cd9019138a4f04026802f1361004e23b801280a305e4090401d86820072008c009002100b60a5802c808f0014999404582c20a3a01dc005015100ce0048032806f058409b403582ee07d2015c161111100a60b28034804f058485f40238012067a00fd3c103cd0076340807e802700040698237023207a45188e71158d002607c801d05c20b7c064801f021e004c00493410261002600e816501f20d3c16f801f018e0444004800f1431004e0c7801d02ca0d1c07c834f041e0b7c0648013000603f2009c18f003a05941a3834b01f20d3c12a82df003e083c00982e10192008c0e7809302be17d2011c10f0396096a00fc0c702450076063801d003e03e406490e50155007e07c80ec803b3c5407c8595003e0324061401984f6087200ac43307a6053c05f81651c69004637b80110136005455f82d11f420d3c7c140158022026c08c8ac9019204645188015009a1a3c03984fd002f040403882e5112500560648119146207a45638015000a034a00ace71046e013c536401182460002004c123137a07a400040078012008c3ce80dd1af10016002822b000a07840028643000e01ba004c0231bc1001e00380050c860624004839f0849002600280110432013400383b5058a190c0c480090cee17dc192857101ee022419e80c901f2128c0c185c502de03ec08a82e300fe045c00a8163027e1ed43dd929e802b00240c49396802300143218189001219dc003801d0031001e00980050c8601bc0c78189040200143218009019206c40f0833d0cee08d40dc801d19b615c4908830b07060e8c1e682d5021e050a002c011000a05dc306817d04960ea40d74005802e001c0c480150c7e0024064800500520e7c013802b272e047a015c0c9031203dc0228090804f00a400380170022002406480150c7e016c0c4820701ee009a014c0110312002433d8607002a18fc0648017000e00a41dd87a106ea091c5e5811e8053005420e80170312002431f80c9000e009e50c811e800b00540098009002e001c0c78189030a00141df83c10cf610743d083f502a2087c5e5801f06ae04cc76640058312079400880150c7e004c19080c90012009c00b800700b6172c3ae8037083a0e0c1ab80050c42043c4a08305019a076417182510056035c03c8d8d025a02c2002c017000e00440138009002a18fc0098189006e0e0c2e5875d03ca0b5412980290dee048c0ec803b000a3bbc070403ba13a0caa01bc189038e085a014c189001218fc20e83830dee03144d780ff0336035c6bb4015804e0044003818f03120024064824519b619dc04e8653002a0e7c2128095148e000c03690e7005200dc9cb89ae806f00249bc40298012336c190818900c207c470e8347034d005600481890cee004419082450192063c0c282350372005426b8387148e418c0d48203068e01841358050804f18ec2a3800703124c8c1ef8dac8023004400ec63b031217141224011802e001c0c4800900520f240278cdb00ea00dc31a822f135e013c0c78011079205dc0648009031202040b7801d20ce1a2c073805f004e06041188003016100de0d7818f0312286c1cf82448053001c00b80c9017e00240c49397014900660c792110ae205bc1cf9150802f001c00c801702f2068c07d8b4d03124b1400480c9000a0924087825d030237a200bc019031e062401481a30aa2151c31d800901920914026832506a2168435c82fd002e025200cc18f0312068c01b80190aa2151c2a7813d00521cfc004804d064a0d1c66d906d0d7100660d18179031e0024067804d064a0d1c2fb8018806f068c0bc818f0c6a18ec00480cf009a0c941a380198ab6336c00c4007a682062401d83a1084a18ec10483d10bb6063c62a8e93075600dc01a8dab182600240648efd245e02640c489b9137a047c0d180fb064a001c0b8899704e207a4092403ba68200dc0079341022100de609821f04fd00d60b091a6806305e40a0402f86321a3c038402d82ee05b40fa402b892a4452007c00f00d6448c076400f80d6448c1a78936800300040b28edc8003000476c802b006200bc00980011db2003c21681e5005a4f941df8edb1dbe00ac10a81b706ae08b423c8ee8805f000476c800f085a00b452f83bf1dc200ac09d8217020e05fc84c802e805b000476c8397001e3b8409880011db2003c016813b005601f40a8802f9bfa3b8c32c8134805b000476c83971b36003c76f802b085a1944098804b196a01f403b8ee71bfa1c3406e853f10a21fcc0c78195030a0f741fa8ee28057000476c800f035d0006015817707a600041b2842d192632540168d9b005e00d41cf8edb006e3b942ce818f03220f2400e857122a205bc13c86831dd23b9c2cb856b23d2438c1b5403780ae00ac1e980010b2605cc8f480dd10123b3c6fe901b04de3a5c7634035835e00aa016c02b00020ed40d7402b800210b401a83b5074600b4015813b15a205e48e583d9010a3b8a016c0350002054c03283b5085a07941d193e51dbe004c89191191d1637f423383db04e62eda000cee1006e)) (q (ReplayFast.packedGroup 5 0x14064810e800b03240078005003209dc16d90e7002201cc5ea803b21f60054005834f1dd6005a002c00f21ce42b4002800d0072010c14f93b52412065c01a8010801b00240078005030e0c7c87390ad00160034009847d0da60b540cb94290516088c02f401380120c7c0088bd5004649ec01986891305003687390ad053e08140cb80110e8246b4006802d00260092002c00f21ce42b400d829f032e00440c9800503ad006e004800f0342439c856801b03260134028801122561b4a00dc00b039601d402d8dfb1ad604bc71640179452406453d400f8016003c1988148801f002c02593b50055002e609801b0042002c5ea8017093e00449968161001e127200bc0150036013403980210192007c0248027076a00c2005c01500e6006c02680210192007c00b8f1500520ed400580490063005475b8fcd0b6e0412005c021002e3c5401483a10036002c02680c9063e127c011868903d620d40ea80048053006c00580c9009a009c24f81af0009009e00a80c900e612d400d804d004d005e00a8021019201cc25a801b009a058400b80278092040c7594017802e00540048c130042006c24f932d063e058403984b5009a032400f8047004e010401f81eb050e094c37a9001008a061c038834f1ee5009e609932d106a00a2010cc13007a0324086401b8012006c013802105461a049488036804f00c4010c009003600cc19d8681003a0c7c010847d05b650948d685c106a1008600d801d0066019c91e840500b1007600491eb00ed006e00d8f1500122f5400d8011067603042a4862123d605e439f80cf064a15e40b78257057a0b0c1a787c100d206ac4908cdb01a2007402e806307da01ba00dc01b03a603cc013401b80120cec029801b0c420c7c06082db02360d4416d831f004210149178a06803700240b0801b019e09642bc839d093a1e7c08d8683245e1ae402c923705a901de00486210a920c9412040118022005400480e3115500be55b9019145d007e00a801f203200ba006c00d276a01da025c04b0291005e813801680fb0e2c9f2407b99b60d3c6724079811233fa00bc16102ca0e0c10b9061109202da009c0b506e2037a002c0050025001e003801680ef063c0a640218042005a00dc01b002d0146002805080eb001403d4071800a1802037c099002d01b650c801680d74e5c00b40658476005a031c0051e110186735801680bf2fac00b405d831e419a02dc0050c39015e041801680ab036c00b404f81ba005a017c00515f1007e0028a3a802b001400a800915ed00560648009002a00bc0c980cf2782007c2f08017147a2bfc56993b1154500be00b8009147a) (q (ReplayFast.packedGroup 4 0x400180071216002c004834f034d000600a807302ee001c064823902c20044091819303ae000408c8a3102aa2b1a004c00b00d9001e19d80050192003c004800d05b601646ed8013000a002c2ca8159000d004e0fb93e2801b005403984b5000a002c00c801700360d3c004c015001e01cc25a833b05aa005c00482c5003e13f4010805714d61a6c130879501ca29cc22a811702c201f2004c009002a01cc00b800510de003431080491d55003e00982d5002a004c0078073096a001400b801f09fa008402b8a6b0d3609843ca80e514e6115408b8161093600747594021800a002c6c4401f800a03240058a2900ae35fa009c00f00260d3c00a8073002e12d4002800b0037360475381591d4a013c02a8deb0006390a00bc0c90205004e00a8009001e01cc25a833b000a002c18f849f05b6093c0f7801724a2415c15e862d00264a8402b8bfd0441005e002849f00b2160416d81ef049e0c7c064800b019e1aa40fc801700360ad400f806502b2018200fc94d011e02e200dc00b0db601ec0ac8064802f002419d910700f23c3a007c015000a002c16282d9001e005c00c831f140e004c06781f9012e069a00cc01505ae0b645354017800a002c0b0839a8027005403980c9002d003e162833b10de0b54006c01505ae01cc064802e800b) (ReplayFast.packedGroup 1 0xb280050016000c00081a68007000c00381610245000e002800b0b2a0006000800b069e01aa000c0050192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32128 : (runProg 6 (evenMask 217) (s32128,get4 s32128 0) p32128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h96 h100 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R Z4847 u72 72),Z1140,Z1140⟩,⟨Z1974,Z5989,Z1974,Z1974⟩,⟨Z2770,(R Z6947 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z153,Z3866,Z153,Z153⟩,⟨Z1354,(R (R Z5209 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2211,Z6256,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z7177,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4237 u15 15) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1491 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6541,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3054,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z906,Z4694,Z906,Z906⟩,⟨(R Z1791 u39 39),(R Z5570 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6753,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,(R Z4899 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2024 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2786,(R Z6977 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z261,(R Z3980 u72 72),Z261,Z261⟩,⟨Z1389,(R (R Z5231 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,⟨Z2968,(R Z7231 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4288 u84 84) u106 106),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5351 u84 84),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2420 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3086,Z7532,Z3086,Z3086⟩⟩,⟨⟨Z962,(R Z4754 u72 72),Z962,Z962⟩,⟨(R u100 Z1853 100),Z5645,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,(R (R Z7732 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,(R (R Z5072 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u103 (R u100 Z2057 100) 103),(R (R Z6098 u64 64) u128 128),(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2822,(R Z7041 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z298,(R (R Z4124 u15 15) u79 79),Z298,Z298⟩,⟨Z1411,(R (R Z5253 u15 15) u79 79),Z1411,Z1411⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6449 u24 24),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3000,Z7313,Z3000,Z3000⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4444 u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5403 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7570 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1005,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1005,Z1005⟩,⟨(R u100 Z1870 100),Z5805,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2654 u36 36),Z6832,(R Z2654 u36 36),(R Z2654 u36 36)⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6200,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7110 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4196 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 Z1452 96),(R (R (R Z5296 u15 15) u79 79) u106 106),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u109 Z2320 109),Z6498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,(R (R Z7387 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z722,Z4620,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5430,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6719 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,(R Z7645 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4806 u72 72) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1945,Z5854,Z1945,Z1945⟩,⟨Z2734,(R (R Z6900 u64 64) u128 128),Z2734,Z2734⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R Z4871 u72 72),Z1145,Z1145⟩,⟨(R u103 Z2006 103),Z5996,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2774,Z6952,Z2774,Z2774⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1358,(R (R Z5216 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2219,Z6276,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z7183,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R (R Z4243 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z5323 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3061,Z7516,Z3061,Z3061⟩⟩,⟨⟨Z927,Z4704,Z927,Z927⟩,⟨(R u100 Z1799 100),Z5582,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2576 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3333,(R (R Z7704 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z6048,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2796,Z6984,Z2796,Z2796⟩⟩,⟨⟨Z269,(R Z4016 u72 72),Z269,Z269⟩,⟨Z1395,(R (R Z5235 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z6406,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2979,Z7243,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z567 12),(R Z4303 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1532 93),(R Z5360 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),Z6632,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3093,(R (R Z7545 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z984 u84 84),(R Z4763 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1858 100),Z5699,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3385,(R (R Z7762 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z5081 u84 84) u106 106),Z1254,Z1254⟩,⟨(R u103 (R u100 Z2062 100) 103),Z6144,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨(R u103 Z2830 103),Z7082,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z306,Z4140,Z306,Z306⟩,⟨(R u12 Z1416 12),(R (R Z5257 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),(R Z6460 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3009,Z7323,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4468,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5408 u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2507 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3179 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4784 u72 72) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5811,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2665,(R (R Z6855 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,(R (R Z7832 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1333,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1333,Z1333⟩,⟨Z2152,Z6216,Z2152,Z2152⟩,⟨Z2873,Z7120,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4204 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R (R Z5300 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,(R (R Z7397 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1734 u36 36),Z5476,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2528 49),Z6725,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),(R Z7661 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1122,(R Z4811 u72 72),Z1122,Z1122⟩,⟨Z1949,Z5956,Z1949,Z1949⟩,⟨Z2745,(R Z6905 u24 24),Z2745,Z2745⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R Z4875 u72 72),Z1167,Z1167⟩,⟨(R u103 Z2012 103),Z6004,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2778,Z6957,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R (R Z5220 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2225,(R (R Z6289 u64 64) u128 128),Z2225,Z2225⟩,⟨Z2947,Z7205,Z2947,Z2947⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4251 u15 15) u79 79),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1499 93),(R Z5339 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R (R Z6566 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3068,Z7520,Z3068,Z3068⟩⟩,⟨⟨(R Z931 u84 84),Z4719,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1810 103),Z5593,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),Z6770,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3341,Z7710,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R Z5061 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2045,Z6064,Z2045,Z2045⟩,⟨(R Z2812 u39 39),(R (R Z7000 u64 64) u128 128),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z290,(R Z4031 u72 72),Z290,Z290⟩,⟨Z1402,(R (R Z5242 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z2990,(R (R Z7271 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z574 12),(R Z4344 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1536 93),(R Z5386 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6644,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3100 u128 128),(R (R Z7551 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z991,(R (R (R Z4769 u15 15) u72 72) u79 79),Z991,Z991⟩,⟨(R u100 Z1862 100),Z5707,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2626,(R Z6821 u24 24),Z2626,Z2626⟩,⟨Z3395,(R (R Z7795 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5106,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,(R (R Z6166 u64 64) u128 128),Z2070,Z2070⟩,⟨Z2840,Z7086,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z342 103),(R Z4164 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1423 12),(R (R Z5281 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2312 45),(R Z6472 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3023,Z7345,Z3023,Z3023⟩⟩,⟨⟨(R Z693 u16 16),(R Z4596 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5413 u84 84),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,(R Z7633 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4792 u72 72) u84 84) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5841 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2676 u84 84),(R (R Z6873 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3512,(R (R Z7847 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106),Z1342,Z1342⟩,⟨Z2159,Z6228,Z2159,Z2159⟩,⟨Z2885,Z7145,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4220 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R (R Z5304 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,⟨Z3045,Z7492,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1751 100),Z5494,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2549 113),(R Z6736 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3259 u128 128),(R Z7667 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1128,(R Z4825 u72 72),Z1128,Z1128⟩,⟨Z1962,Z5964,Z1962,Z1962⟩,⟨Z2753,(R (R Z6916 u64 64) u128 128),Z2753,Z2753⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),(R (R Z4887 u72 72) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),Z6016,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,Z6966,Z2782,Z2782⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1380,(R (R Z5226 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2237,(R Z6353 u24 24),Z2237,Z2237⟩,⟨Z2959,Z7213,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z522 12),(R Z4264 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1508 29),(R Z5347 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6574,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3078 u64 64),Z7525,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R u100 Z1849 100),(R Z5635 u106 106),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2590 49),Z6777,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,(R (R Z7722 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R (R Z5068 u15 15) u79 79),Z1198,Z1198⟩,⟨(R (R Z2052 u36 36) u39 39),Z6074,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2818,Z7022,Z2818,Z2818⟩⟩,⟨⟨(R Z294 u72 72),(R Z4044 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1407,(R (R Z5246 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u100 Z2273 100),Z6432,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z2996 u106 106),Z7307,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z581 12),Z4372,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1568 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),(R (R Z6652 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3104 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z998,(R (R (R Z4775 u15 15) u72 72) u79 79),Z998,Z998⟩,⟨(R u100 Z1866 100),(R Z5800 u106 106),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2649 u36 36),(R Z6826 u24 24),(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3451,Z7806,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),(R Z5158 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2090 45),(R Z6188 u24 24),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2852,Z7093,Z2852,Z2852⟩⟩,⟨⟨Z357,Z4184,Z357,Z357⟩,⟨(R u12 Z1433 12),(R (R (R Z5292 u15 15) u79 79) u106 106),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2316 109),(R Z6488 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3030,(R (R Z7361 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z710 80),Z4608,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5417 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6714,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),(R Z7638 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1091,(R (R Z4798 u72 72) u84 84),Z1091,Z1091⟩,⟨Z1936,(R Z5848 u106 106),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6887,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3856,Z139,Z139⟩,⟨Z1348,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1348,Z1348⟩,⟨Z2197,(R (R Z6232 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2891 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4232 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1487 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3049,(R Z7503 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z897,Z4680,Z897,Z897⟩,⟨(R (R Z1786 u36 36) u39 39),Z5501,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1134,(R Z4836 u72 72),Z1134,Z1134⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨Z2763,Z6924,Z2763,Z2763⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1142,(R Z4848 u72 72),Z1142,Z1142⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨Z2771,Z6948,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z158 12),Z3868,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1355,(R (R Z5210 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2212,Z6268,Z2212,Z2212⟩,⟨(R u113 Z2927 113),Z7178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4239 u15 15) u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1492 93),(R Z5318 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6544,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3055,Z7512,Z3055,Z3055⟩⟩,⟨⟨Z907,Z4696,Z907,Z907⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z5571 u106 106),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2558 113),Z6756,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R Z4900 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2025 103),Z6030,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,(R Z6979 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z262,(R (R (R Z3983 u15 15) u72 72) u79 79),Z262,Z262⟩,⟨Z1390,(R (R Z5232 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2242,(R (R Z6398 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2970,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4292 u84 84),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5357 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6626 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3087,Z7533,Z3087,Z3087⟩⟩,⟨⟨Z979,(R Z4755 u72 72),Z979,Z979⟩,⟨(R u100 Z1854 100),Z5675,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2605 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3380,(R (R Z7740 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1236 96),(R Z5073 u84 84),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2058 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2823 103),Z7042,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4132,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1412,(R (R Z5254 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R Z6451 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3005,Z7314,Z3005,Z3005⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4451,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1592 93),(R Z5404 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),Z6676,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7572 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1009,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1009,Z1009⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨Z2659,Z6834,Z2659,Z2659⟩,⟨Z3458,(R (R Z7826 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,(R Z5173 u106 106),Z1328,Z1328⟩,⟨(R Z2133 u106 106),Z6208,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2867,(R Z7111 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4200 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R (R Z5297 u15 15) u79 79) u106 106),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z6500,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R (R Z7391 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4651 u106 106),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6720,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4808 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1946,Z5857,Z1946,Z1946⟩,⟨Z2736,Z6901,Z2736,Z2736⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R Z4872 u72 72),Z1146,Z1146⟩,⟨(R u103 Z2009 103),Z5998,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2775,Z6953,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z5217 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R u113 Z2939 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4244 u15 15) u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5327 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3062,Z7517,Z3062,Z3062⟩⟩,⟨⟨Z928,Z4709,Z928,Z928⟩,⟨(R u100 Z1800 100),Z5584,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2577 49),Z6766,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3335,Z7705,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z5058 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z6052,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,Z6985,Z2802,Z2802⟩⟩,⟨⟨Z270,(R (R Z4023 u72 72) u106 106),Z270,Z270⟩,⟨Z1396,(R (R Z5238 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2248,Z6408,Z2248,Z2248⟩,⟨Z2983,Z7245,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z568 12),(R Z4308 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1533 93),(R Z5362 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6636,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3094,Z7546,Z3094,Z3094⟩⟩,⟨⟨(R Z985 u84 84),(R Z4764 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1859 100),Z5701,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2615 113),Z6812,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3390,(R (R Z7775 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z5083 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),Z6152,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2832 103),(R Z7083 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4143,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1417,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1417,Z1417⟩,⟨(R u45 Z2303 45),(R Z6464 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,(R (R Z7331 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5409 u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z4785 u72 72) u84 84),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5838 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u100 Z2666 100),Z6856,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3498,(R (R Z7836 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1335,Z1335⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨Z2878,Z7121,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4207 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6512,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,(R Z7489 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1735 u36 36),(R Z5489 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2530 49),Z6726,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,(R Z7664 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z1124,(R Z4812 u72 72),Z1124,Z1124⟩,⟨Z1950,Z5958,Z1950,Z1950⟩,⟨Z2748,Z6906,Z2748,Z2748⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),(R (R Z4883 u72 72) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2013 103),Z6006,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2779,(R (R Z6958 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5221 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2229,(R (R Z6290 u64 64) u128 128),Z2229,Z2229⟩,⟨Z2949,Z7206,Z2949,Z2949⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4252 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1505 29),(R Z5343 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z6567 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3072,(R (R Z7521 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z932 u84 84),Z4720,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1846 100),Z5621,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3351,(R (R Z7711 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,(R (R Z5064 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2046,Z6068,Z2046,Z2046⟩,⟨Z2815,Z7009,Z2815,Z2815⟩⟩,⟨⟨Z291,(R Z4032 u72 72),Z291,Z291⟩,⟨Z1403,(R (R Z5243 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u12 Z2255 12),Z6424,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2993 u106 106),Z7275,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z575 12),Z4356,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1553,(R Z5387 u84 84),Z1553,Z1553⟩,⟨(R u80 Z2468 80),Z6648,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3101 u128 128),Z7552,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z992,(R (R (R Z4770 u15 15) u72 72) u79 79),Z992,Z992⟩,⟨(R u100 Z1863 100),(R Z5796 u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2628,(R Z6822 u24 24),Z2628,Z2628⟩,⟨Z3399,Z7797,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),(R Z5108 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u100 Z2073 100),Z6172,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2841,Z7088,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z345 103),Z4171,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1427 12),(R (R Z5282 u15 15) u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2313 109),(R Z6476 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3026,Z7346,Z3026,Z3026⟩⟩,⟨⟨(R Z694 u16 16),Z4600,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1659,(R Z5414 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3201,(R Z7635 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4795 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z5844 u106 106),Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3527,(R (R Z7848 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1343,Z1343⟩,⟨Z2161,(R (R Z6229 u64 64) u128 128),Z2161,Z2161⟩,⟨(R Z2887 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3046,Z7494,Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4671 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1754 100),Z5496,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2550 113),Z6737,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3260 u128 128),(R Z7668 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1131,(R Z4826 u72 72),Z1131,Z1131⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨Z2754,Z6918,Z2754,Z2754⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1175,(R (R Z4888 u72 72) u106 106),Z1175,Z1175⟩,⟨(R u103 Z2021 103),Z6020,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2783,(R Z6971 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1382,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1382,Z1382⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨Z2962,(R (R Z7214 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z554,(R Z4268 u84 84),Z554,Z554⟩,⟨(R u29 Z1509 29),(R Z5348 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6592,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3080,Z7528,Z3080,Z3080⟩⟩,⟨⟨Z941,(R (R (R Z4751 u15 15) u72 72) u79 79),Z941,Z941⟩,⟨(R u100 Z1850 100),Z5638,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2591 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,(R (R Z7726 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,(R (R Z5069 u15 15) u79 79),Z1199,Z1199⟩,⟨(R (R Z2053 u36 36) u39 39),Z6076,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u103 Z2819 103),(R (R Z7026 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4047 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1408,(R (R Z5249 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2274,Z6440,Z2274,Z2274⟩,⟨(R Z2997 u106 106),Z7309,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z585 12),Z4388,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5398 u84 84) u106 106),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u80 Z2479 80),Z6656,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7565 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z999,(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106),Z999,Z999⟩,⟨(R u100 Z1867 100),Z5802,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2651 u36 36),(R Z6827 u24 24),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3452,(R (R Z7811 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨Z2107,Z6190,Z2107,Z2107⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z360,Z4188,Z360,Z360⟩,⟨(R u96 Z1440 96),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2317 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,(R (R Z7369 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z711 80),Z4612,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6715,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3207 u128 128),(R Z7639 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1095,(R Z4799 u72 72),Z1095,Z1095⟩,⟨Z1937,(R Z5849 u106 106),Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z6889 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1349,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1349,Z1349⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨(R Z2892 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4234 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1488 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6533,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3050,(R Z7505 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z898,Z4684,Z898,Z898⟩,⟨(R (R Z1787 u36 36) u39 39),Z5527,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2554 113),Z6748,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3318,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1135,(R Z4840 u72 72),Z1135,Z1135⟩,⟨Z1971,(R Z5984 u24 24),Z1971,Z1971⟩,⟨Z2764,Z6927,Z2764,Z2764⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1143,(R (R Z4869 u72 72) u106 106),Z1143,Z1143⟩,⟨Z1976,Z5993,Z1976,Z1976⟩,⟨Z2772,Z6949,Z2772,Z2772⟩⟩,⟨⟨(R Z164 u36 36),Z3873,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1356,(R (R Z5213 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z7180,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R (R Z4240 u15 15) u79 79),Z478,Z478⟩,⟨(R u93 Z1493 93),(R Z5321 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3056,Z7513,Z3056,Z3056⟩⟩,⟨⟨Z908,Z4700,Z908,Z908⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5578,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2574,Z6757,Z2574,Z2574⟩,⟨Z3327,Z7692,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R Z4901 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2026 103),Z6036,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2792,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z263,(R (R (R Z3984 u15 15) u72 72) u79 79),Z263,Z263⟩,⟨Z1391,(R (R Z5233 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2243,(R (R Z6400 u64 64) u128 128),Z2243,Z2243⟩,⟨Z2973,Z7240,Z2973,Z2973⟩⟩,⟨⟨(R Z562 u76 76),(R Z4296 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5358 u84 84),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2435,(R (R Z6628 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3088,Z7535,Z3088,Z3088⟩⟩,⟨⟨Z980,(R Z4756 u72 72),Z980,Z980⟩,⟨(R u100 Z1855 100),(R Z5688 u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2612 113),(R Z6806 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3382,(R (R Z7747 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1242 96),(R Z5075 u84 84),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2059 103),Z6120,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2827 103),Z7054,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1413,(R (R Z5255 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z6452 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3006,Z7315,Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5405 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6680,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z4782 u15 15) u72 72) u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u45 Z1880 45),Z5808,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u100 Z2660 100),Z6837,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3488,(R (R Z7829 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,(R Z5174 u106 106),Z1329,Z1329⟩,⟨Z2150,Z6210,Z2150,Z2150⟩,⟨Z2870,(R Z7112 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4201 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R (R Z7394 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4652 u106 106),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6721,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3233 u64 64),(R (R (R Z7659 u24 24) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4809 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1947,Z5871,Z1947,Z1947⟩,⟨Z2742,Z6903,Z2742,Z2742⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,(R Z4873 u72 72),Z1147,Z1147⟩,⟨(R u103 Z2010 103),Z6001,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2776,Z6955,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z5218 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2222,Z6284,Z2222,Z2222⟩,⟨Z2942,Z7202,Z2942,Z2942⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4247 u15 15) u79 79),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),(R Z5337 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6564,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3066,Z7518,Z3066,Z3066⟩⟩,⟨⟨Z929,Z4712,Z929,Z929⟩,⟨(R u103 Z1808 103),Z5585,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),(R Z6767 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,Z7706,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R (R Z5059 u15 15) u79 79),Z1190,Z1190⟩,⟨Z2030,(R Z6056 u24 24),Z2030,Z2030⟩,⟨Z2809,Z6987,Z2809,Z2809⟩⟩,⟨⟨Z281,(R (R Z4024 u72 72) u106 106),Z281,Z281⟩,⟨Z1400,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z6412,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2985,(R (R Z7247 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z569 12),(R Z4312 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1534 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6638,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3098,Z7548,Z3098,Z3098⟩⟩,⟨⟨(R Z986 u84 84),(R Z4765 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1860 100),Z5704,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2616 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R (R Z7781 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1278,Z5088,Z1278,Z1278⟩,⟨(R u100 Z2067 100),Z6160,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u103 Z2833 103),Z7084,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4144,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u12 Z1421 12),(R (R Z5279 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2305 45),(R Z6468 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,(R Z7336 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5410 u84 84),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4787 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5839 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u100 Z2668 100),(R (R Z6862 u64 64) u128 128),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3505,(R (R Z7841 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1337,Z1337⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨Z2879,Z7122,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4208 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z7490,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4663 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5490 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2531 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3255,(R Z7665 u24 24),Z3255,Z3255⟩⟩,⟨⟨Z1125,(R Z4817 u72 72),Z1125,Z1125⟩,⟨Z1953,Z5960,Z1953,Z1953⟩,⟨Z2749,Z6909,Z2749,Z2749⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1170 u24 24),(R (R Z4885 u72 72) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2015 103),Z6008,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2780,Z6960,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R (R Z5222 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2235,(R (R Z6292 u64 64) u128 128),Z2235,Z2235⟩,⟨Z2952,Z7208,Z2952,Z2952⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4253 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1506 29),(R (R Z5345 u84 84) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3075 u64 64),Z7522,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4724,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5633 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2588 49),Z6772,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,Z7712,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1196,Z1196⟩,⟨Z2050,Z6070,Z2050,Z2050⟩,⟨(R u103 Z2816 103),(R (R Z7015 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z292,(R Z4036 u72 72),Z292,Z292⟩,⟨Z1404,(R (R Z5244 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u12 Z2258 12),Z6426,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2994,(R (R Z7277 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z579 12),Z4360,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1564 29),(R Z5388 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),(R (R Z6650 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3102,Z7555,Z3102,Z3102⟩⟩,⟨⟨Z993,(R (R (R Z4771 u15 15) u72 72) u79 79),Z993,Z993⟩,⟨(R u100 Z1864 100),(R Z5798 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2633,(R Z6823 u24 24),Z2633,Z2633⟩,⟨Z3433,Z7801,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨Z2843,Z7089,Z2843,Z2843⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4176,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1428,(R (R Z5283 u15 15) u79 79),Z1428,Z1428⟩,⟨(R u109 Z2314 109),(R Z6480 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,Z7348,Z3028,Z3028⟩⟩,⟨⟨(R Z695 u16 16),Z4602,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3202,(R Z7636 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4796 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1930,(R Z5845 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z6884,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3528,(R (R Z7851 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1344,Z1344⟩,⟨Z2162,(R (R Z6230 u64 64) u128 128),Z2162,Z2162⟩,⟨(R Z2888 u128 128),(R (R Z7157 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6528,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3047,(R (R Z7500 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z883,(R Z4672 u106 106),Z883,Z883⟩,⟨(R Z1763 u106 106),Z5499,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3261 u128 128),(R Z7669 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1132,(R (R Z4831 u72 72) u106 106),Z1132,Z1132⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨Z2755,(R Z6920 u24 24),Z2755,Z2755⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1177,(R Z4894 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2022 103),Z6024,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2784,(R Z6974 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z249,Z3885,Z249,Z249⟩,⟨Z1383,(R (R Z5229 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨Z2963,(R Z7227 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z558,(R Z4277 u84 84),Z558,Z558⟩,⟨(R u29 Z1510 29),(R Z5349 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3081,Z7529,Z3081,Z3081⟩⟩,⟨⟨Z959,(R (R Z4752 u72 72) u84 84),Z959,Z959⟩,⟨(R u100 Z1851 100),Z5640,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,(R (R Z7729 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R (R Z5070 u15 15) u79 79),Z1200,Z1200⟩,⟨(R (R Z2055 u36 36) u39 39),Z6080,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2820,(R (R Z7030 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z296 u72 72),(R Z4048 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1409,Z1409⟩,⟨(R u100 Z2276 100),(R (R Z6446 u64 64) u128 128),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z2998 u106 106),Z7310,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4408,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5400 u84 84) u106 106),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R Z2482 u128 128),Z6664,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7566 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1003,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1003,Z1003⟩,⟨(R u100 Z1868 100),Z5803,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2652 u36 36),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2652 u36 36),(R Z2652 u36 36)⟩,⟨Z3454,(R (R Z7816 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7095 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z366,(R (R (R Z4190 u15 15) u79 79) u84 84),Z366,Z366⟩,⟨Z1443,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1443,Z1443⟩,⟨(R u109 Z2318 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,(R (R Z7376 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z712 80),Z4616,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6717,Z2522,Z2522⟩,⟨(R Z3208 u128 128),(R Z7641 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1114,(R Z4800 u72 72),Z1114,Z1114⟩,⟨Z1940,(R Z5850 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6890,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3860,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1350,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1350,Z1350⟩,⟨Z2209,Z6250,Z2209,Z2209⟩,⟨Z2893,Z7174,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4235 u15 15) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1489 93),(R (R Z5310 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6536,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3051,(R Z7506 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z904,Z4688,Z904,Z904⟩,⟨(R (R Z1788 u36 36) u39 39),Z5554,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2555 113),Z6750,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3319,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1137,(R (R Z4842 u72 72) u106 106),Z1137,Z1137⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨Z2768,(R (R Z6931 u64 64) u128 128),Z2768,Z2768⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1144,(R Z4870 u72 72),Z1144,Z1144⟩,⟨(R u103 Z2004 103),Z5994,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2773,Z6950,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3874,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1357,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1357,Z1357⟩,⟨Z2218,Z6272,Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z7181,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R (R Z4241 u15 15) u79 79),Z491,Z491⟩,⟨(R u93 Z1494 93),(R Z5322 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6552,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3060,Z7515,Z3060,Z3060⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5580,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2575,Z6759,Z2575,Z2575⟩,⟨Z3331,(R (R Z7696 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1184,(R Z4903 u72 72),Z1184,Z1184⟩,⟨(R u103 Z2027 103),Z6046,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2794,Z6982,Z2794,Z2794⟩⟩,⟨⟨Z267,(R Z3992 u72 72),Z267,Z267⟩,⟨Z1394,(R (R Z5234 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2245,(R Z6404 u24 24),Z2245,Z2245⟩,⟨Z2976,Z7241,Z2976,Z2976⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4300 u84 84),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),(R Z5359 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),Z6630,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3092,(R (R Z7538 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4761 u72 72) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1856 100),Z5698,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3384,(R (R Z7753 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5079 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6138,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u103 Z2829 103),(R (R Z7067 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z303,Z4139,Z303,Z303⟩,⟨Z1415,(R (R Z5256 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u45 Z2299 45),(R Z6456 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3008,(R (R Z7319 u64 64) u128 128),Z3008,Z3008⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4456,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5407 u84 84),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2506 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,(R (R Z7587 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z4783 u15 15) u72 72) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1894 u39 39),Z5809,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u100 Z2662 100),(R (R Z6838 u64 64) u128 128),(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3489,(R (R Z7831 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1330,Z1330⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨Z2872,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z406,(R (R Z4203 u15 15) u79 79),Z406,Z406⟩,⟨(R u29 Z1469 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R (R Z7396 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4655 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1733 u36 36),Z5449,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2527 49),Z6723,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3234 u64 64),(R Z7660 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4810 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨Z2743,Z6904,Z2743,Z2743⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R Z4874 u72 72),Z1148,Z1148⟩,⟨(R u103 Z2011 103),Z6002,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2777,Z6956,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R (R Z5219 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2223,Z6288,Z2223,Z2223⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4248 u15 15) u79 79),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1498 93),(R Z5338 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),(R (R Z6565 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3067,Z7519,Z3067,Z3067⟩⟩,⟨⟨(R Z930 u84 84),Z4716,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1809 103),Z5586,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6768,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7707,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,(R (R Z5060 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2044,Z6062,Z2044,Z2044⟩,⟨(R Z2810 u39 39),(R (R Z6991 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z282,(R Z4028 u72 72),Z282,Z282⟩,⟨Z1401,(R (R Z5241 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u12 Z2252 12),Z6416,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2987,(R (R Z7264 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z573 12),Z4336,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1535 93),(R Z5384 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6640,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3099 u128 128),Z7550,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z988,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z988,Z988⟩,⟨(R u100 Z1861 100),Z5706,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2617 113),(R Z6818 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3394,(R (R Z7790 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u100 Z2068 100),Z6164,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2835,Z7085,Z2835,Z2835⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4156,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1422,(R (R Z5280 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u45 Z2306 45),(R Z6470 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4595 u106 106),Z671,Z671⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5412 u84 84),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2511 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4790 u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5840 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u100 Z2671 100),(R (R Z6868 u64 64) u128 128),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3506,(R (R Z7842 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1341,Z1341⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨Z2882,(R (R Z7127 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4219 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1475 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z6518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z7491,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1750 100),(R Z5493 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2532 49),Z6734,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3258 u128 128),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1127,(R Z4824 u72 72),Z1127,Z1127⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2750,Z6910,Z2750,Z2750⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),(R (R Z4886 u72 72) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2016 103),Z6012,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2781,Z6961,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,(R (R Z5223 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨Z2958,Z7209,Z2958,Z2958⟩⟩,⟨⟨Z512,(R Z4256 u84 84),Z512,Z512⟩,⟨(R u29 Z1507 29),(R Z5346 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6573,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3077 u64 64),Z7524,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z934,Z4728,Z934,Z934⟩,⟨(R u100 Z1848 100),(R Z5634 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2589 49),Z6774,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3353,(R (R Z7717 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R (R Z5067 u15 15) u79 79),Z1197,Z1197⟩,⟨(R (R Z2051 u36 36) u39 39),Z6072,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2817,(R (R Z7021 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z293,(R Z4040 u72 72),Z293,Z293⟩,⟨Z1406,(R (R Z5245 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u12 Z2261 12),Z6428,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2995 u106 106),(R (R Z7291 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4364,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1566 29),(R Z5389 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2474 80),(R (R Z6651 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3103 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z997,(R (R (R Z4772 u15 15) u72 72) u79 79),Z997,Z997⟩,⟨(R u100 Z1865 100),(R Z5799 u106 106),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2646,(R Z6824 u24 24),Z2646,Z2646⟩,⟨Z3434,(R (R Z7802 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6184,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z7091,Z2846,Z2846⟩⟩,⟨⟨Z354,Z4180,Z354,Z354⟩,⟨(R u12 Z1429 12),(R (R Z5284 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2315 109),(R Z6484 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,(R (R Z7352 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z708 80),Z4604,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5416 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R Z7637 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,(R Z5847 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6885,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3530,(R (R Z7852 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1347,Z1347⟩,⟨Z2189,(R (R Z6231 u64 64) u128 128),Z2189,Z2189⟩,⟨(R Z2890 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z455,(R (R Z4231 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1486 93),(R (R Z5307 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3048,(R Z7501 u24 24),Z3048,Z3048⟩⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6746,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R Z7670 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z1133,(R Z4835 u72 72),Z1133,Z1133⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨Z2762,Z6921,Z2762,Z2762⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1178,(R Z4898 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2023 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2785,(R Z6975 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z255,Z3958,Z255,Z255⟩,⟨Z1388,(R (R Z5230 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2240,Z6378,Z2240,Z2240⟩,⟨Z2965,(R Z7230 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4280 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5350 u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6599 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3082,(R (R Z7530 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z960,(R Z4753 u72 72),Z960,Z960⟩,⟨(R u100 Z1852 100),Z5644,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2603 113),(R Z6794 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3373,(R (R Z7731 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1229 96),(R (R Z5071 u15 15) u79 79),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2056 u36 36),Z6084,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u103 Z2821 103),Z7039,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4123 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1410,(R (R Z5252 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u100 Z2285 100),(R (R Z6448 u64 64) u128 128),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z2999,Z7311,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4416,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5401 u84 84) u106 106),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2490 49),Z6668,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7567 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1004,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1004,Z1004⟩,⟨(R u100 Z1869 100),Z5804,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2653 u36 36),Z6831,(R Z2653 u36 36),(R Z2653 u36 36)⟩,⟨Z3455,(R (R Z7822 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z5161,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6196,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7107 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4192 u15 15) u79 79) u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 Z1446 96),(R (R (R Z5295 u15 15) u79 79) u106 106),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,(R (R Z7382 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z713 80),Z4619,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5428,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6718,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3209,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4804 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨Z2731,Z6894,Z2731,Z2731⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3861,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1353,(R (R Z5208 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R Z7176 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4236 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1490 93),(R (R Z5311 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6538,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R Z7507 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z905,Z4692,Z905,Z905⟩,⟨(R Z1789 u36 36),(R Z5567 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2556 113),(R Z6752 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3320,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨Z1139,(R Z4845 u72 72),Z1139,Z1139⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨Z2769,Z6946,Z2769,Z2769⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32128 ok32128)
