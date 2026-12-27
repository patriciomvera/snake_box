import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s33314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 105563719991326) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668971721) (lf 1008923977697722454) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 972854491232108556) (lf 16577781927) (lf 16577781927))) (node (node (lf 145136138895364) (lf 3228009) (lf 145136138895364) (lf 145136138895364)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 891797947766325260) (lf 14295916691) (lf 14295916691)) (lf 17114718383)) (node (node (lf 1171593) (lf 15033172035) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 954873082634993692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 936833944711200790) (lf 761931) (lf 761931)) (lf 140204310421719)) (node (node (lf 1269899) (lf 918829992434565166) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 783720898397323308) (lf 12685058205) (lf 12685058205)) (node (lf 1843417) (lf 138003205521476) (lf 1843417) (lf 1843417)) (lf 2040001))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 1376334) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 129752774959212) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241481) (lf 7674584207470803320854) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 3211639) (lf 5033287691) (lf 5033287691)) (node (lf 3691421747) (lf 14228717652) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716114) (lf 1130484879860072462) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 7852679219)) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 109961766617118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16712130777)) (node (node (lf 14966579343) (lf 13423108174) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 1135001672419491884) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1062958374113345606) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 85221278515208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792429613) (lf 9076861025044543668262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112710479093899) (lf 3408255) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 2031694) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 1130531059349127182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905641320629)) (node (node (lf 954848892909928580) (lf 1135014319085289502) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516123) (lf 98967321428020) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 137999849914406) (lf 14832803997) (lf 14832803997)) (lf 2056315)) (node (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130534362313244752) (lf 7852630117) (lf 7852630117)) (lf 3162391))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 846771849111306380) (lf 100067638165556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 1107970729612066824) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 9076861052532334362712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 11677319203) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 139654889193596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189121973370964) (lf 1130522263658627092) (lf 189121973370964) (lf 189121973370964)) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 16644595880) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 1008918477992099916) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130512370469748792) (lf 15101321431) (lf 15101321431)) (lf 69826975227999)) (node (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 1144024268729729078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 1108013062084804712) (lf 7047274567) (lf 7047274567)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 127005338427527) (lf 116558836432926) (lf 127005338427527) (lf 127005338427527)) (node (lf 972891882211819656) (lf 139654621364350) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 197919140266084) (lf 7674512145478718750734) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 17716813830) (lf 3195245) (lf 17716813830) (lf 17716813830)) (node (lf 855780147877691534) (lf 139650191573046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 972862741059141644) (lf 1744981) (lf 1744981)) (lf 16040960209)) (node (node (lf 14026907785) (lf 2031811) (lf 14026907785) (lf 14026907785)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635)) (lf 140204310323383)) (node (node (lf 10478164998020038606868) (lf 963877534318641198) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 918844286689706028) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 138004547862596) (lf 827459) (lf 827459)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 2031784) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016073) (lf 7674674287159932289060) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 16913072252) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1130493675953225742) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443662547)) (node (node (lf 46731190509587) (lf 107212853329948) (lf 46731190509587) (lf 46731190509587)) (node (lf 171528109367350) (lf 109962706878508) (lf 171528109367350) (lf 171528109367350)) (node (lf 8389402717) (lf 1130517866685792292) (lf 8389402717) (lf 8389402717)) (lf 136905775325369)) (node (node (lf 1581215) (lf 117661167280214) (lf 1581215) (lf 1581215)) (node (lf 12819226783) (lf 9371954890327439704108) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1130537660177088582) (lf 1892547) (lf 1892547)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3195219) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 98967723868206) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523106831) (lf 936833943771676680) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429720636300764741676) (lf 972891874627551300) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11611119757) (lf 3539327) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740181) (lf 16644735060) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1098963530759962638) (lf 119311441649815) (lf 119311441649815)) (lf 139104933028053)) (node (node (lf 954862087519248516) (lf 95668787241006) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548459) (lf 1135007172930797622) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 1130517866820010022) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089211)) (node (node (lf 10773348923200854310916) (lf 16644595790) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 9371954891426951331886) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1130531064315183192) (lf 7852564517) (lf 7852564517)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 12080234548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712333) (lf 698139315498287116) (lf 1712333) (lf 1712333)) (lf 69826438324303)) (node (node (lf 9961593105864873598982) (lf 12214255651) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424645268) (lf 7527046286976412385308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1130533258775068692) (lf 123709622509769) (lf 123709622509769)) (lf 65428660084791)) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 123156577386574) (lf 4362575917) (lf 4362575917)) (node (lf 1144037465621446814) (lf 1044936279022436408) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14093884496544365527102)) (node (node (lf 8412526037914533249156) (lf 10469621788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 1008911876090347584) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1099008061853302892) (lf 7449927719) (lf 7449927719)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 138549069316126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044953874766045320) (lf 1144037459110920270) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 24160051302) (lf 7969885230639977381902) (lf 24160051302) (lf 24160051302))) (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 116561118134336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 1062934733606715404) (lf 64327135158293) (lf 64327135158293)) (lf 1941737)) (node (node (lf 1204243) (lf 17046683683) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 9371954881531346681884) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (lf 9372063017957968232630)) (node (node (lf 14832345237) (lf 109964250579008) (lf 14832345237) (lf 14832345237)) (node (lf 4362592287) (lf 1135017068803883052) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 138005219033156) (lf 942187) (lf 942187)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 98967589650476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 698140414741495816) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 8560226089090658467876) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254355) (lf 85221681168398) (lf 65426915254355) (lf 65426915254355)) (lf 2007157)) (node (node (lf 99516339626131) (lf 1144021518205829148) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719529) (lf 109962841096238) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 1062939682415673380) (lf 6241820701) (lf 6241820701)) (lf 136905641238745)) (node (node (lf 1843357) (lf 138551888470140) (lf 1843357) (lf 1843357)) (node (lf 4362592313) (lf 8265006131814288850990) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 972891879123910736) (lf 1990851) (lf 1990851)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 4094009357) (lf 112161863598126) (lf 4094009357) (lf 4094009357)) (node (lf 43435743043599) (lf 1044920334828765192) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 7969930297422576746566) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 16644751446) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 1130485979774369812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664461525)) (node (node (lf 47832446984211) (lf 13423370408) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 13423149134) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1130531060959739942) (lf 8523620447) (lf 8523620447)) (lf 68727329366077)) (node (node (lf 95119098552453) (lf 1135024766928781398) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868503918561476612) (lf 9371810779537410097204) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241445) (lf 1130534362850115672) (lf 15638241445) (lf 15638241445)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 3154468879) (lf 16644472884) (lf 3154468879) (lf 3154468879)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (lf 69826438094895)) (node (node (lf 11745222791) (lf 13087801408) (lf 11745222791) (lf 11745222791)) (node (lf 34638441930775) (lf 9297933718055750565916) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762026697) (lf 1130538756333289492) (lf 136903762026697) (lf 136903762026697)) (lf 13798732086116386258998)) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 1135023665605214292) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 1130534360702631992) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089213)) (node (node (lf 10846928735012479320070) (lf 16644276252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 112163608445004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1108015258960576620) (lf 16040927463) (lf 16040927463)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 12080971828) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 85221547401228) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 7674584206371291693076) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812293645844612) (lf 3178869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 20401471532) (lf 138551351017536) (lf 20401471532) (lf 20401471532)) (node (lf 51132995510293) (lf 1098963530625744908) (lf 51132995510293) (lf 51132995510293)) (lf 130857723298000)) (node (node (lf 10134659219) (lf 107213659275292) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 900814494077648926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403)) (lf 16712130805)) (node (node (lf 10551960982613777399830) (lf 1135014321366990912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 548899) (lf 1130517868967493702) (lf 548899) (lf 548899)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 112161729380396) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298815690) (lf 747682759421771784) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 9076734923155465437220) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 936833944174329870) (lf 65426915254295) (lf 65426915254295)) (lf 68727329169461)) (node (node (lf 117108525670533) (lf 109962102816798) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998273120780468) (lf 1008901985317683246) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (lf 16712016057)) (node (node (lf 319523) (lf 112163272900684) (lf 319523) (lf 319523)) (node (lf 1581241) (lf 954873083842953262) (lf 1581241) (lf 1581241)) (node (lf 7315726437) (lf 1130531063778312272) (lf 7315726437) (lf 7315726437)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3342681) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 123156980039726) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1071941932593037320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 8707836094666878156880) (lf 16980484301) (lf 16980484301))) (node (node (lf 25840603750411) (lf 1376419) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 1130504671472320532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298276040563618513108)) (node (node (lf 10256777044238822162438) (lf 13087604814) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 16644636840) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (lf 14020088513050138345532)) (node (node (lf 125905424130181) (lf 11275567132) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 109963377229878) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611172) (lf 1071984265065775208) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 13423263798) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 828747552983023628) (lf 5839151123) (lf 5839151123)) (lf 13503584176538449985582)) (node (node (lf 783713206178758790) (lf 1597518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258007) (lf 9297978754052024352796) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117012018962530504) (lf 1130504671606538262) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204444672215)) (node (node (lf 253979) (lf 136352529481772) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 1144037461929738336) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 138001997414468) (lf 1843423) (lf 1843423)) (lf 2072825)) (node (node (lf 88859811120685952352403462) (lf 94568603549726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 139651399532622) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (lf 3309873))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 13423067166) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013001) (lf 1135024767264325718) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 7969930265536739541004) (lf 15503777959) (lf 15503777959))) (node (node (lf 145136138895364) (lf 3260777) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384971431) (lf 123157516910646) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (lf 1144045712696983726)) (node (node (lf 14026924169) (lf 15033983072) (lf 14026924169) (lf 14026924169)) (node (lf 101717107957927) (lf 136352864895004) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 1130517865746268182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 1286173) (lf 918841538044854318) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 1843409) (lf 127553751547972) (lf 1843409) (lf 1843409)) (lf 1843393))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 14228455508) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 138004682096667) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241449) (lf 7969930271034297679894) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3228023) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 14362935382) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990910679573217428) (lf 698140415144149006) (lf 990910679573217428) (lf 990910679573217428)) (lf 7986896979)) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 963857187447881758) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 936838887815544859) (lf 1810525) (lf 1810525)) (lf 16712130745)) (node (node (lf 8191210140077751713934) (lf 13423370318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1144008871808450604) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 16644407340) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472298815628) (lf 137997836648456) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68726792233005) (lf 7969930289725995352120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537246853) (lf 3441023) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 16912449614) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1062934733740933134) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 94569274638371) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 954862088324022324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 891803996086911014) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 1400995) (lf 116561319460942) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 9371864819434403758126) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130537660848177232) (lf 7315693637) (lf 7315693637)) (lf 3211543))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 105565196386356) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 184723389923404) (lf 1130538755527983112) (lf 184723389923404) (lf 184723389923404)) (node (lf 139104127393965) (lf 9076861061328427384936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 13087653934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 756691609286066204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 189122443157590) (lf 1044920335634071572) (lf 189122443157590) (lf 189122443157590)) (lf 9298276040562678857908)) (node (node (lf 100615985488007) (lf 138551552704636) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 136353133428812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 936849887965347896) (lf 17114587351) (lf 17114587351)) (lf 69826975227967)) (node (node (lf 6641602578041397330052) (lf 105563585773596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 9371954895824997842998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 117658348077086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747592) (lf 8265096220299510841420) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 197919140266084) (lf 6125057700878335901710) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 17716813828) (lf 3244397) (lf 17716813828) (lf 17716813828)) (node (lf 1071961176664260774) (lf 13423345728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 1130522263121756172) (lf 48933972369477) (lf 48933972369477)) (lf 1958121)) (node (node (lf 1712269) (lf 16912449571) (lf 1712269) (lf 1712269)) (node (lf 135802102669479) (lf 136349911466012) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1062934734277804054) (lf 2056413) (lf 2056413)) (lf 140204310192311)) (node (node (lf 10478164998020038606860) (lf 1135014320159031342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808193998979228) (lf 954873083708735532) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876647) (lf 130852286480452) (lf 876647) (lf 876647)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 16912810108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016041) (lf 936838887815807012) (lf 16712016041) (lf 16712016041))) (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 17047289982) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854716052) (lf 747682759824424974) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16443662515)) (node (node (lf 29139004465157) (lf 954870333855924252) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 918828893258481708) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 1130522264732368932) (lf 6510321693) (lf 6510321693)) (lf 16712114409)) (node (node (lf 1843359) (lf 117661167542358) (lf 1843359) (lf 1843359)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1107994370387132486) (lf 1892515) (lf 1892515)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 3293523) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 100067235512366) (lf 4094009381) (lf 4094009381)) (node (lf 61029271347279) (lf 1130517864806744072) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484331) (lf 1107999865461932100) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758603405) (lf 1597475) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130537656418992142) (lf 135804250415255) (lf 135804250415255)) (lf 136905641205973)) (node (node (lf 1237015) (lf 105564391891008) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 109964049055808) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 972868789379727398) (lf 1826911) (lf 1826911)) (lf 2056435)) (node (node (lf 10773348927598900822020) (lf 138551552344142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 1144050656471924782) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1062968269717995608) (lf 6778560549) (lf 6778560549)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 116560312827956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 1130484879725854732) (lf 15101206729) (lf 15101206729)) (lf 69826438324271)) (node (node (lf 10671480971) (lf 13087719478) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 774704903049543708) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1071941933398343700) (lf 136903762043081) (lf 136903762043081)) (lf 69826975162423)) (node (node (lf 819742003734659206) (lf 109962706837548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 16644374606) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297)) (lf 17114783983)) (node (node (lf 8412526040113556504708) (lf 116558702215196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1144019866924728384) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 139648580960286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1117010369559838804) (lf 1663051) (lf 1663051)) (node (lf 24160051300) (lf 7969930266636251168782) (lf 24160051300) (lf 24160051300))) (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 117660629778496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 1130533258238197772) (lf 64327403610181) (lf 64327403610181)) (lf 15906709713)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 109962438361118) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1130537656955863062) (lf 2056415) (lf 2056415)) (lf 9150697582724241866934)) (node (node (lf 103914386137229) (lf 918841539252813888) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 1144024268058640428) (lf 8523358271) (lf 8523358271)) (node (lf 876611) (lf 936857579513495579) (lf 876611) (lf 876611)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1130485978969063432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 8707800041680603316260) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 137998239301646) (lf 48934106587159) (lf 48934106587159)) (lf 68727329415253)) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 918829992770109486) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (lf 136905641238713)) (node (node (lf 1843393) (lf 139651399835774) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 9371810776238875213870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 972891876976427088) (lf 1597603) (lf 1597603)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3211609) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 11677581358) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556239) (lf 1130531058946473992) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484325) (lf 8781623065464292442182) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1130493676355878932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664461493)) (node (node (lf 47830836371463) (lf 112161460944931) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564827) (lf 116561655693396) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1062940781927301158) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675347548)) (node (node (lf 125905692598437) (lf 1144031966183538774) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512599404548) (lf 918844287226576948) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 1130537661385048152) (lf 16443613413) (lf 16443613413)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 138550545711156) (lf 7449468971) (lf 7449468971)) (node (lf 7718215763) (lf 1130493675819008012) (lf 7718215763) (lf 7718215763)) (lf 13503584176538450182222)) (node (node (lf 11745353871) (lf 1638563) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 783712102304301084) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 738675561106538518) (lf 136904298930377) (lf 136904298930377)) (lf 13798700558169410289718)) (node (node (lf 963870386419851398) (lf 94568939372588) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 1144030864859971668) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1130537659237564472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089209)) (node (node (lf 10847144912193109418018) (lf 138548935098396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 954875284611039308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130538762238869612) (lf 16577798375) (lf 16577798375)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 12215189558) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 138002668584987) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 7674737328758622568468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 167130062766124) (lf 139650862661696) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327135043605) (lf 1130537656284774412) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 12013707411) (lf 878296495806578716) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 90170355908644) (lf 1728667) (lf 1728667)) (lf 136905775554793)) (node (node (lf 10551960982613777399822) (lf 112163608428579) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130522267014070342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 11543363628) (lf 15772000427) (lf 15772000427)) (node (lf 990906280989769868) (lf 1130494775062216712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792478797) (lf 9076861023945032040484) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 14227767374) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 1130517865209397262) (lf 65426781003847) (lf 65426781003847)) (lf 13724936101522781798484)) (node (node (lf 117110136348821) (lf 918841536971112478) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116994424628740264) (lf 1144009974139043886) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (lf 16711884985)) (node (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 963880283097710638) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1062963871671484496) (lf 7852597349) (lf 7852597349)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 16644423726) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1130534357481406472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 8781623070961850581072) (lf 16980484269) (lf 16980484269))) (node (node (lf 43432789794827) (lf 1376323) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460773) (lf 139653010145376) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 137998641954836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040563618513076)) (node (node (lf 10256777044239291965446) (lf 116561320149076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056371) (lf 138551888248956) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 1130537658029604902) (lf 8523604047) (lf 8523604047)) (lf 16980549869)) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 954873084379824182) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 112162400469046) (lf 7449468943) (lf 7449468943)) (node (lf 102158438002440724053245970) (lf 1130504670935449612) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13503584176538181550126)) (node (node (lf 9597722761) (lf 14228676692) (lf 9597722761) (lf 9597722761)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 85222218039318) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775440087)) (node (node (lf 1286299) (lf 878307492130979886) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 1144052855092527228) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 114359611818052) (lf 15101305049) (lf 15101305049)) (lf 2072801)) (node (node (lf 100617059377319) (lf 95668115193886) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 136353670561876) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047)) (lf 3195187))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 112160789856286) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906121) (lf 1144031966519083094) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8707836057283482812428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 145136138895364) (lf 3309929) (lf 145136138895364) (lf 145136138895364)) (node (lf 105015105872015) (lf 16644489270) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (lf 16040960233)) (node (node (lf 1712271) (lf 2031651) (lf 1712271) (lf 1712271)) (node (lf 105015777091751) (lf 1144024266984898588) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1130522263792844822) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 51129237020685) (lf 95668451000366) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 138004279394372) (lf 843877) (lf 843877)) (lf 1144052860462039232))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 14362673238) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 698134917183275016) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 9076861016248450646038) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 15034024032) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 1130485979371716622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986896947)) (node (node (lf 1220629) (lf 109964250284060) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9371909846634584522782) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 936838892849070116) (lf 6510321749) (lf 6510321749)) (lf 136905775456473)) (node (node (lf 1302685) (lf 116561655652436) (lf 1302685) (lf 1302685)) (node (lf 12819292319) (lf 8265096202707324796972) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1071965573368102982) (lf 1925351) (lf 1925351)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 3020251149) (lf 138550008840236) (lf 3020251149) (lf 3020251149)) (node (lf 61028331806795) (lf 891797947497889800) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788191944845590604) (lf 9076861034940148318264) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11610988677) (lf 3473791) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 17046683726) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1071941932995690510) (lf 122610110881943) (lf 122610110881943)) (lf 139104664576181)) (node (node (lf 954862087049461892) (lf 94569275613228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 109963377967158) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (lf 1040507)) (node (node (lf 1466531) (lf 117653516173379) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1144009971320078382) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1130538760359821392) (lf 7315693605) (lf 7315693605)) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 13423247412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 698136016963354636) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 9076870070726705397868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105863866925062) (lf 12080021539) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764553) (lf 1130531059751780372) (lf 119311441764553) (lf 119311441764553)) (lf 2023543)) (node (node (lf 118208171532423) (lf 783720896249823267) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 1135019267558703180) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1130517868027969592) (lf 14967038111) (lf 14967038111)) (lf 14093884496544902529118)) (node (node (lf 8412526040113757855906) (lf 13423050780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 963880284305670208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1071986464089030764) (lf 7986864231) (lf 7986864231)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 8486322024707362447522) (lf 123155906297886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874296258696) (lf 9371954907919625748556) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 197919140266084) (lf 7674584203072756809742) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11342520455) (lf 3309933) (lf 11342520455) (lf 11342520455)) (node (lf 1071952929991475342) (lf 112163071557696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369429) (lf 1044920335097200652) (lf 48933972369429) (lf 48933972369429)) (lf 16040927441)) (node (node (lf 1712265) (lf 16912449603) (lf 1712265) (lf 1712265)) (node (lf 135802102669463) (lf 8265096193911231774748) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 1130533258909286422) (lf 1810587) (lf 1810587)) (lf 9372063017957968363734)) (node (node (lf 10537312397) (lf 878307492667850806) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 1008916279237279788) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 138004682096708) (lf 843843) (lf 843843)) (lf 3219847))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 17047027838) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 7674737337554715590692) (lf 15638012073) (lf 15638012073))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 13690847308) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (lf 16577880275)) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 94569274916908) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (lf 16712114393)) (node (node (lf 15101075615) (lf 123158725681248) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 900819992709611566) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 105564793733166) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806735) (lf 972862740790706184) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 1062968266563715140) (lf 15906726093) (lf 15906726093))) (node (node (lf 13758734477) (lf 116561319460899) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573477) (lf 139652204838996) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 1107970730014720014) (lf 135804116164759) (lf 135804116164759)) (lf 136905641205941)) (node (node (lf 30238650327059) (lf 13423149091) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 1008911880922333248) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130522264866586662) (lf 6510338135) (lf 6510338135)) (lf 2056427)) (node (node (lf 88255274414894044026257412) (lf 139651063988302) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 9371765743541136310324) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1130533263338471512) (lf 15906709733) (lf 15906709733)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 1712329) (lf 698140415009931276) (lf 1712329) (lf 1712329)) (lf 69826438291535)) (node (node (lf 11745222795) (lf 12885426211) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 7822194192156302082076) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493385) (lf 1130534358286712852) (lf 123709622493385) (lf 123709622493385)) (lf 69826975031351)) (node (node (lf 963857191810515078) (lf 109964250415148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 1008922876038611028) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 1062950677531951160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 9298167925027583557696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1108015258624950299) (lf 7986798631) (lf 7986798631)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 11544100908) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 1135043459767304276) (lf 5302231115) (lf 5302231115)) (node (lf 16712016103) (lf 8781623034677966864398) (lf 16712016103) (lf 16712016103))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461229) (lf 123158187999296) (lf 4362461229) (lf 4362461229)) (node (lf 48933972254741) (lf 1071941932861472780) (lf 48933972254741) (lf 48933972254741)) (lf 1941713)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 918826693564137502) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 1130538756467507222) (lf 1826971) (lf 1826971)) (lf 9372063017957162926262)) (node (node (lf 8117414155484147122316) (lf 107215269249088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 918828887218683948) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 936857584546742342) (lf 942147) (lf 942147)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 16644669516) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 891797947900542990) (lf 65426915254343) (lf 65426915254343)) (lf 68727329415221)) (node (node (lf 117110136283283) (lf 878296495940796446) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297257) (lf 95668786544686) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241755165) (lf 1071946881670430756) (lf 6241755165) (lf 6241755165)) (lf 136905641107641)) (node (node (lf 123158188507292) (lf 139651400097918) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581247) (lf 918844286823923758) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1130522267685158992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3277145) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 1062934733338279944) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 9076861042636729712710) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 10603749406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 139652339056726) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 747682760227078164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664330421)) (node (node (lf 47832447049751) (lf 112163273637964) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 117661167321174) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (lf 14020088513050675347516)) (node (node (lf 99517145063557) (lf 1144052856904466556) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910645915652) (lf 1117004869854134324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1062977065811017832) (lf 15906676901) (lf 15906676901)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 747682759690207244) (lf 5704933395) (lf 5704933395)) (lf 13503584176538450182190)) (node (node (lf 96217938911371) (lf 1638595) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905638600) (lf 1130493676490096662) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775538391)) (node (node (lf 1269787) (lf 107213927071788) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 136353804517462) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1130538758749208632) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089185)) (node (node (lf 10847144907794593103878) (lf 139648446742556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013063) (lf 136353133690956) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 1638568) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053954476615417994) (lf 138004279394331) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915945) (lf 8781587009179482718228) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 20401618990) (lf 13691846732) (lf 20401618990) (lf 20401618990)) (node (lf 121510599237781) (lf 1107970729880502284) (lf 121510599237781) (lf 121510599237781)) (lf 7986913395)) (node (node (lf 14161191059) (lf 783715955829489692) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 137999715696676) (lf 2056395) (lf 2056395)) (lf 136905775554745)) (node (node (lf 10671546511) (lf 112163609141324) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 963864884029276204) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1044943975603830854) (lf 1892581) (lf 1892581)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697804) (lf 828747552714588168) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792478765) (lf 936839987327434790) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412501) (lf 14362001486) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 1130522263255973902) (lf 65426781003799) (lf 65426781003799)) (lf 13724904574675183108148)) (node (node (lf 117110136283269) (lf 107212987547678) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116998273120780456) (lf 109963243749428) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (lf 136904835801273)) (node (node (lf 417827) (lf 136353133649996) (lf 417827) (lf 417827)) (node (lf 565315) (lf 136352865042478) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130533262801600592) (lf 7047258181) (lf 7047258181)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 138550143057966) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 1098963530357309448) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 9076770976141740277840) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603750407) (lf 1597608) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 16913465468) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1130512368053829652) (lf 1777753) (lf 1777753)) (lf 9298276040563618382004)) (node (node (lf 100615985488019) (lf 117660831776854) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 139651399876734) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 1130538757541249062) (lf 6375989279) (lf 6375989279)) (lf 9335178535360133824700)) (node (node (lf 125906229502117) (lf 95667980976156) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151012359) (lf 136352865108022) (lf 56630151012359) (lf 56630151012359)) (node (lf 7449944167) (lf 1099005862830047336) (lf 7449944167) (lf 7449944167)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 12214452278) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430150867) (lf 85221546950668) (lf 14430150867) (lf 14430150867)) (lf 16040943791)) (node (node (lf 1171597) (lf 14362894422) (lf 1171597) (lf 1171597)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117015867454554312) (lf 137998776172566) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775440055)) (node (node (lf 1302683) (lf 109962841055278) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 900815594528817196) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 138002668585028) (lf 1843421) (lf 1843421)) (lf 2072769)) (node (node (lf 96218610196615) (lf 98966650126366) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 1135023667752697940) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 9076861008551869251592) (lf 16040911015) (lf 16040911015)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 10603839518) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766045382) (lf 138555109736572) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 9076861010750892507148) (lf 1908841) (lf 1908841))) (node (node (lf 145136138895364) (lf 3342697) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1130517865075179532) (lf 16309182611) (lf 16309182611)) (lf 1958125)) (node (node (lf 1155209) (lf 2031683) (lf 1155209) (lf 1155209)) (node (lf 105015777091735) (lf 7822338307344378200092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 1044920335768289302) (lf 1810643) (lf 1810643)) (lf 140204310323415)) (node (node (lf 10478164980977407000588) (lf 107214061289518) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 8265006130714777223212) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 129752774836292) (lf 942181) (lf 942181)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 15033761888) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 1130480481410842632) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 7674593222366639472676) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 2031816) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109332) (lf 738675560569667598) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577896691)) (node (node (lf 29139004465171) (lf 918841536836894748) (lf 29139004465171) (lf 29139004465171)) (node (lf 171527639580724) (lf 783720904437121068) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510321741) (lf 936838890701586468) (lf 6510321741) (lf 6510321741)) (lf 136905775456441)) (node (node (lf 12953313437) (lf 116561655914580) (lf 12953313437) (lf 12953313437)) (node (lf 17114325175) (lf 9298167914032467279916) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1130534361642156102) (lf 1990887) (lf 1990887)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 139649520484396) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806791) (lf 1130512367248523272) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788191944845590572) (lf 936857579513495620) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13758472325) (lf 3506559) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1130534357884059662) (lf 135804250415303) (lf 135804250415303)) (lf 134706483601589)) (node (node (lf 7822230220957683957892) (lf 107213927809068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 963870387090407478) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 936839992360697894) (lf 16980353181) (lf 16980353181)) (lf 2072827)) (node (node (lf 1351717) (lf 117660831105102) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1117010367009701934) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1044953871208480856) (lf 7852564549) (lf 7852564549)) (lf 3326231))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 112162266251316) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432137) (lf 1130481581190922252) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 9076897092324469669996) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 13087703092) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002857884217955877012) (lf 109962438344732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043093) (lf 1062934734143586324) (lf 136903762043093) (lf 136903762043093)) (lf 69826975260759)) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 1144026466813460556) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 1130522266074546232) (lf 17114587295) (lf 17114587295)) (lf 14093884496544902398014)) (node (node (lf 8412490009117514285188) (lf 112160655638556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 16644292638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769480) (lf 1144031961552699470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 197919140266084) (lf 7674593210272011567118) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260750) (lf 12885540928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 1130531059214909452) (lf 46734814781461) (lf 46734814781461)) (lf 1958097)) (node (node (lf 114358739894408) (lf 16913031292) (lf 114358739894408) (lf 114358739894408)) (node (lf 100617327796375) (lf 9298113862040845713436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1071941933532561430) (lf 1827027) (lf 1827027)) (lf 9372063017957968363702)) (node (node (lf 12684861589) (lf 136351656206390) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 136352865026092) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 138005084799044) (lf 843811) (lf 843811)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 95669054717996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59929625468997) (lf 1130484879457419272) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835670185) (lf 7969930278730879074340) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 116561923440716) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 1130504671069667342) (lf 48934106587207) (lf 48934106587207)) (lf 9224480056519836713138)) (node (node (lf 10182981059645083369476) (lf 1135014318951071772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 954857690277511212) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369941) (lf 1130531060825522212) (lf 8389369941) (lf 8389369941)) (lf 16712114361)) (node (node (lf 1581213) (lf 16644636867) (lf 1581213) (lf 1581213)) (node (lf 1581121) (lf 9371765740242601426990) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 972891874627551259) (lf 1925315) (lf 1925315)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 13423198254) (lf 7315234853) (lf 7315234853)) (node (lf 61028197556295) (lf 1130522262853320712) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 1108015258624950340) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1130538755930636302) (lf 135804116066455) (lf 135804116066455)) (lf 136905641074869)) (node (node (lf 47830836371475) (lf 13423149219) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 112163609182284) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1044926383417786406) (lf 6510338127) (lf 6510338127)) (lf 2072701)) (node (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565911115702338) (lf 8265006135112823734324) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443580645) (lf 1071975468972752984) (lf 16443580645) (lf 16443580645)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (node (lf 1843409) (lf 1130485979237498892) (lf 1843409) (lf 1843409)) (lf 69826438291503)) (node (node (lf 10671480967) (lf 12885450816) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508531) (lf 8264916049926136627228) (lf 65424767508531) (lf 65424767508531)) (node (lf 136904298930389) (lf 1130537656821645332) (lf 136904298930389) (lf 136904298930389)) (lf 13798732086116386390070)) (node (node (lf 963870386419851410) (lf 918828892922937388) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 136353670299732) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1071957876786708536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833145)) (node (node (lf 30239724199943) (lf 123155772080156) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035937878814244998) (lf 9371954901322555981888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1108015261108060268) (lf 6912794663) (lf 6912794663)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 11678318638) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 85221278965768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 9076861011850404134926) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 167130062766124) (lf 16644571200) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327403610133) (lf 1130534357749841932) (lf 64327403610133) (lf 64327403610133)) (lf 1908945)) (node (node (lf 3422740499) (lf 878288799225069596) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1008898686111711262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 747687708499165220) (lf 1728715) (lf 1728715)) (lf 9372058511608756486326)) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 8265060173910305767468) (lf 8523341879) (lf 8523341879)) (node (lf 942115) (lf 936857582399258694) (lf 942115) (lf 942115)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 13423181868) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1130493675550572552) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 9002947946860493013028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 138552156323916) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 1130512367651176462) (lf 48934106488855) (lf 48934106488855)) (lf 68727329300533)) (node (node (lf 99516339626117) (lf 878307491057238046) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614280873) (lf 963865989043896366) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369885) (lf 1130534359360454692) (lf 8389369885) (lf 8389369885)) (lf 16712016089)) (node (node (lf 303139) (lf 112161125417036) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 109962840358958) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 1044949473161969744) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3293529) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 117659421818926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197523471) (lf 1130533257969762312) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 8560262142076933308496) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 16644833376) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1130494775867523092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 134705544077493)) (node (node (lf 10256777031044682629126) (lf 11274928163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466539) (lf 123158725460064) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1071947981182058534) (lf 8523604055) (lf 8523604055)) (lf 14020088513050675216444)) (node (node (lf 125906229469349) (lf 86871887822876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9371909858729212428340) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 3154436111) (lf 105565330604086) (lf 3154436111) (lf 3154436111)) (node (lf 7718232147) (lf 1130494775330652172) (lf 7718232147) (lf 7718232147)) (lf 13503516619794991923246)) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1117015867454570708) (lf 1130494776001740822) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775538359)) (node (node (lf 237595) (lf 1008913530458210348) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 136354475606112) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 108862053597252) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2089153)) (node (node (lf 10847144912192639614982) (lf 11275583518) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 117661166649422) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 13691584588) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 127553751703656) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 9076861015148939018260) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 3162487) (lf 2885804043) (lf 2885804043)) (node (lf 20401618988) (lf 1638478) (lf 20401618988) (lf 20401618988)) (node (lf 134704738771093) (lf 1130538755796418572) (lf 134704738771093) (lf 134704738771093)) (lf 7852679251)) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1116987276191432734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (lf 16712130793)) (node (node (lf 14966579351) (lf 112163609403468) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 117659287601196) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 1130504670667014152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 7969930279830390702118) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 15033172046) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320661)) (node (node (lf 810733704834072708) (lf 963857187447791646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120764072) (lf 918833291304992820) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16980353237) (lf 91269867536422) (lf 16980353237) (lf 16980353237)) (lf 9187586568371679461560)) (node (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 918829986730311726) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1071971070926241872) (lf 7047258149) (lf 7047258149)) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3473755) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 9076861048134287851600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794823) (lf 13087637548) (lf 43432789794823) (lf 43432789794823)) (node (lf 6936804533563976614036) (lf 17047683198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1130517865612050452) (lf 53332287348821) (lf 53332287348821)) (lf 9150688575524852891828)) (node (node (lf 118208171532435) (lf 123158389915744) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 954875282463555660) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 138001057873976) (lf 8523603999) (lf 8523603999)) (lf 2089087)) (node (node (lf 125905692565637) (lf 98966515908636) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511682) (lf 1135017069474971702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 137998105083916) (lf 16309199059) (lf 16309199059)) (lf 16040911023)) (node (node (lf 14026924173) (lf 15033172003) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730989123407855654) (lf 918844285615964188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130512368188047382) (lf 778333) (lf 778333)) (lf 136905775308983)) (node (node (lf 1269907) (lf 109964250431534) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 118757658394692) (lf 15101272273) (lf 15101272273)) (lf 2040033)) (node (node (lf 127005338443943) (lf 100066161770526) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 1144030867007455316) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 7674584201973245181964) (lf 16577781959) (lf 16577781959)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p33314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c13680fd0532094c6ff47a39c1a122c71c81c1077e348c25b83e507c2138427185e70a9e149471a828711860bac194815b07621e8c0cd41879c5a016c71780890f4e22c440f83bf00fe035c0c38e21021e38ac01c83d5092a122470c8b03831a0134791448b877e17ac25a83e4830f38b402d8e2f01121ebc407885910661e9c458881f077e01fc6938d23096e3e4c1f084e109c638e422a84510a4a38ac204803907a63e9c2458495086238dc2818e191bfe1c6c42d818d117e2c0c3e481869f83182c3f64fbf8b0213ea7dec80f10653eee00b8021093e3ee616b81449f6f21943f54fb58a2210e27d9c5b90c1d3ec62fc87170b5a1a0a261c4c5098614827d6cfad0c1d3ebe30783e31f5b3cc443e4fab861a38e27d4c27903e93e9e1de85c709260f527d2ce0d09b306740b744d789ae143c26c4fa380f61aaa7d0c47d09a93e7e24a83d49f3b0bec7c0460b901e221c3054f9b8c1e3e662de8e2a9f2f00dc0198dfe9f2b12dc5514f938bd612fc1f24f919ed2016c7c7c8851f1b021c7c5c8650f593e260358098863f17fc03783f0863b0c741a7831e9f0f173c39886309f0b173c39986309f07017404e80149e4f06dc7934f8183723dc279cc1b905ea07dc79c86109eff06e413b81f501c61f9e3f38f7d914a1eea7bdc4c907e13de600c801702d53dde00b816c9eeb06e40fa8f739e8a021a7b8c5e300c607da38ec6a70e3a1c4a1f5c3c507d53dbe44a87c49edb01d41f742e983aa04f4172c2e9068e0b9275bc1790e8a15441ce87671ce606625c2c07b1d6d05ce1b6836706d22e120b7c173004205ba377c5df0b761a74304887d115e227c3774f6b837e013c0f146e3823204fa36ec6e30b421b727b4c5e10c1d3d9e1d283a904253d961d183169ec704640b64255901e221a0e4c1b7007a09540e44f5b8d4e3d6a7b0c11902893d7e09d82e29ebb1d243a387848e2b1a9c36f47118e22169c38a48c38c02084a456c3a11d9520361a1881b10190c0618088c30ffb22b43fe4f5b8bf21dac3874f598e1e1c3418a84d29eaf11fc357489b9162226a7aac3e3116a02227a9c05b1e6d3d4617a81f69e9f008c2da4f4d8bde0f8e1df83e29e970efc03383e49e930a941b14f47838217f42da4f4590321e927a1c0850fb71f6c7a0c8b10f4d3cfe44087f7914a1fda79ec60d1e7707d479cc81910f91fce45787f29e6f0efc1f18f35810a22d641488af0f491ab62da874b0d5a14823cdc8b50f3621a42b8475586da1d52799c3bd07a53cc645788289e5f143428f843a9e5b0bd45a24f2b836e07223aac7430ea91aa63a586a89e530ef42de83d28d531aa42904f27857e16fc02081ca9e4b16f43074f2382320502790c53d08751b460bc839901c2066a361c6d10d8616d278fc3770c861d6278ec86b10da205a24bc1770ae2125c0c44143828600640a44f1b837e012c2eb82d5044207a23c6c0150f1a1e2a78ac0791e293c662b987691e2f22f44334ea7801600047534f15878a133c2ff83f29e270eac3b64f1183820c2410e82109e1f177430847ff8b7e07223f0c3c50fc11e4e26383f08f131ffc40187890f26227c4418f0d8de6161c3074ee3801600047714f0b855a0d8a784c6cf0e7d3c1e77788009e0b13241f94f03915e21f2780c79310aa138277fc11902e11db63a4876c9dfb22544014ee9878a3ba277dc47d0a413be624484e09d4b00240008ea49def22c43de488f915e223a77accc7198a1482779ceef10fd3bc643288249d4b04bc75284e09ddf22c43ed4eed8f1a0fcc42984ad09c13bae1928a189dd313241fa83ec9dcf0fdc772c5f51dbd1f8626483f507e1046e08d83628f331e643f040a9830202a2771c5bd0c1e3a7c1ea4ea789c23a9c1ea4eb1912a21523e8ceb10fa13b861e283ec9dbf0f141f74edd8c060a2a355c3c51dad0b3616685d70d561b8276dc5370a562e9a5cfc5530aba2e7a767cecf0fa13b66333828e8f471e8c3e847538e861d4a76bc60307dd3b5630082109da707041094ed1823205aa767c8bf10cd3b3609c8133005d3b2e11b828e9d9314f42514ec7878a0fca762ceb30ae53b0e1e28ec18c060fca75fc1c10c06084a75ec2370cb6099a75dc8210f6b22943da483b917e20ea3dfc8950f7d222e452888a9d4b3a943de4eb99162207a75bc60304213ad600580010b8619241e9888b114a2082427c8bf109d20fe3e588688f3b1e7441f47f1916e1fc23d1c7a310ce15ca759ce7910d13ac645f88b29d5f209443287de9d5b0df47484eab8c5e1042754c4e11d4f207c752c8b110a53a8e00580010b7a0f4c750c60f1d3f207c458887e9d3b08dc1454e9b8f3e22e274cc0ab0c723a4274bc5f90e1d3a5645e88b285270c841ab82929d27070c0e283629d2308dc1334e7f8e8639fa740ce8107653a3e40987cb916e1f2a746c1cf06fe0982745c3c707921482744c1250d621292743c2a51d0b08dc1bf83629d0705dc29b81889d0339e44094e7f8a6e1d5a40cc8af0fc51e863d0881890e31e24438859a9cfb04640174e7b88fa129273cc8b7116939de4088e75917e1f42739c8c70fab21b43ea48bd917e22f2738c0ab04cd39be1bf82629cdb166c43e88af10e11f3645e88bf10211e7e3cf87cc9cd705dc295836b031115de0bc8553072206622bac419087113fe2bb84ff0ae939a631b835d0a41) (ReplayFast.packedGroup 6 0xc4a3ddc113092a0f4e0ac84e10f8e203c42c43139c4238a471683131c4e0bcc53c831d0e4a1bfc7ca8e2e8627388471681c1043e17dc108809900920f4c3988e2f06263e521e9ce191c5238dc17282c314c90c4e37f84d6860f12b425a8fab02e1084e71880a51bf638b41e983071c5610147178227020e37fc01f82131fa2389c2f7806703720efc0808e0d013a09dc189833d035205ac0b78111095a00541f28fbd0f2d084e71880a51bf638b41e983071c56041c6ff803f080a38bc1df8e2100ca12dc10985ef07ca20c44168865114a1fac3dd85ef037201940808e0d0f72027413b80e3029a07e2109ce2d1c5e388425b8e31014a37ec1138e27038217dc108830b04250c4e2f781b905d60c340fc8e390fda3ef42454307844e1f147138f111c4202640238dff0202383413b8a4f06260c1c1448291046e1a1451b82531c650c4e1898f789e23089c3e28e27020e37fc04c80310092386408981011c1a1ee62f7806703720efc04e82771f061e5c3ca878b101e219445888330fd61ee41f281f902aa038a3e2c3bf038217dc78882110c623e1471082eb061616dc2e68e3700ca38e4719869d0bd612fc7c9882b105e22c444a88730f8a05640098fca9fdf3edc1f24fe59fa6022c1758fef1c711f962f78067077e1f943f688b1101e207c41983e5095a13e47e7803f1c550f4e7f283d29eff03947be882c87a738b408383d31c4228a410f8e271bfe3dfc0808e0c9eff17bc03381b9077e09dc04e81f51efe1f943f681971162203c3c5883307ca12b47b1816d1c32044401d801487a738a471683bf0296019480783d31c4e17bc1799019080a38bc25b8ff59fea0f9280cce270202383413b8b451662405e7b283a31d530d5c14443d39c5a403c0838dff038217dc108820f07a638b42028e2f096e17dc0e0814b1c5e37fc715803f07460404568890909ae1c1480b85cf1c6e124c7548fa6a02f16d411f867d051d4056218901384a628e21e9ce2b007e17dc0e0820f04da0efc31885cd1c6610c41e9882510ca1fe4808c2530531403e0328e29077e087c71381b90bde0bcc0fb87ed101e20cc1f284ad096e38bc2028fbea01b07d414e87f38fe61f8a805c8af0f81402617b86f2a00f0bcc0fb50058b8e38aa7efc8311fbe1bca7f5c49f1fd638aa801c2d105920d8a800c48b1f6e022e0dc808a9fff18cc3244ffd895a1c427fdc11302b13dee0268e7c8af717d41e28f7a893b15ec24e84fc9ef70fec7bd4ff98b5216ac0174ff7877e0bec7c98ff59fa63ede7db88309fe7016c0434ff1903e22c47a84fef899605c23c9c3c50be60fec3c94fed9f9a021a052ce311fca02927f5c5c71c6d3fa645a80889fcf016c2454fe58d2238cc2e18e2a9fc712b41f94fe1916221cc2cd4fdf90ca22a27eec1c104213f66457889e9ea31e9c0414f418c6a38d2693c1b900b2022e2f68f5081130224000808a931f1d6c36e48058616084238ac3bd00720f52189c1a90679061e25682eb02e1029671886911c6238cc0c38fd71c5e02947138059062638a404487390f4e22c440f88051c560ef401c83d507a63e9c24a8715091210c471b8e191c7237fc16b82fb009a3d847104715877a1c52402c05903721e9c3d688b110ca207c3f581f70b1a17b471c8e2b0e2b00e41ea8fa7092a1c5471b82d71c310c4e02c8fd71c5e02243d387ad1162219440f87eb0626201417a8fdf1c7120160dc81f70bda1bc638f8e388627349c7eb8e2f00b202243d388b1103e1eb443287eb100a3d0471086f105ea38e426783128de301640dc81f7131e0c9c2f682b30de238e27a0cfd700b202243d388b1103e1eb443287a5115e1f0440282f3064e0acc7ec4d279fae38bc02c80890f4e22c440f87ad10ca1fac40281b905d607dc193858d0bda0acc71c8fdf0de31c54715415b8bd23f12052c0a51c52087439c8a28814b38cc0e080a502b62e12271c23f06c50c4e2fa87130d4e3f720adc5f50c5a3b7a052cfd71c5e07041e282eb02b6388418783131c5600e4052808b03273d0440f40a59a5234941de803907aa0f4c24a808b091210c470c87ad1bfe0464432804d100a00bc19380a505660d8c0c9814682b70bac7eb8e2f00ae02243d387af0f5a1e94458880f10ca22bc40f8859115620143e08329064e0acc7ec8fdf1c7212e427084e302b614942a983911a4e1cac71b869d0de61bc42f28f189fbf1c6c7eece371c563f6e01c8fa69fb3015c7178e2b077a00e41ea83d30e2a122424a84311c7238646ff84b9009a0564088818d028d1c5601c83d51f4e122471b85cf0e293f5e2fa8fc9878a0fec1f741879c62061c7e48e309fab3f3c27b4fd3837217bc0fb4fd18bee3c427e7c48907aa38aa7e4c7371f9119d631986749f9b00e47154fcb8b3618cc7e24fc9954e18b451448c383720bcc0fb88c30fc53f1e13b81f49f8b1a2c71a4fc3877e06e42f781f707ca0bac25687129a4709b407c48c3915e1e9404447a390623edc0fa41879c5a38cc0c38e270bde06e4717805b077e02243d787ad101e219441987eb09160f940fb81f51c7212b4175826d04f238d43b58fb0830f38bc71681c10bee061c10e8f110422388418584b70427135c51241879c5a016c7178e2901121ebc4078833091638e43d288af0f821eb443287f9100a21642fb81c1030e38343d18e21062a)) (q (ReplayFast.packedGroup 6 0x178402d849c82b716ec7b440a7804637ec053815b1e223b047e18f411c423e0c71385e309f23e563f6880f110e3e6a7c1c1c11f7d3d067e18f831c4e13e47a087e289f3008c2f183c51f8a13e41f94f8383822e141858e3909722892760c15b078a008c3038ec104593c4601180a709ba181c2088f109d8301ec7604f118046181c788415b804637ec05384dd0c0e38b42078f9702b608b450e415b80b6008c2f08f951c3200d40438f830f5e122c4078e39110e056a7cacf951c4201dc1848efe9f5312dc1f24f978046029c26e8607081e3c461188a1c9daf1c6471b40a79c5e3e5c39d80a689f3180c2fd8e271c6a130e0dc8fa8814f3e5c26183c51c5e029c71484f909d6131c2648e391c420bdc50d8ed7042513e67cb84c3078a38bc6fd84f900a601647608e2689f338ac01c80871e2213e27e2c02300f601d47138fbd1c193f0e02c8fc30382389a788c7af101e221c7884fc380b2015c7138e211f7f0c245c24fbd8bc61f127cbce2f014e28a27c7c0751d8d3c162de88058bba1832261c4c31c5d1c767c984f98e4238e2262c6011009130e01180a70c0e102c50e449d9f060f920adc60106161c7430685bb1c6d029e011860704621cec0118607045a13e47108077014e0f143018f04814f008c303823109f238841168dfb1c5a102c02d80230bc20efc184807703823e3c25683e5105222bc3d28fbd1c320464262805b1a52349424e84c31d16056c0188f97014e00ba7dec05b1f7700d40424f8f89f606ac0b7482b80723e3a2c7c07b1d85056e01185e1077e3efc25683e5105622c440f858f02b53eae74f8f6889f337ec02b80230c0e08b427c83c500f6180c7158039010e1ebc40788871e2238e426383f29e23008c71585bd1c67177c30644f989f2008c303840a89f337ec0118607046208b471982eb09f23c4212ac2550f5d13e602b8023077e17847c18f9307ca38e425686010e3a38dc2dd84f91c3200d478cc0870c17182c3d744f99e3213e27c1c8291e8322bc3d28fec9e330efc2448feb1c5600e47f883d49c6738cc7884ed780f63b5a788cfa31c5938ce02b83bf14f20c2c71c8fe91f2538c63f6859b101e21ea2bdc0790af522861e28079099e0fc2449c53d094921ce2a88f188027179431986f3114222ac458880f10e61f1c2cd801302b1222645888888f6f22bc3db4859914a224a403c2530b8610c47ff47e58fe60a623dec26d05311eb60dc900c8e7b012404c472780ce3f92313c253086202e2108c68b051d056e2c084fc814b22fc4038342804738c4052802300ea38340378dfb00f6389c02980890f5a21943f5815b0f8906b631385b4804702940298e311c5a008c0d6806b00da388471382110bde1cf439387331c5e38e471b84b709161a7419dc2fb1fbd08460368e2700d2383413b805300d638842f781b9044e0efc1088e2f096e0f9441588311162219440f87bd0fd607e4175833b056638ac3f28e1905ae38dc7d3803f020e37fa3f2c1130f731254021812e842301b471380691c1a09dc029806b1c4217bc0dc8227080a041c6ff82111c323eec71b90050fca07e417583b906790846089803b0f7106b671880a500461ce471880a5035a01c47068f111c4e37ec02982111c591f160dc8fc6835b3c447108e2d1c4e17bc6fd8053035a38bc25b83bf1fd20f920d6ce211c5a3c447138053035a3fdc71c41ad80a638b46fd8f111c4e3f342f783bf035a3cd41f241ad80a638b40118dfb1e22389c71087c5095a17cc7e683bf010e1e9c3d787ad1c5622c44078865103e20cc3f58fc31fa61a9c17581551c6e0cf44fb85c7035a3f523e2cfcd0bde0efc7fb80871c721e9c3d787ad0be622c44078865103e20cc3f583e51f8638ac25686a71c6e171c1ea862d091213e2011ce2d004601b471385ef1c5201ac71083bf00a6216471784b70f892166036806900d610147138e291c420bcc7068a7904ee405c52740239c5a3c440298e291bf6008c7178e2710b238840388e3290b312dc42c4f119bf63f347168dfb00e6383402980830f5e203c41983e11f89008e029802300ee01c47138e339c1a08467e685ef016f09dc7ba40239f9a38a41df80531c42084471380230e4a1cc471c8e370bd612fc17b8f930d3a3f7a011c0731c1a388402980170042008c7e683bf01061e9c3d788b1101e207c3d9883307c238d42c78141030606346ff809d016e38ac21886851c65163e7f58fce80473f34029802301050f862f3845707c5008e70c811300e638342fb8e29077e014c01180250f4e1ebc458880f103e1ef44198f931c7238ac1f084ad1e2212241ea812f058616142db85c31c6e0f8c71986a708ae3d042da43e18f4a22bc3e087af101e20cc3d388b10f160efc1f2815707c2163c06d801490b30efc42c4f119c323c4471b85c709360f52788c5cf0d4e1b7c36c8713054a0e0c16f4211810e3d1410848598bde1f12108c2f31fa502960528dfb1c620844378c3c50bea0ffc1f744ab83822e12109c6ff063908460528dfb1c62084c39c86290421129e253850709550c4e24a804309c2214c42b88b110ca207c45483d50b0e1bca108ce2d06261cdc1088e271c521cdc71786f1105b019c80042119c5e38b40e0821f0bee084404c8315009238e47158e19096a12545508aa308fa128c28284d08f8b0bcc7fa43138c52) (ReplayFast.packedGroup 6 0x16f40ab41f78046178c0538e2b07fa38bc0c7cfd51c31055e2f181b91f8207da0a4c023014e38ac2de83fd1c5e0f14005806b1a4a34a417581491c4e070430184ab1d7e025478a83f31c7212b42ef860f1faa220c70c889502323b4442a802f1ece138411e848909263c8c0a28e37031e0b3c1b14149814e0ff47178e2b0046002c78a8e3905ea38a42f182eb0b7a01ac0a48e190092046477f84ad0c1e220c44a885509c2122424988a88293029c1fe8e2f104a38aa005c0a702ae01b4710814900ca38b43018edf0046002c05381571c42052402e8e0d00ca38b430183c500da0ff47178e2b0b7a0fcc2568ea7092a386402480970c060f1403681c1170a083c51483a30dfe03b418d82ab005d0526005849c822309941a4826a8017029c0ab806d001638bc0a48111060d0526053800b1c5e055c0368e2100ca38b4088c60307fa3b7a005c0231c42044402e8e0d02ae029c10d81c100da01947168603041e34a46928b8506060c14140836305d6002c27c8e3909720b447158e190b7a3a9c024848902910b4601185df062638aa088c157014e086c0e0806d060e180c1078b85060a0c0c17583c509f238e471084b90046177c6928d291c560ef42de87bb1c3201241ea8e0d020e0b446ff8363013a00fc11e802f0c1204442cb43d5860e0f14053815700da0704710802301da00bc08886091f8a05620abce211c4e1e2c0ab8e0d0046018c71585bd063f178c0dc82771e79055e053802300c60c1c71585bd00de0f142f18fdf1c6a055c2fd83f31c7212b46fd415780c60c1c01180a7063e38ac2de85e300de227c70c80490f8e38bc1e281b90bfe0fcc30684ad10fe21f445888af103e1f043f181f504da0f5407c8197012e055c46c880287ab029c02480230b7a0ef401380a31bfe00fc1ea8fa7091222a67dc8e36913f38ac3e38e2f104b008c7cc882510ca221e44288578b7a202e2f1860c8fdb140c1a1880b10c10c7e0538063060e01bc18f82fb1c7217fc76f431f80c60c1c3e38e2f063e029c03780230bc63e043f6880f110e22ac76f80230bfe3c3471c47c7814e008c03183071e0638e42f182fb1f021fb44078f108f173884713806309390c7e1e2831f014d1c9e11580988b2f21fc43e88b1115e1e2c44f80150b2e1bca24ece21004638a424e8e270372178c1798f951ee10c7e25684b9063e38e224ec0231c523e5c7178e21014e1c9c2ef84b905ee1e2424e8327101e0acc3e38ffb02b238640888049028a1224270885510ae2254432888311523c32393ce3900460c1c71585bd0e4e180c38c8e370c263e5c7178493014e0c1c03783c51106225442a8fe309c13e660218f9e9f2f029c18380231f323c0c71c85df1f9e38d47cb8fdf1c4d3f3e1fe8fcb80de3e962fd8ede9f2f0ff403786aa9e070ff41e284c7063d061e2f081871e063da2743c3a31d0d202e436880a9daf04647d248298566051227cc06d0436131219dc80f0fd90c1e011833b0c0e3fa427c80231c5a0cec71785e1077e3b5c1838e21096e0f9441888650fd6008c7ce8fe4860f3b5c0118e2d067638bc0538fcb009217841df806b02320c1c1f28829115e214427084891e4605141978fce9daf13e40118e2d067638bc2f083bf1c523b5c71084b71fde3e5a76bce291c5a0cec717802309f220b471c80a71f9617840358119030e22bc43e815b1dad061e0dc83bf0fc620a40fb818707c93fa62038aa689f313e47134fcf834a3b4227cce2d067638bc7e58fcf1c42008c2f083bf09f13f3e7178e2d02323f3c053806d004617841df83e5091612b471c8fa5862a05c219dcfcb067638b2401c111005d1c9e553871d014d0cee053833b154e1c7604b8a288677029c024871d1c4e1c9c714833b1c4201ac08c8fa51f1213ac2788eff065e0512393cf99014e008c2f0860f10fa22bc3f18f971c4201ac08c87268e3b1cec71488031c423e6401185e1077e183c43e88af10521c72401c0a700da3e6401185e11006183a7cccf990045200e0118119014e01242f083bf10fa220c45788951052200c1f284ad1ec605c41758327056606943714f3b83723c3c13c8f3a9fcb1c8c71c4ec18bf23b027efc1b904f23cf219dc0230bc20efc39487351c7238dc34e84bf06763e4a7d2c1b9004617841df8fdf1c6e16ec7b4887d115e1f8c41481f703ea0f941758277095a3e927efc0a70e6a025c5534f138ac63c4a7e5ce2d1f96008c2f08e191fbe38ba27cc4b707ca20c4432888509f13f7e7158fd580863c9474f8f9e9f9f20c443288850046178427c4fcd9f82022a7e5cfcb1c593b560e083151da93f2e70c8e2b0086008c2de85e1077e183c43f887d116222bc40f882907aa0f94244849b095a38dc2c0872d09ed0ca62f082f7097e1e241944fc78202029a7e2d00b10f90f4e2088ede85a30b440c78149027e122408883d2841b0704185860104190526168818f029113160e084c49f3f0ef42de8f9e9f8700e40434dfb85f637ea7d4c3bf1f5112762ef849c9f7f0ef41ea4f9b837207da7cbc1b90bc6401a3d1c1b907c209fc3d14ec18ed61c326fdc5e3037207dc3f6880f093b221c4558f0c814f37ec05384ad093a38b47608e21099e008c71c85df1e223d0640787af01113c4601188870c213b0602b8fed00461ebc407888709f2161430944f98c22008a24ec023077e))) (q (q (ReplayFast.packedGroup 6 0x1bc301820f1d0e079c2eb8e6709260b4c19784a715913fbe1ff8e410de2398c7e28fd300de3ee471d804b03c607a4120859d041e3fb61368e3585323cfc30843ff9f8a3f943788e6307fe38d27f5c50509a93fa62ce8ede9fcb3f140378fd31f7238ec02580989fc70dfc74846f18de23f127efc0cd08793f4e7dc8e3b044a398c10b8e410c2221f440c889f1f793f4603680989f9b0894025806d1ee13f1672a8101021a041c70b8e5f1c0e01842248fc49f8f17440f34fc59086393a7dec1011c2d3ee60e381071c0e04441268fb9012e28527dcce07049a071c0888a369edb11247b64fb7820e381a7d6c0450b963e5415f8fab904e1e640e54fa9821a397a7cbc0670bde130a7cac4951f7d3d662de8e4e87ff0ffc1fc8e4f1cc63d6472f4f938b963cac7578fbe9eff1ffc7beceef10fe18327b8c5f70ba23c067ee820f03d23a1c0f346f180de1bc2417cf01105d3db672a8f6780de3b927acc5e301f63ce47034e359c9e110c70b4829808a3efc0e584891051110e2f18e34887b10f42848442906717bc0338279088e20ca73fc0431cfd3d5e2de8fab10d53d362fe8ed284d704641358f6290bf0a1c42f4f3d874a0c6a79dc0651f51208e34e8fa70de61fbc4114f39914e21aa78fc0e5001a0562421c03f0856210a454c5710f2221a2421c4631086210475c8f3111513c5603083e104f63dfa788c601041d3c3614183629df308fc2da40e99d3e1842073c0e9000e039a71bcf311c6d216642c8eed84f619da774c5e10b7a3eba76bc6cf0941184e309886a9d77170c04e803f04a602e475d8f329dab065c760c56b03693afe25081449d4f10a47944e7f892a0f42734c5fb1d8d38e626f8a248d5f017c3574e3790fa3c9271ac5bd0c1a21f440c889e9c5f06340a14e2d85ee12e45404e2b8d4e1c647604e29826a048a713c5bb0c1d21ae01f886a9c43171c7df4e199d3e0f3a706c5bd10911e1e3c380e48fcf09dc3f34e0b8556048a6ffc49b17e537ee2c28f328f0f3df43c34d298a7a3496251851708752e1625b8bf68c271f8c41046118c26161430848bf80de3b8245bc567034522c620d80a8915f347c690852085270e8c14948ab88563cca454cf330b0a0f8a453ce9f1e49229679285bd008621fc75c8fbe914317841f1489f80be3ef244bc5e303e922562fd831290f7107443ccfb70c6d21de2c0873709f521d62248277013a17bc3f3486d848a0adc1a1486b88563ca2419c833083921962dd861290c702ec01746af8d5e17bc13b883290c30bac38b47e781ca1f9c0fa483390660cec0fa485f8bfa083a42ec2eb02dd1efe3df801490b7180c18944978a56125a42ac6011eb121362f18f38909701647ba48498bc63f7a423c5e31e7521162f18fcc8f47179c3d148398e9a39a241bc0771dad20d602a8fbc906301643e2482580ce3fda40fc3bf1f251ffe0db87fe90371d0c78f418982ee06220cdc179033507360db81cc839706dc0e5418b82ee062a1e7c3bd079d0f461de83d0833305e40cc41f9837207e20f8c1b903e10f961df83e483eb06e40fa41f3837207ca3b3c7450ecd1d963a287648eaf1d0c3ab47598e861d623b4c7450ed11f5e40d87d68f9f206c3e7479590da1e52407c86d10d508d640782348da3203c36847af901e1eba3c4c8650f111c9e4328726901321944184803912e20e23c8c8b70f210d0e45b83428ff722dc41b4797917e1e5a3f7c895114d105e45284168fc72294422478f91621e3a151c8b105451ece45887b28f1722bc3c5475d915e1d722cdc87b0b351f8643c859a8f8f21dc2cd47c190ea166a281c8630a051eee42f85028f2f216c281479590c2140a3c8c85d0a0511ee426847a8f1f212423d478b908e11ea3c4c84b08f5105e41a8416868720241a142a38ff60a8a11ac7ef046900563c880148f0f1e3c00a475d8f0e0052393c79500291b463cb80148d5f17bc033844907c50f8603083e08c6f019c7e94597878a3db224ec74b1ead07262e281c8883b019c7a643f38aba1b421f8c0791dd10fbe03c87e0824705fc09143ed8e961aba107c1c1041d0f7e1e3841c832b05ec0ca41eb837e07aa0f4c1bf03d107960df81e483cf06fc0f3420b8382082a1eac74d0c6d0c4e1e283f08563071415841e3837e078a0d1c17d03450c1e3a3875c86070de473f42d180ee3b52167c5ff1141099603b8fd083ef01ec75f418f80c2019c705414986ae0d4418c400b801638b418380611f8e3832011c5e1077e3eb41ef400b8292002c0118603014e01ac76f402382920f14053800b00d6008c71385e307da0fbc26485ab0bf638bc71a818f1c5207dc7068e2b154e28747ea83351c32012408c826b1da107de01185e30372017c13f8f9503e9063e0058149078a029c03583ed099238bc0118e270bc6181c19187270092063c7154149814e002c1fe8e2f03ee389c1678e2904ca046402486030292008c71585bd078a01ac78a83f31c7212b42ef860f0f12220c19388950566215477c8144859f086c7c14265814e0ff471781f71c4e180c0118e2b078a002c0358e19092a3e64776881e83ef008c2f18149014e38ac2de83fd1c5e002c78a8e3903ee012408c826500be383416784ad1d4e122424981451c6e0acc16b8e290f120c9a167c00b0232029c02483c500d60fcc7b185ab04d703ac01742658046) (ReplayFast.packedGroup 6 0x41c636286d30b6941be20884090bea3b1a836c83f0ae141ae41f8572a0d3185c1f38406819f033c0ca50678a2e144426a5065833640967678570852307ec146c29106a20a3240dc527204a206a831c659087141860fd905f82920a2a82ec0ff051d416e2428122a0b30e742af8768a0af17540f3502b824a40aa76cc0d71db141562ea81e4a0a707ec14550518a66206a21ac4150869413e31c8306a09b08147b2504b879a0f2c824c7270fc1411e32b864f0b6941161c98766a0870dcc35c8756a083031405e802ea07f073c114503d854a0b8a81dc511087d40e6372814b063940de20a8432a06b1a041d5828b206701cc1475031917a1da2817c3790a6e18e43ac502d839e0b82815c6b105c540a620a845aa04f01cc01750259172203c2b650238cba03341335021873a1d9c80fce73033540763388768a0370d5c131501987420a3a80bc6ed0ecd403e079828ea01b01440f1500782961b9418d500583f60a22800c5d103c93fee03c8ee0916b01642f78087116a0f927dcc5cb1f713fde2e88f078096079a007c00f05823c1a7facf0d0fb71f6c0444fef808a003c7578fa69cfb01c473e4fcf823a00ba7e2c5ef03e93eee23887ec9f5f3d0c7dc4fa9806e3d0c6fe4f838b7e18327bec0751f493dee01c8ff11f4d3dc601a8fbb03263e7a7acc0591fe1388624d8e209ccf00e47c84e65910a183242fc07310bd398e01a8f949cc3013c0f34e5f89923b1a414c5cb105139561078e871fb9393e03b83091fb9391602885d705ba07a26fec5bf1f710afe1fa8ede801b003415f868b1cc50afe15f8dfd1c8302247c588850c2138ee3fb82989c4b178401b85bf1e31387e2df85dd1ef9385e0198e0780aa02126f8c059056900366f88f8b110a00326f9c2151f0537c615f80891bf90036732800d1cc617747ac4ded8066177478c48038b1618323f8c41f1e651eee026818d16061b8c24482b31f563efa2c5c88509873e2c04443b185a604fa182c5bd1e31095e2de825681cb17742238fae801b393c73280e51caa179c15f8dfd001a00e47a98447020a397a12bcfbf1e6614b4238843510061eea072c00d1cca0afc6fe8df31bde01d47db8e5f01ca000402b80591c4a390404487a71d723bbc72782571c760c1402780511c0e3ea470f42579f6e397c0e08075078a22ac12b8e071c3e028c7bd40e59cca0afc6fe80e51c3e00d404087a510320ad472087a71dde3ae40068fb71cbe01d46f98def1c9e3ea470382571c76013c1824257857e37f401a85f50b96072c7ca8f0d058a39847228e6707f608747c240e5857e37f412b8e65001a3edc72f8075057e37f404287a70f4a3ae440c82b51c820ec40728e0687630ec40288e3b1156393a1d8cdf31bde393c4558e3b060b08647b842b58bd2130a072c0fd001b399415f8dfd1c2e015413d800d1c8a0ad41d888191e621edc0738e410bee08742c580e50136027470383e11caa01ec255820f060a0a3c11b87f1031a013406a841f0216397c04284630fc61ea23f8ce17001a391415f8dfd1cca0ec440c80e71c820874798805507c2395425582eb0bee01ec1328e252016387c089867b82b219e62568ec68b17113422b8e5f1caa01ec77343b1801a391415a82bf1bfa01543d28080856b0afc6fe8031006e00d471d8e1f0446174414ec2d303d1003615f8dfd001a095e01c8e4e801b0afc6fe8e6500aa3fd43d28f3107c2003472a40e78bd220c2007c2c11f9d00367328df11bda09ec15f8dfd1f8a01547fa87a70f4a223c3d487f71fde1edc07380e5001e003404f8eef05320a742c583690762157c3b388c1118e1fc41a187d504ae0ad40cc81cb05da161c151458b8cf2162c33d4fef9cca11347f783f71cbd3f1615f8dfd1cca09ec02a8033013a3fd43d287b701ca113422b8fef1f8a397a7fac2bf010237f27f7c2bf1bfa015473284571caa3b9403d80811c821e942f4881910613f9603c8ee49fa7172c7994fb78bea3eda7dec5e900663ef27e7c5c9039522ae2e588aa87ab10641ea4fcd854a0c6a783cf07064d3f161fb8e549f7b09fc7ba4f459e8a07d27d4c2bf1bfa0ffc7d48e549f6f0fdc2cb4fa99dce3b9472f83fb085639fc7304f378c06083a1ffc5e700b600cc2238f36857f041c1ff82bf1c8a086c72082271cc6178c1108e3b1c0e00f412687ff1dde21fc7accf590c190ffe7d48e0707fe3f147db809907fa101472a8fbd1c9d3ede703804b1c9e38ec088824d1f6d3f16029806f00da01a472a8e4110ea385a7decf571cc53ede22f842b087a2caa7becf7d1f710afe15f81071c0e3f3472f8e4f087a3db62158a1e857f3f1410f8e411f7a3f3472f83ff1f8a101415f8f6d00be1f9c04e8fb69f9b1a5c7e24fcb9d423cca7e2ce631f52393c15f8f391f6d0afe1ff82bf1cc617742f08e651f9e395215fc3ff080a0afc72085ef0bd239547e58e64857f0ffc20285db064637cc6f7806d043e3f3439e8f871c76387c17282bf16793ee601e824d1e553c3602182bf03953bce03182f31f3522fe26488be96df01140e58ef31ed11bc615283a306350ffe6f98def1cc23ee471d804b1f8a01bc7e986f11fca0fe472783ff1c8212ac7f78603041e0a941d18e8703ce175c73384931fea1cfc5b784a70d320b647864ff59f8a393c7308fb91c76012c7e98df31fde37bc1ff8e410956)) (q (ReplayFast.packedGroup 6 0x3b4c67990150f521fdc6f68e66a11b154c83250159dce00c428f85150a1a146c7038081194e016c4578fb7087e002c2168a3899e700c461a82311a5a0c246798057010217742dc860a9e33176c30185f71a3e34b402d85b91e313dd60c0817d164e09ec733c0f9194d20e60828c288d3710941a5835d04ce15544a386331dce17140e487dd1116192421687f71bda0a7c0c0817d0d3603e465c469b875e05ec0be846f88de06d2212cb9506960d74133803d0aaa251c773850d0a2a147c28d8839006231c461285c51e561f6440c8e67084a37c463a44258c6631c42e280311e561f7444586491dde21fc3ef8f8b0fb206dc00d801d100a32342fb8c7d107a0ef421288710d36188c2da44258bce32047db84249ccf0d2c1ae8267030205f48488b26972b0d2c1ae8267007a15544a38ee7172a31c42e2863300623cac3ee888b0fee192441e81031bda31925cac50d0a3e00f4220834b06ba099c2aa89470c663b9c5ca85c503921f7444587f7100e192441e8ded020632c26f6c27b05312e5668d8b7f886225a60488b2a928f3b9c64a851f0a1a11046c58431147115561a5835d04ce147c28684410aaa362c80a8c948aab143428f8441007a012c018834b06ba099c4a3896918fa30942e1855518ea083c2ed85f7211a32324b4c18102fa094c4b4843116fe2e5407c8e64972b2dfc28a8353041e18043b68b9b0ce22e524b4c253188225a469f820f0c0617dc6bb8d8300b616e46f6496984f22c9a4a3c04b0062251c12989691882399c69f87f384f217a402c82990fe607d2733c2191b0617742c58fb292d310c42e1888d900e22347788f32928f012c0188c7d184a170c2aa8c75043232342ee908c8aab06040be82790bd201640fa87eb1f1603e4212ce0718c900f61a5835d04ce147c0bf83530a1a0604212803d037e071c296802f088215544a382531cce325463a9095051609e4646862d12fd251e1e2850d0a3e11041ae817b06a632446f28d871b42251c1458d5304f2260c059891e928f179c01f8217043231546ea805b060915561a5835d04ce143428f8441084a0d4c4998555192237946c3842b1b76251c8498105051d251e13d8105198515561a5835d04ce143428f818102fe00f422081bf005e071c21283531cce0a2c2aa403d884a0d2c1ae826702fe0d4c0c08f751dce24cc01e828f0516070401789691dce05ec48d8c911a6202c44a3403d9dce05fc0c09093213215546f28d3104f200f46a981c1005e251e84e89471ba91556849818102fa03e40bf81811cca07042aa802ea133424c0c0817d192a424613d80f918c93b9e773909119213dd628f850d08813b9e12682531a613996732827b04ee355a732c51f0a2a143428d8cab04f23bd2691c18102fa03e24b8cd3f04ee32c2296c17f030225c2212c42506960d74133851f02fe14340c0852d049e094c63881bf005e11041e285a303ce1a3c41e899f1843025c316840a92e706040be80f904da3dd24b8c1e7037e168c017452d86960d741339099084a143428f84410a5a24cc4b4c105107924d61c883b2926705fc0c0896f12e200ba41ec83d085a10a463e483d990a10c46bd452d86ba05fc1a9818102fa0a248498555005e25cc499852d12dd15560be897512e224d4296c0e1196210c4632442586960d74133909902fe0604212802f1b0e0d2c1ae82671aa606fc6988c91049a25142d5851f0a1a3ee422087d912de20642158dbb0a5a368476f8ee7012e08b2296c18102fa17bc033852c884b0d2c1ae82672132354c6488667030205f41e28d871b4200fc2f78067084a34c412685cb1e5615543ec44259aa60f146d080670bde361c01f85a3030205f40f384251baa089462a80850f4a155640c852d8f8a116e0fa8d23198510966a983c51b42019c2f78d87007e30841ae817502f60d4c2de8e651de220247df8f3310d60f8c1f2852d084a11c42aa8791107a116c06b82770512247c05989689ccb17bc73250998a3e05fc2868181038200bc1e285a3088242646488d871b4200fc84f8d3103ce085c10c8c551baa428e02d90a18bc20c1284fcd87007e09344b8842b1b764274845c68d1ba9251e6c385cb049a00fc1e28da1128e087c8458c54a13b0f146d087ff12da251c3ef80971f163fcc62a50998a1a147c22083c51cce093c2e28971213231f46408045213a32342f08f7ea13b143428f8441049e25c484dd09918fa10a43468c84a13310c4216868f1af5422e02d8fae9ccf168c1e28e6704a625c4218842d211635ea733cc7d190231c42e181e7042e08646128e671919425e2f08f18a12b325464885b906960d74133817f06a6060463a828b04f2424c1278c71037e00bc1e28c8100ce2122849c17f030225a44b3802ea123093c638508f830205fc63e85dd0382423401783c50b4632040f382170c1a3094442803900b63e32846c04b10063092845c46d12d920be25a882f0915422616a81e4a10f07f40ff8ec6a10b02cc0c550838c9a19542da50818ba6128283fc5291d021d6283ec5650dfe059c26a48158c521bec1f3867f03fe181217ec38d05fa0ecc3fec7fd102941ee09e86cf094d41e62328410a0d3057c0b2802e8d87119432c854308fa139483484a10aea1b0a83bc5510e8a05dc2958790a0eb08f41475073878e10e221ac5270869192e329864b0b69) (q (ReplayFast.packedGroup 6 0x3ae440c8f330b0a20c40fa8425197d2dfe7b982b48f270c1464c8c51193a2dfc2368793191a32fc6ec8cf30d56353a679c0551f7932761828c99193a36723f9c7f31a0d32761828c9916fe376464687dd020a32fa64cc693000d31b663a8d571a861f746554b9f8516348a5cdc033007231f25cbc5e71ea52e2e19782e296ff1a240034b1b806e00cc638483d903220c465f47b980b63cd47f3479386ba0d4c0c0817d01f23b742cb45559e0a0f84658442584da348a182c83d0f26001c4a383050aaa00cc303818102fa1ee46bb8d7b0bc23d4c1ff84491b1632c42128b1a8f7300cc3dc90a31b29155641e80070f26251c18285551b6235fc3dcc80710d515564a38007107a1e4c18286870f72362c787803310fe221475c8f8b010215545bf47b980661ee443f88851d723e2c43580810aaa34023dccf051e4a176c2ef87b91bed2dfe680886b19f50c16644830516fe31c401b8b8b1f16221463e8f050d0e32525bfc305078a05fc0c081bf0baa00bc63e803100a231a45bf8b8b810215546364b7f8f4e3e2c75c88851c423c147928c99192a177c2f18635193a31d43538f46860b32042f0805b18fa00e418249478d2a001a42dc05b1c4920f600386950fb631642ee8c41184a3ce462447dd813a115c78a47db8d0e001a3dcc4c71d8d1e4e3c98e4118811eae02d83e48f2716f40bf817b0f26183c7ea887f110a3ae47778f8b01123094616803f1f723efc7d38c350912317402882dd028d1e4e3c9887f0c211e4e2f185e102fe060475c8eef1f3218444428f8b011230946228c39185a3ee40e08c3500a20f14017457b8c6a3d1a2aac17f02fa13240b6445b83b60982201c17f02f60502200c581077206d201ec17f03023fe2004c5a50cc9001e003803d001231540258d311b0e32440188fb90fbe3bc445581e5821a36ea004c00706960d74133803d1b0e324401884011a62014467380091baa07942018da10aaa3794782845b10fa180c40c8df11aa515566918287128e354a22dc5dd1e7222946dd84950b2e0fd46e54403830205f402d85e1010a3e2c07c8973110a354c78282871bc90796003834b06ba099c01e8d87006232442008d3100a200246ea85bd19ce330c02a8e171ee21e9c3d28f8b1b963ae440c888510d6227c6dd8d5303ca183a1fbc3f51f4907962ef85e11bde368426383f510b500266c384011a62174467380890f4e1e943d58eb91dee206477e8e211bd200241fb8da10806354c10c85f703ca42247ee82b31ada0bac1934403830205f42f7883108b50fde2e885f507ee1cc41fd87930c62003410c82231aa6022c6b643f799ce361c0bd850d0a36372c2518e7f092a10ac6dd83f7171602cc58040098ba2002402d805900ae36846a98d0b043215ec0f28dcb05661ee2200cfb90fbe3e2c2018dd508023fcc6d044039f721f7c7c58e17010a387c66180591bca348c1438d5288033ee43ef8ef11f16385c4558cc31f6e36ea040c0570101001e01e834b06ba099c00384010aaa100a305c09d0171100e01e800708020d2c1ae82670806147c2868c410862110401e800708020d2c1ae82672026100a2aac4030a3e1434220810d04a61552201c0310a3e1434612804b0092110463e8ee718e231a420187dd1919155641e8a388807170c3ff87df1dde3bc443f8ea71f3e321464484031f4a3da46404401800e00f4018860b080232042aa8c8d0b722e5c3ed8b7e972f00c40288c7d18d22e5c2fd8edf07ea32244038f9e972f31f46428ea7100f3d0441344018c16001c01e8031100e31945cb8c8d0be200c45cb8c8d00b602143d387a51d723bbc40c8b9b0802086463a85ef0f892e6e63885c516fd1006018805118fa31a42e18f331cc6388441e8c8908023262403c031100d2dfe7738f2b18e1201e02d818102fa03e41438b9b18e9182e003803d006215544038b7f00b6182c5cb8cbf1a460a1c6a78b9b8bde25ca5cbc05b0b72425a305c60b0392360a305c5b90bc2182c70b4b7f80622dfc1298d9d172e1e9c3fa829904da348c7038cb4972f16e475c8d77172b10c47994b7f8bf611b476f4b1b9b06251c69f4807907a147c286843f0aaa01fc003834b06ba099c403810e928f01642f18972900f035c129817d163605ec574807f03022e2420884dd0b022e5c5cf80f90a564194340839d17351f7684d8a388d373fc479945558d16001a212c28701f107262188eba800f0d74212826d007a0d2c1338007006215540e48c25009631f47738c710b861a6a0e4c25305321fd44448eef100e0724620804b1a35155628f850d192a3164129844116fe362a003c42504da001c2aa469b9e56189e71d87dc800f0d741a98425051600f41a582670a3e1434220805104da00c4003869b0c4d1fe614c8f8d0ff11fce1848f788d3702143d387a91d721fdc14c825318fa31a42e18e631c423ccc6448c99107a423c64682190bee10062008f868c4f09b464a8d8b04a610c459582191c6a3762003c00701121e9c3d48eb90f661fdc34d8c950c4e362a34dc05700b61a6c14c825318fa31a464085c31cc6180c7998c8907de20f234dc63318da33ec12984311d69155677384c38532130c3fc442586960d7413385551dce251c5ca869b186a10943f98d16884b15545ca869b084a30d41a5835d04ce00f44a38ee7006206040be8f751e32) (ReplayFast.packedGroup 6 0x91461686890536099c62a87f504a625940c24245802e100c24f84891882317401f85c7048a20843fb829b8d120a6c1298c54848b3efc62041858f66117c60b817500761e340c280b504a61a2462a4185822a06143cb8a5910ce15ba0adc0d7021e00f40ad8c3900ee30c425b84dd0a2a146c1eb84d3184a0d741a5817d048a09ec62c868904ce31541298b1d01c22e72122c03d02b630e403b8c3109ba145428d83d709a6091418284b7184a0d741a5826718aa094c51f430586ba035c1a982f18d120a3a122c03d00ee30c425b84dd0a2a146c1eb84d308da2eea0adc03d0bde309404e80530f8a1f9c3f588190892115c404887d189231641f2848b095a31843468c5102b638ac62e41938df213420a3c4b7116903e60bf817b006a2c6c1d88c68807b251c01e4083808a172c0418fb8812b178479240839d5e3cca01ec7db010603e40bf817b093200f410d8217012a31c46468c9518fa31e402285bf1e0a21fc75c8eef1f7e072c7938489056631a40248146812b020c07c8499007a085c1228095060a0bc40c9818e860b147c04180f90a1a070421d8499007a0d2c1ae821704c2091400380910a5902560e0817f03020f14301802f012a3b7a122cc851b7e36dc70f800a807b126404180f9038205fc0c08305007a32146db8245078a3cdc017826d0096002c3138dfc848b00f46df8083190a36543ee8101197100f604180f906ba0d4c122804b007a112a122c08301f21264182851f0a1a070421d800706ba0d2c130852d048a180c0498ede848b147c286843b165a0914309842b12d1184e6bb84471b1514b60bf8181005e24cc2d185af0cca25d4230877b12ed0c16120852d0c260c12296c04b0a59184e0e082f102fe0604309818f078a00bc01880490f2609346968d350fbf177479c479382f631c46468c9518d2172c2ee88a51e0a125443f8c891dde0ff40e5812d15cd184e178817f03020f5c0c9824512b22d44049802e832709342158d2d1a6a184c0c94499810603e41ae8353043e17dc225c20f084b04041474305990a093400542f1893231f207cc30501f1063e28f85150a1a146c640824d115d03e622580f9000e1e4c0c78e650d0a0bc42128dfd0fbe3bc44358970884b32fc13b8d4e85e3345c13b8ca6831f1e4c1a9835d05120d2c225826102f6063c4b3891d01663cbc4c0418f81f20d4c1ae8289031e020c28f817f0a1a060421d82f1084a00ba3c9c35306ba0a240c78083190231d46328277078a05fc0c08425007a00bc76f80971291109604980911661063e07c808306ba05fc1a98181084a0c14144818f18ea31942248277166a2614048802e831f0d4c1ae83050512147c212834b0896098407c80830a1a10ec3c9842b0fda063c1268968831f345c0c78875194d1fb60bf8181005e24cc4db824d0f53112465347939a3632c469f824d089209dc5c044c386ba0d4c5cf4425860a109224cc24d1a3510961ae80070a3e143421d80f906a61092225c0f90106001c28f835d02fe0d4c2868181037e012c21d802f05e20c14212c289084a112c7328685093232ac69f844900c2210a24cc5ef04ee32c479c8cbe8897260c4c3842b089232c2212cc7518ca0f462248277130d0c16080808285e30f140418c811aee10ac08083c51a860d741a98289196a09dc4c140f9810605fc0c080f91b2a0f1417881bf009600ba178cd47190a020c1ae834b06a60984005824d02020a2465c8277164e024484940f99a8e020c1788c85000e17bc033818102fa03e465c809d0fce115c3438dbe85e30d741a9825182020a22122c2511901020e12283050f2620c40414251888e32520c9c44708c5020e28f817f02f614340c08c8d18a236dc6ce8033077e016c1288083049a34b40df843b0816360c57f899b133e02b4017805119c63d4475c878d02520f42041cc8d18a236dc6ce825100b600cc28f817f02f614340c082f11a5a06fc21d840b1b062bfc5c4899f005e01440ed8ce317a604b4041819307a10bc6128805b006606040be83ff010a3ebc6ec87a70b0a1ecc3058cbf12e603e41438d4e84a310ac6c14245860a1e4c4188db70fb637646288c1f191a06040bf83c5084a070401780310c0605d46c1842b115634b40288ce3098609441228bb51a0e015c33d808305d61e9c3d484ab1d721f8c10a83d108c635a424c848f0896111417882ed0fd92ed60c0817f078a07040178031191a36dc4558d2d00a2338c215860301121e9c75c8e7f1cbe371a33dc0570226020c3d2900b0cf5130e18284251062323462887931b6e360c215818102fe0f140e0802f006222ac69684c30a3e143421d8a38898706040bf83c5038200bc12081d11e6e09b426148318d22001a212c425000e1a144188c390f2610941ae83530516316413c8c49184a147c286843b188210ac599862d176920c62128007106231d402c8b9b010a1e9440c82b50d0a3252418c793084a001c3428033078a05fc0c08831037e00bc0288c9900b202143d387a51d72206415a8dbf1b1633ac2158e7f1fae373a64cc831030205fc1e281bf005e01442fa8d471a7e335421580890f4e3ae473f8fc91a9520c601988311a8e34fc68b88ab9f723abc45548318066016404287a70f4a3bbc40c82b51a6a3ee46c544258f260c146468c511b6e353c6c18059006610ac04287a70f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x35a475c8eef1f7e38847ca81cb091237746e3843785661cd44c744019b0600e4003817b0302367402d84011a5a097c02780d5083e10dc0428db70f4e3ae479980fd0b0a32fc2248f528803016c6c18257009a338c2e5805b0072001c0be80851fea1e9c3d28d691d723bbc7988fbf1c423e540e584891bba371c15985d30e6a1b7c3538de1103e1fca12bcd830b9600e40bd8181010a1e343d382411d721fc406a418f80b221220bac12d13c9039e2c58f04814f016400b803112e500ce01e8053014e01cc31380e718ea00cc0428f8b110a1eb2073c03d014e01cc31380e702ea2e6c01e8053010a1e9440c889704f200f402985e300e601c4687852d118610046b74175807a014c6468d4f1bb200cc5bf40a781ce029c6ce8627190232d46d28e171f1622147828d76814f029c073803d00a6063c2f0879302ea00cc0428f530f4a3e2c798888504ae11442aa8cc488a3014c03b8ca3103e33342f080070baa009431a8f470d1a183212bc44908ae02546bd80070d12362a0bac5e102ea306463280890f4e1e9475c8f3107c60f94228845508922e6c12b8c7c8f2700f402980070f2600cc6328c750f461abc64a868919091e4e03f803d00fa1784029817d010a1e9440c8f3107ca12b43c987a919551e4e01e8053010a1e9440c87928f53217431b47938bc23d4c2248007113e31b43448d46860b107c794418f800e32fc64687dd0d0e3762053c0e7007a014c58d80850f4e3bbc0538d9d031e1ffc68f40a7807a014c58d80850f4a3cc43c985e11ea6029c42d8304814f01fc003868910b61ea40534793807a014c58d80850f4e3bbc6968c8d1f72360a182cca707c234d207cc689000d039e01e807f00ea043c01e807b01ce014c003868901f2353c68b8fa918e903e601e805301f2376469a8fa9192903e658d803d00a62dfa073c03d00ea01ec029801700fe001c182822f0f261a240738cc5197e32ac7068cb081cf03e43d28f8b103222143d6883501ce37623d6cd4f1aae3c1469f479380fe00f403a810e8d1b16ec3538cc88c4f1a1c00340f9810a385c07c4305807a005c00385d503ce090403a807f060a043a1e8cec50eb1079602781e4841b0d741a9820d206613120f2c5d504be079a0a8c1070079001e6c3800703ca01b462a803900e6330c03d8da100a605446dd80850f4a3cc41f08de507a2178484543d1800e079403d8da100e6330c0368c550072014c04287a51e620f846f28f8b110a05446dd868d1e4a37520f2c00700a6354c0f28c550072189c6d085ef07a205446dd814b020a01f2313cd5303ca315401c800700a605446dd807500f2330c6858277010a1e940858627013a32421e8cd0b00e202dc66141e582a20792003c00702a2042c6dd418582fe06040e0807b005d05461e88d311b0e172c022845f0a1a147c21c818519860544648817b03021e4c62a8055010a1e343d382411d7203540268ce71fea398c6b68dcb080305ec0be84008f270d741a5817b0302011c13180d48f1b172c022857f9e863caa1e8c151192205fc0c081bf009e15fc6a9878d005e361c1e28da100ce17bc1e880fb18aa00e44b943d182a232440c0804f02fe1e340df802f078a36842bf8d5306ba0d4c661828907a11e363c687ad1a151e363c68da10afe354c0a581850f26330a3d6c78d1b4215fc6a980710d5e330a3c9c35d06a6035c224827700fa0a240478bb68f1b014c2bf8d5302a23244027845f0a3e05ec286818100de01d462a8cc31b0e10e401c80d5048209dc3fc457f8afe014c039806d00f6330c62a8da10892288410c8dd50bc23d522bfc1511922013c0df845f02fe060401783c51b4206146618449134615fc10b8219081515fe0c0817f037e0544648804f005e0f146d08cc3089225620c2c15101fa32420a8c0ab0f26330c3d987ad0afe31543c98cc308be02ac3df8dd5000e00cc02c80850f4a3cc440c87a703da06e428f850d015610fc0bd817d00ea01c46d08d0b030a0efc2f7863707ca088c0aa8151162a2b8c057878c8f7f15fc62a803300b202143d38eb910d6361a3d9cd5300e600f23d6cd311b0e15fc62a8033115515fe3c98cc3015615fa3c9c0ab0f2631543d684491b4201bc00347ad8f5a354c06b845f0a3e1434055843f06ba0d2c0bd835304ce0a2413b8af3177e02cc5c047ad8f263154055806d000d1e4e06b845f015601fc087462783721edc40c81f503e2038c2c6814d0eb9184e2af819a8aff01a4003456f80ea348a296cda51a1e355c0a38dce893314dc1bc875888df39dc1d9444b96a22cc40708b12880701ec79b43b18a6e1d62182c34b06ba099c01e807b00ea014c34483051cca00cc3fc4305807a014c63a8245192906166a98d0b1b4235b42f788c282b700f40298c2502b630a40398185060a3154129868b1872091462c43058d22061214dc68518b1091613c87e50569061601e815b185201d46228073187217bc6128c51030a312479c8c40830b056c41c412f8f7e04ba0adc0d702b61a5c087415b807a056c622807b187209dc029817b02fa31442f181850f5a0ebc237415b81ae043c0ad827b18b20914612415b984a056c1ae80d706a60a3c0c2824598821a240e48c54830b035c087415b81ae043c529815b189a15fc0be817b036a0ebc01e83bf184a0274029835d06961154228845718b2) (ReplayFast.packedGroup 6 0x83a5ddc131026e00ba5dbc53d08712ed61c08f5e973f126c4524b9d86fe0d5c165826097370d5c1a4835d16392e5e567815514192e2e1ab834905c12e1607a802e97030aa41f64b6f85c20b8c02881e68df31be47894b35854e00ba4b8c53d12e21282596c1e505cd1c2635882e68e071c243814b1d9d263be41b14b1b80e63f7258ac2a906c52bfe1e2840684d309a41734af3804e05c2571c411080e01bc76349b78ace0eb43b6499b82760652381c7030b69263e27884a6930f0e3474049858f420eca4c1c303024a1ac425349818ab2066a4bbc38501a6099a4bac3a506c525ce0aa8559033125c628b843892d3075c11849658b6a24cc103831884d30d5c13449478d663f82499c6f70dfa16d248ec2a51e79230e0e78230916f0dfc0ee88b5846e098a455c67d0cfe16d2439c74510e5225e2f18fb290eb0db483f485d80b2021a421c5cb16dd1efe36787be907b17747d948398b7638ca21ac461086920d62af902090630dfc8164829808a3e4a3e2c05f0f891e261e187888f170f0c3c5478f87861e3a23dc3c308f50a8e0de82a2846b06ec11a44178782105a3f2c3750fc91ea62af87a88e4b0e5c392445186f2114240fc0451fa51fe60338fc48fe714bc82147f1808638823f6c065103d10de2ea8436830b0f140c247e7844a3fda3f2c53521091f6e29a83b31d1e42123dfc2a502762e2a3d9c55f116639d445e819b0f5b09ec82c47a9873a1d9a3d1c3790a6e1f2c73c818920560c0a3c9c1fb1ec91c962ab90168dbf1bdc37e90828d57157c73a88bd03320bdc3b346938aa215c2344c37f02f60324743850b032918d62a6852b0ae1189e6458c890a4104be04e803b025d15be2b885559e2e1d9a28fc3a3200913161ab8347039e098a261c28b051e028c813445586fe0cdc0e7901b2059114629b818a889712ec3c84443875a22da21bc04f04be07aa1fdc21509890d4e01c90a285e3016444b42c58b7a3a847ed429b9d723bbc41441c78be61c94318417580d63bfa0adc17f030211420abc4c70e21054603380e481f31b9c7f040a79f8207d2019c2f302ad001e003835d06a600cc0a88175185203e462482c5014e30e41448277038e056c5db41c7889a0a6a0adc03302a20b141a9817506ba029c1448c29187209dc3168b34814f029c0198151189a0b140ad800705e2311462083c5030a11540268c35185a3eb40e38c3c85e30b140a8803301f231240ba8c29014e056c00384490d5e30e422a8c35188231341eb85150a36172c022840916a2087461e8fad185a1eec61884d317090b160a8803301f231240ba8c2918a20b14622844900c217841f18e3718810b16053803302a203e4628817518520f1416281851872110c62042c598a2005c620841108861aac61c40f9800e05d41ae835305e2001c34982c5006605440ba8c29014e31340ad8c5101f2316413d85dd07f631141e28185009a31047ea8c2c87f70f5c22b840d176d0b16019815102ea30a40038c3900be30e43448c4118b238343498c5082eb00cc0a880fd02b5029e0538151889601bc0a840a7800e00cc053844b18820fec62885bd078a05d40c2803102b60134616804f186a0b1462e862718b2177478288a510fe12247778f27039610dc61e417598820fec6288c390bc6110c7928c2910fa01d440c81750bf615bc763826d099207d40318c3082eb01d426140a78066056c225800702ea314407e80a71852056c0858c49078a0d741a9818518720a2413b868518b211345db41758066056c620844b078a05d40c28c3901fa110c61441758b7a005c0ba887f1e0a183462c85df112a131c630444b8066112c0ad810b089600cc31a855502b631042de8c450bc23124306887f10fa3cc428f81759dde3ae42de817b006201340278fbf185a30d40ba81ca8a3f00cc0ad851f00a61b7c1f1451f8a3e1b7e22486de8897112c0a8451f82fe06044d089a3005d112e31a835d06a605f403680690512147c2258cb48a3f043403680690a2a147c003850d0a361e4c65c8cab10661a1c77a47938c6a0d4c036835d00d20a240be844b811a112a2aac5550066314408685551b3a00cc6288db702a201b40348d4f0d5e32fa346c0670f450b1671082c51f5518d62aa8033000e18d43468c4518a230e403387930d1231047068c588f271a342aa840a8dbf03f4614468d820e023c01e46358c6a01b40a846358aaa11b420545558d22001a296c0450b963caa019c0070d2200ca22ac21903c910060128f4e841b3d0c1064257888e2e5a106c5cb1e19071e28d8017000e145410e82650d0a083426a8ec2814f005c77240339c82360c01c84011a9e071c6ce80330bde016404280a7107a1e92019ce410802353c02c80331b0600e403f800704ae021469687a70baa079412f81eb1d7208bc16982d519c638846ee41c79c8210046a780590066360c01c800702f606040e3801700ea095c65f80851a5a1e9c3d2825f1d72206406a87c5083e37ea0e3c3c51c8200cc0bf8181038e34b4228c1bf009e00ba0e3c033080239046a780591b0600e404287a71dde3ae403f817b038e172c12b822d1f7e072c0268ce3025a2762200ce410066360c0be8401078a0614026804f19c634b42e58ff508a235a402b87f288a339040198d8308020f140c2804f1a5a172c0268ce30072001c0428ff50f4e)) (q (ReplayFast.packedGroup 6 0x15ca7fbc07906253fd630185b49faf0e744394fd385a2134279bcf37118d15562aa85729f9340c44334fc58aa241127dec6cf0951070e0df81c29f7313c42074fb7872621ca7d5c1f7045d266e1c0899a854f1204153449d855212724bac17d12e91f6e1ba87da9f53196c6e54fa58e5a0b8a7d0c36b0315070e0e182629f3f14a429289ce9f2b17543324f938296135a7c6c60321053e1e1ce908c9eeb173c2e882e09ee72a4426f8a929ee32b2c26f8ad2960f14ac2938525160d26ee293852513750c1e1c19071060d15be2a8856e9ed70e040e282e305c206fc5dd4f5f8a8a10e2114c1bf04513d566f480d49c53031c01742a7854e38a2783c5d51e0d00262ce80089b770d5c1a48dba9ea70b441464b098dae0b82015c02b0b691b1e294852b0a4e2c2224ec6c709393d4636b82e69293252414a8944961f14a42958525161d08a60e082289e9f1f2c3f24f4d80920b9a578c36b06d20db45784f438aa640940cc4f4195a2137c5644f3d86ae0d241734cb980e201cc65c4b359d262cd41b14f37901e15ca79ac55307223b3e2b98ecf03353cbe237819a9e4f0a5450b4f198aa60e448324c398c8621d2579c01f15e51b2e45e8e75046e0e8c61c46bf8d7e1b2a773d0551ed610f21d8c3790f9639e422883b101563b9a74ace950eb12e5e5cb8a829e2b175c36d420d807208320a4c33503f6052428f4f138bae1b820f5c5d503d5318619b8c609e1b150425142b183d200842d082b09df714fc250430182aa0c0277cc5651f4138ee1d18e3a98930aac6244e31837238c40f946fb86da1d6237ac6f50df6411a356c5ff0d5925de32e897698930cd43c9429381ae0a4a3fec3a303f60e742af879318920c6217fc2a1071a38843fe82fe9cef39dc7104ef7870e0d8a658c62319613bc629e84a89dcf18e40884e3787420df471b4ee5855a0c6276fc1fb074632326c1c3931b05121e24383ec9dbb1c8476e42fd85420bf276ec72d07d93b6675d876885fb0c9417e4ed39cea22f461c4ea18c5e13c42084e839d060c0c0928ea09d8b14c474d87f29d770de475d4ec38d6a3f8275dc8c111922616703898499030e6c6404be3871a0e4c5f14eb584920292149c14b0dca199c1494c71874e31c2757c5f50b6933ce1d28cf28fab18bc1174331874607ec1988eaf0faa231c3d490590dca199c82f4eaf86620e742af86130332035c0a58e999d32147a750c6b11a153a661ab87929c0f0de47034301872e1bb418087249cff049c09586d09cf70814144430f861e0a22733c2ab06c539961568e638d7e127271dce75117a31041ab8c389c6f08dc70f88c10fa630e2715c63908793896232843c98f30e6c63c453186e214c409681889c430e341d94e1f86f214dc3e58e791c3d30e61ce8c3892e70e544b94e1f88a23a643ac4e178f960622703c7cb1cf23a0c6fdc2c3060537de2e786da9be308cc05246cb8d9616d26f7c9330e4237b61e484a09bd3013c02682de9bcb005c0a04ddd8706345c1834d6f9e4635ba6ecc2e300a20b826eac04904511aae1cb86ab0f91373e2af839d0331372e1c186d50a7e0c1a6e3c39d0d55184e1ce86129b7f04f476444418a7a110428b84a89b7735bc02582de9b4b143c0d140c1847a03044584da18cce035c1464d9d89ca11f47644d8b82c6413209bc1371b0f07841724d8398a21da26bfc1c303820a2a691c381133604ec6914d77a0b20e742af901e9adf0b7c68f81e69adb07fc1464d69854a1b34360896489c71d34271428185023d926abc47d09ca354e29e84a0998b22f46628745072a05e473a88bd0c260be406b80a504660a3a6a7c45f0d31352e0b1815d005d351e69a80770511350e29e8d0a85f30e5c2af87a905f2066258ac74b162934fe026804f05c934d614782890bfa3f72698c53d1df5033e2a28381019d321615283a5190934b636a8bb499130e946444d1b8d9e150468d4d239a3e398416f4c418abe0e7473a88bd1881347e16f85d705c525d615289749a3704ec6854d1785c217545b74d0f8a8619641834d0b89ce39ea67dc565034533ce2b28167034533ae2ff870e99cf1e7c4634ce38a32142c2514cd59d1e0eca666c6170d313326034806d05113126372814b18913316333905899870de47414cbf89061bd43608b80991b0e746464cb9854a0c5a384c3790e11328e0558ca2986b0de429b8c34996b22cc45e8724996318642da4cab8be61c3a622c559073a1c940aa8c44994f0b2c1b14ca38f3e114264ec06b02e1323611b82891d3a035c3338c8d0c25326614782890bfa32560368fdc992301b47a647bb808a1eea646ce7320b122de32b88b699131bfc642c1670635320645e8c78933715044cd4c7d8a6610b43ac4c7998b22afa384ce83060604943844c7586da1d5a638c70b0ed931b6286904f000d31a62fc871698cb073c0884c618d9a075c1724c5d8cba044262cc55b203931560fd831898a326144644c4d8956135a624c7a9188b39cc0cc4c418f52401c0cc41c5838a2cd261ec2071d39307e1c98c1e9873416476c8612986b1d6474d84509863141481d4c2d8e9a08ec1b14c2986fe077436682e0984b199c34c4c1f916622ec60cc6ab1309305e31581cf04552f4e0bf82a71d092efe29b8379177e0622312c6250d9a1cfa5c2c0f71709033e09b80ce977f3a6c181420f80ee) (ReplayFast.packedGroup 6 0x17e483d8d59195a111c0818d48832f026c10b8cf7044234f41ad8355062e067478788831d623f641af85130a32065c2ff85fb1aba0a2c6ac82f703de353426a8e2c83df0ff45d6827b0a01065e0f7806f078a1d343a581bf0b6a35042eb8d5b032e357417b869d0de612b425c831307fa35320cbc74b0e921c5c781819683df0f143a6874b0e9206fc2ed85df0b6a35746a085d70e2e3c0c6ad8197895a353424984e08137085c787887f1d72026c2ed85e30b0e422204dc19d10321d2c3a481ef0136227c7cd82eb01c6065c2ff8251899e1c5a0cbcf3110320ad47cd82eb113e14743a585130a161d2428c81970e2e17e40808ef4832f12b41f28101196d038e11080e3020232ba071c19d1032022c0808cce813707bc10b8221033a3cc41aa835b013635141f284ad032e094418c80e284a31d341af83550e9217e41288682832f41ec28040e3842e05d466b8d45033a3c3c43f8eb91e6235742458d4d02de025c6a085bd00863efc24481ab09e9026e10b822103de0674787887f1d721edc025835506b606fc22e83190b0e026c66b8d411faa1a346a6409b8bf635641e2806b02ea3b448348197013603ac656827b01c5161e1ad8355042e088422e8319078a012c3a6874b0a1614640df85b51a82175c0eb8d5b0fe2335c0ba811909923afa22ec3c50e9a14741b085130a1606fc78182cf0d5a35341fc85d50bae35046a48d550cf2356a0f7c1ef08ba025c167445d833a20642c3810108b9161e10b8d4500c214060808cac83df085c0ce881903de040422e8d4500c232b222ec89f00ce32da0f7c10103dd09be04b8f7c83df09bc10b835f06aa0a240f78097149d07be0f7850084df0d6c1aa821704420c64000819d10321d341af874904de0a2422e8501113e09e413a8cc68a031d343a48cad04f609d46ac426f878a0d6c1aa821704420c640ce8f0f10fe3ae440c874d06be1d2c0df826f03e6117414585fb1efa16d41fc8d410baa35247538d5488bb025c5d6426f842e1d343a4826d04de357413c8df904eb17ec341426f86b60d5410b822106321d2413780971efa2f842f68d5884df025c112821704420674137827504f20d6c1aa83190d1a035c1eb8f0f10fe22247ec87410e8e1d247be8bdf17c22f74611873f0d622f647fd855b0f7e12b446088c50de639e43ce85910b0e1a9422e83430a0210541bb86490ea51a361fe88be8bdb19c45ec419d90fa20741108217044a0d541ad8f0f1ad635442f68d9f00ce1a34372882505ea022c18c8d0910f61fac4048f4b095a05bc0ce8cc1089204346dc49a78e9a1d2c0df85b51b0a175c3f88dde8d1b089410b887d1e1e354440e85ed1b3e17bc03381bf1bc641fc0fa87eb10123d2c256868d0bf2361484789a68d1b35446ed868d106633040818db8934f1d343a5850b0e921c3438b85b50e42372438c8def1bbe124c04b89a6a11f089410b822110fa3c3c6c28d51103a17b46cf85ef00ce41fc0fa87eb10123d2c2568de300961d2c1aa850b0e920d6c28c859d0bae075c38687171bbe0c5c3f88ce50232051439084a0a0ff08946f182171aa21d343a4826d04f2376c718c5f90d0519e62e0849308520f3a2f6c225042e35443a6835f0a3a0d8428983550a1614640df83c51b0a17b46f186ad1e0616dc2ea85d71b9212846eb8ddf09263e9c1e7803f0852323c6dc80fb07f20a246608277177117b61128217044236141de83c51aa235ac3a6874b06aa1d241ad81bf0dca17b417a831920fe16d42db85d50bae375c6ef869d1c62376c33c87e984da1a0a33ccd5105ea17b403781f30fd21fbc33c86f29c6309e43198e30a0ff354417a835f06aa17ec1458ddb04f2292a787d07f10cb0f143a6874b037e21942da85db0bf63c947878d8ca117379c7828d8890cb17542eb90850bc621946ad50859f66389c6f5507fa0fe4214844c5e10bc63512842cfb31e4a1a1c6c4507fa0fe369c7828d78a0ff41fc04a8d8ca0ff1784782860d0b7235046c488330d2a35f283dcf311032227c6ac83e11a8941966a6889f197941562de85bb1b1d0c7e02f831ea09f17c42fe822ca09b10a42e183e300023cca053c5e3014d0c3e1ab830e902f204c40b90438f9639e440785c9892e0c0a0e6c0390b863efa020c0410b92073281dc24f0afd40ce035873ca063032c21e502d806e02127a5c5ef1e952236218803f111940ae4608e790931409e26f863498a331448224f378aa23cdc82250258a721282284c5170a121282810c107087915562a885549bcb00846f2426986fe073c1344e2b90d21f2c73c8451093202ac715501f8aa20db41c9857310ce21a443788bd1cf21e84822875707661b9435883230e7d40762788ff78c36101a328c65107a93f3e1b88188982f0cdc60b4f5b806e3fca62cc7191eb51efe1cd8c58890f0e043df435d855e121a1a5c35d000e18e41a582668cf700d433d418780ce061a261cd7f098509ae038826a99ab0dac66a47b3871e1eca7e4c5511f9215c276bc4c91fed129e3678ded20f63b5c7e784a6975f0e4c1c7838d175d3e361e281c11f19406e1bb8756804f009c0a0501786ea062a80acc1f20a1007e00f801701a9335666a818a964b15442a9854d1649404e74d9050a00f1f2c22880ab06fe099c1ab87a29ce31e8c22883571ce1401613d86128c6308a43184ff990d2))) (q (q (ReplayFast.packedGroup 6 0x16c72080350432361401c80870f4a3cc43d38eb9030e37247ed8fe71bbe1c646f142558e42378a0c3c05b0f4a3cc40c38de30bd60f8c0fa8ddb07c2111c6608db90d2a375c2e1888d01fa323a0fac74d0e9217f43418287198211243478db8830f1d343a587490c0201c438784ad03f61eac2f386831bb5051e20f8664816f025474f86a481031d2c3a48601062a1c5a038c74b0e9218043864035806a02dc0318c3b1a8209bc03883531a8901c60408d4d032e356c0748d5d107221fc4428eb91f161a94244807081d31d2c3a48729093d02061e2874d0a3a0d84289850b037e02046ae86ad0bae356c0748fda810316f401c874b0e8e177c7198fd510fe335c75c82d30d4a3e9c2448f131ab501c601c87f119ae014416981450232020467b403580c600d4621803500c609bc05b825510fa206444f8c2b028e311c03382b518b61fe413681570bf2318c7ce8c3300e23cc443f8eb90b7a122c0c38c4f0232065c61787f118bd055e3a687490d05051e01a8063016e095443e88190bc61d343a581bf078a055c62781470bf601a42da826d1886175c0fa8ee30926317a0a3c03500c6316c031826f006a095443e8819056a00040a38157189e21fc75c872f18be3e9c6214157806a018c13780b704aa21f440c889f1856051c2f186af05d61ca46318f9d1866132426c414780c602dc2f1803504de095443e88190d5e0bac798887f028e317c2dd8157189e161c6238c5f05d61d4c631869d078a313c75c81b90e9a1d2c28587470a3206fc39a85b5188612842ea83bd0926315c7f08c150c760f3a39ac2eb0ea6318c1af83550bf60a2c62d873504f20f9c5de47538e961d2467545878e92019c2458f4b1ffa318a0abc0b700c600d413785e304aa21f440c889f18561abc798815718c63e746198753188e019c2c384ad07c91d4e03884c91cd21cd61af83550e920a2c62d827917961bb45e346af83e618dc1368279188e01a462d415782ae0bac1868f811865055e3a5874902ae3a5c6238f9718b5051e3a58747028d127e2ff84c70e1900d601a881910fa095605b826f093e1d2c3a382548d4b16f438a468d883e1754280c25f0cc9065e3a5874705aa1cd478a403584de1d2c3a38255016e127c0cb8059016e22147c5887d1e620ad444f85e31f360bac178826d1b1a32cc2808f9d19fa01c40348d791e9612b477f8085006a336a280cd8d0e9a1d247188d90893f4154405425585aa1cbc78a42238c1a095442e414785aa3c5205bc49f04de088c0318c531aa201643a6835f06aa1d246c28039028e0a2466086830bb602da0a3c105028d127e137822300c6314c6a88059093d051e137822300c6314c6a88059028e127e6ed82b50fd63e2c24f8084828f09bc11180631b72051c6a884cf0a0201d42fd8f7d1d8e104427485ed87723d72280c22300c6367c2f682510a0117b611180630bf214062808de28b0f0bac26c45019b3e17bc62980590e923614205803910ba1e9460488191e623e6c3768f4a899f35443a6835f06aa1d241448cc10d061abc2fd8d9e84eb1d341af83550e9217ec7be82890d05051e13782231aa209d468483370446018c62980590e9a1d2c0df8d85007202143d387a51d72206415a8ddb028e367c1e285fb0b6a16dc2ea85d70e2a3ccc6eb8ddf0912124c2148dc91b720fdc4d381d9004205146724147904a051c6f187291b91127e01c8d8484eb09bc19a8337044635440318c531b0a00e413a885d078a018c62980590e9a1d2c0df87a70f4a3ae440c82b51bb617ec2da89a70b6e076467283130e2909d66298d85007235446cf85ef08ba127c66082750f89127e2f7803900b21d24038885d0f4e1e9475c88191e6207d47a5826d095a3ec477f8de319ca3f9c3f88dc90e6a377a22ecd5100b22dfc6ed426f80c609bc117431389123d82128c74b0e921c3438784ad05d60942137c61904dd09de2c18db484df06fc2e8874d0e9609bc2da42758fd63e2c42e426f8c5a23d2128c8791e950896265870c83e31d343a583c51d5d07be39686d8833b3f04693419780b220aa071c4c70e2d026e24f86d881171c8438640698e9a1d2413a4063844a01a404580631b3d022e0348225033a206410b8d511e621d2403385ef0ff218dc7a582b50f8a09b417580e3095a3ec46ed406380d208940ce8819044235ac10b8d5100c634243a587490136330413b805f0f8a07c404585db05d609446f1409b844a085c1108069078a067440c8d6b1aa21d3428e83610a26142c0df826f1bb604342f4827903e6026c17a86ad1bc5026e2ea869880c71d343a480631de60bcc15a85db03e21fa46ed4069833a3cc440c8221042e1d341aa874906b63c3c43f8eb901360c5c0cb85e3113e0c4c0f7874b0a261d2428c8cf9194a3414034845d1a2a133c67f84d300ce1c5c15a85f91a21133e3a6851d06c2144c28581bf078a17fc35685d50bae33f46868d130cf2340c1fc859688bb341428985190dca0bd441684d503e633fc13c8e691a210c4e44f85e3062633e4652845d1a2a0bd431b81f319fe09e41fe8f7d1a2111763a48f0319fe019c3fc8f4b056a09b42568fb11a210c4e2f1874d0e9207be0318ef31f3a07d415a8d711aea09b47184197842e0d6c1aa822101360c5c0ce8f310e961d2467b81972112351403287ed07ca0f8c6ae84ad0e2e) (ReplayFast.packedGroup 6 0x338420484931e3633ba26cc0350e762d8a265c2f719be161407180350a16146424484a919c613642658ce48b0b00d4214842b0a0333a40f28c6a89b31cc45b144cb8bc2132c79c8c6a899716f401a81e519d210a470c8fb287c70bdc0718cdf09960f8c670874b0e8e07bc17b8cdf07ae00d43a6874b069a1d1c1ad81bf19de0b8c17d81e9003a012c02785b5185e102c63583ff0be233b2265c035069a142c3a3835b0a3217542eb8d1f19d233bc254842916be2d9435c8b3e87c70bdc1eb8035069a1d1c1ad81bf09ba338c1f185d70ba2347c677840705f50f8e26e83d70e9a1d2c289851907c6134467884b512ba2d545ba84b79fee16d21f1c4cb096e0f8c66885ef05a2335a265c4dd19c60f5c3a6874b0a26146426584d305a2335c26c8f4b19ca202444344d98e9a1d2c2f985b504a2256c38d849319dd132e4ae8b550b6a17cc20343e389ba1d2c3a484ad096e33441688cd700ce132c1f1887b10120bac442871710ae17cc67244cb99be1d343a58749088e33b42fc85b50e1a254424fc62915fd07e62eb81f889170b5467186e0889f12d4752882e883b113c3cb43d39e6220643a6874b0e9225445ae85b50c0217e46a08d8d083a19c43fc433b8e7617b2189c74b0e921804185870e85f72d6c5a986b916790bde01a846d14390a766b586e507ae144c1aa835b0a32342426d831b097e0bdc5a3427f86323cb2122cd411abe019c422421980a20a72074c5190a16128428983d709a237ac6c48dcd01d200320fcc0350e961d1c7228ce30db107d66fa8e4519d9078e6c8800d0862327a0a3c279166102e61af834d017103a624984b51825038e01a851d0a1610ec0f28438817304241334063806a0d7c1a681e303d2175413340119132227443887b5002202e202fc05f0489014e2eb85d50b3a16f41de835506b6165c7f4805300f201ec0378c331876313c62b8c5f1856178c13a8c5b0c6609fc0718c6301d20c5c03140e383721a7417d859b067607e2043c035013101c60df85d103e1018e3a587490bfe038a01ac147006a086403881f51b3e018c6cc80870d1e039c6d3426f9606337212fc0571f8507d60438e41006a08640438063037e0a1c2ea85d7028e180c03d81d903ae07d412f81d30b6e00e43a38ddf1bae342402b80850f4e3ae47998fdb083e37241fa83f684bf39046dc41f583ea36e46e183e519be184474f87f083eb0fbc72080391bbe37244038fa6828f021c01a821904a9018e0388035037e07d42eb82871af206fc01a81f50bae0a1c03880631b4608646cf80870e9a1d1c0a3841f0856199412f8c82828f16f401c814680c700d410c8071037e07d42eb828708be018c3a6851d0e96142c31c8439081635e4214899f1e8e1a620fac087006a086403181bf03ea09bc18982870b6e0f4c4018d851a1200e421480570d350f4e03d86031cbe0f4a206cd6b1abe35cc5cf8cd887a7117c301807b07a50fde5548a9d0c8628da1f2c50b0a32046472f8ebe862709bc31c81f5010e01c401a82190626367a15fc0391d4d09be13781f5010e0afc2ea83138b16421215fc26f03ea021c03880350e9a1d1c0df82871b5235e471380391e7221fc6418eb91e52107c2808da2850f1d343a583c51fe909be038803504321d343a581bf1b3e375c1e28603050d07d60438071006a08643a6874b037e176c0fa826f1b3e375c1e282878baa16d2137ce41010d07d60fa82559c8236120fac585007210a40a3c8071e65021e03880350432018c3a6851d0e96142c0df8c53188e0f14301807b0b6a310c2db85d50bae074c0eb83bd18ae317c308887f11123ae4043814718b60fdc62584391d4e10a400183cf03ea19140c386b90bbe2f543908c6283eb1d1c55b86b90c7a2e0a0c3c889128e19120a3c667057e1a62043cc5f0c2221fc75c8c43189e19e47d3803f184e042c625407180c6021c6218063010e00d410c8c530bc201c46278fd5185e01440a38c4b0c2221f47988f3b186601dc0df869518ae313c62985e10c2221f47988f3b18663f54617811918960f5c20685bd0e8e1d243478c5b07c222346158c27014600bc4d889b5135e1e043bf8991135a055e294901e80e300d410c8063010e314c2f08c43028e312c0388809110a3ecc34a8c5680e306fc3a5874d030e018c01a80870432314c6218147189601c4619825503ea16d40168077020a05c461581fb07c2055c62d41f58bfa316c1f081f484ab178425683e500c207d60828c2a8103132c0404071806a0864031808718a6178403287ed07ca318c2568070830f00d410c8063010e314c62185bd0bc20efc2ea85d703b2075c62b8c5f210a21fc75c87f1185e061c1f284ad03ea30cc3f68c6300e31c8403841f59d721fc4617889b0102046463181450d3a122435d83cf1f7e18ec0018fe0830f17840328ee3062630ca0a3c0350432018c0438c530b7a17847b48f3910fe21f46138eb91e62061c62d81f5209a051c2ea8c5683eb17f43a6874908921a0c1438c2a828f17843a68747114241340008c57028e3ca20c3c0350432018c0438c530b7a3da443e8f3110fe3ae42f08f39184e1d343a3844701ca41340008c570d1a3ca20a3c25f028d021e01a82191c82016c6c28039010e1e940c38f3104de07d46ed85e707c20f8c6608447020a36e20fac05b03ea0f8c2f5825484df)) (q (ReplayFast.packedGroup 6 0x16047ae872109e213ac6c882450fda01b467e8f63034a3c8a011c2f700660f5c01a81bf004636240f285d518fe0394032840b0d0e36343ee8101196503963438095812a35f2011c12505ee00cc07180350e9a1d2c3a38749037e18e405b8d850bc216e4306887d004625445ad8b4f0c862ca434c80e507a63d1c6c880f91a81039601a850b0e8e14642eb81dd09520bec6c74023806602dc6c285b90bc20bdc306887d103204941eb80350e961d24203840b01ca16742eb80231b2205446a082510c6e13ac43041519b1e36142dc860d11063bf409284f9192a103417582c3064d008e01985d71b1e167405b8d850b72178417b8d7d0c1a21f4798812501c600d41a687470e920d6c3f680f9004633f46a0885f1c9e32cc68f840d08920b0c5a040e5816e0bdc1eb840b0096101c0198d850b721784306887d1e62038c01a874d0e960d343a3874906b607a40728d910fda33f401180f91a823d1c2fe89611c9e3e9207ccf3110320efc0dc86371e961ba4376887116f618ec5b340238b7217846be860d10fa223c43f83bf1b1a111c31986730046255c07c40e5806602dc6c285b905ee35f43a6874b037e03942da86010bf235040a88d8c81cb0f5c17b80b7080e00d43908960816f00cc17b8035037e17440328d7d0e9a1d2c4a885b50be202566c6844716a101966be874d0e96185c2da868b1b1a111c4ac403385ee038c01a874d0e9606fc03280950ba216dc04a85d100ca170c0198043024a0bdc01a81bf016e03942448ce31f7e20744138f310f5e3fcc625804b080a3e240e38d030fda3712072c74b0e8e1b6437087310e360acc6da8dc5092a113a05bc1250e9a1d2c28585190952370c2dd849b12b6165a04ac0650066010c09282f701c600d42858519016e175c25480e50bc202545cf8dc2812b3a9c74f809481cb36e46ef842909362d7a05bc0650b8600cc02182f70e961d1c07285e10c1a229443f8489092a126c75c8ea7016d039603285c30c7200cc02182f701c60f5c01a874d06be1d2c1a68db908522d3c4aa8f3308162084025888b03ce09047ff8ddb1e8e099c07d84ce80cb00cc17b874b0e8e01946de85d50d2236e42f088a50912125424d80b79b6a07bc6e140658066049417b83d7006a1d343a581bf00ca338c05b85d703f2039410c849516a6256c25b42198e9a1d2c6e486150c5225442da40e5806a1474289850b0a3217847ea8f57017737340f28626816f00cc092806519c60bdc1eb8035016e181c2038b53092a126c6e940b7806604940328ce305ee038c1eb803501ca17b424d8b5312b61024203821909b1019601982f701c600d403280b7017603942f685c709362d4c4ad82191bae13642f34219806a1d343a581bf03ca17542cb8c8e81cb00d47b640bb8bc23ce40198065016e17845cf85ec816f1d2c3a385d703dd019617b80e3006a02dc01a80bb08c2019205dc0bb16b213bc5ab40bb89e213b45bb406596d613c45a8403385ee038c01a850b0a320f8c722806509420f34019842b016d00ce1e6803507c6391428c850b00ca128417b80e3006610a405bcb4f09e22d8a019c0351c8a0f2c2f584890e9a1d24019821905a616742ea900d1bae09047b4887f11023ae43fb8fbf000203946f387bd0d0500ce01a8e45079617ac2448051037e02dc05d84f109ca13b430d81e50066323c2f089611dc609ac2c5461b9bae17845b18ee316ee118477440b78c36315c05b8dd68c3700d40f28c27016e323a2f6c0351bd6079464d45eb8b7a171c6ef43cb891200d472285eb0bda0f2c2f381e50b8e37aa2f6c035080a28722f3c035079607942f38c568bd7174401a874d0e9606fc2dbc4290b6d0f3601a83e31c8a019424482f71b86171c1e68c4b0bcf016c01c8ff10e2916de2f38b4e8b2f185c2da406587c60bdc07180650b2e312c02d80390b6e321c2f590a11b7117ae01a8e451b861d343a581bf0ba21a446de84310b76179e4aa85b50c362d8a2dbc0351c8a0bdc6e185c701c60f5c0df81e51b7a16dc2e885bb08121d343a587370c2e25842da45bb96a6124c6da873716b116de1eb83bf0e8e36e420585e116a625345ad8b4f0c1a1acc31d8e6c8b2f01941f182f70799161e3148406879b0f3401a8e4500a20d7c1a685871b723f1c08382668b0f36f46e185c70bc2421443f8eb90996041c64344cb807e2e521e6c03503ca321c1e686871b810f363ee81011975019601a83e31c8a132c214842b00ca0f3434884d98ba200d43a6874b037e37ac26c85b50bee17c46aa88331bcd13664a8895b080a124c6e643cd80a200d47e385d10e9a1d2c0df83cb03ca315c01c82571bce17c42da802d019205021e5cc27192600e43428257192d01962158429006a13640328b5307960f3405d8587191e428c6134587806a07946eb8f9118ad02ee01a9033020e00ce63d8c8f006631ba032c4290856136401a8e4500a20bdc1eb840b0b0e02ec791810718f6326c6478c6f0b8e00ce032803301ca162c63b885f192d162e6478c6708923ba205dc42b006a391402880bb0b46079c0d880c912be04046478c6708c20184774458780a200d40f485d50b0b041c64944d9806a086416985d5201a324c064814281770d7c28e808f1ed602ec08080a8899700d417b80e3143d0f8e17b80e307ae00d466f8585169e132c1f18b5f09b2) (q (ReplayFast.packedGroup 6 0x29c6ad80ff1a9a12842498b5e81ff356c037850b0a320ff439e8cd7095237fa05cc6791d7221fc7d940a78bc617ec2dc874d0e92183443f8eb91d4e00043f480a6811701bc043c3fd0131000e02a83c50062117c07180350e9a1d2c0df8c5318b6310c2dc85fb077a10a42da85d718be021c7d9887f10fa3ae47ec8ea70cf20f3c0018001189e061c2c8808b1876029c1368068811717ec255807b05d63b1c25684c70de6318a043cc530bbe318c5a78b630e42104202ac6390cce353c018c023011600c431c805501fe02e46cf808718a502e60388c4701721f9a07fc0550116008c07f86971b3d071e2ed85f10be617dc6d38dad1a8a18cc34e81b910e106766b0835506b617cc2fb8dad04fe351207fc07100aa03fc6ed8d850072022c01885c3006a0d7c1aa888d191e117482e8402832f09e442540ff8d1e022a02ac0550116390401180ff010e1a3c62d40ff8d1e369a05bc059014d015604580b700aa021e025806f07f2021a02ac08b0bba00c42dc80551006310a02ac08b006216e444680b7006a3c1443f887d110a3ae440c8f8b01fe0154613803904be3ca4637819704da09e42018c76832f01e401c85dd006218e401a81bf05e231dc30184ab050e0b441f88ec705d6175c0f18c8b095a208c64d40ff8c0e3c1444087f710fa223c43f8eb9011602dc2ee80310c6616e401a835f06aa142c3a387490a320f3c0e688a5085e065c61786771c8a067433a80ff07ea12820cecb7116a62dcc32183f508d60a5c5b683af203e1e1202acf0510fa223c43f8eb9011602dc2ee80310c6600d41af835500aa065c33a867701fe0fd46278f99092630bc7228c5e832f09b413c84031875015678288851f16022c05b8667006a00e402a415196a203fe33386711f460a2c598405586be0d5407f885d010a0a3c02a8403195902de01885b9004635e44468c831e0a21fc4428eb91f16042462381cd0912097c67f80b71b521fc413740b7806a1d2c3a385d71c8a1b6466e8f990e5a366a018c02300621a546d14031806a1d343a581bf078a01c40188d851bae07942ea8c8f050e16d401f8d510bb617ec6ed8279109602560868c5280631a3c01840899f4609d2029c8a71f4d00c605b80950062379c23480f880633c1443f88851d723e2c0188053007200fc62b81091925014e01880350112079c2ce85d71bd63e9c6e683f507de014c072c25f1a190226025808918ad00c601a905701f200c418240b7806a0d7c1aa81bf1b1236342ea82871a820a2c13c8847166201641fc8c42812b06fc04a908b0baa0a1c432409590fa206443f8eb9078a00d43a6851d06c2144c28581bf012a379c0f285d5192e0a1c356803f1ab237e47ce8d1107e237447cc8fa703e902562ee887f1d7216f41e280350e9a0d7c28e874b06c20d34289850b0e8e06fc04a85ff0d5a411c2eb81dd04ce37ac0848c57058a1c546e6848907ea0bea04ac87d103202541e2803506be1d2c1a6851306aa14640df84030c0612ac03d8287208e077c7d18ec704ce130c1fa816109a902561af834d0d2a099c6aa810904f20bc462b408b804600d43a6835f0a3a1d2c1b0851306aa142c3a481bf1b3235f41e280711b72022c04a8dbd0baa411c14386ad0bb617ec6a4828b1b8a370413c8f0516762cc443e83e710322cdc37681f2812b008c6cc80710c721a6404581bf0e961d340118d99078a17ec2da81df03ba01c46dc80e5016e090401a861110fe21f404a85e31a923fb420140959b8635f475c87f119be36e42de83bd0a161d1c28c8151012a36d42508fa70926000c1e78b71168618ec76141519aca36e46e18d7d0b7a0ef43a38dc50d3a05442558d490372211417a88711d4618ec5a4415186aa0d6c18c831b00f60f92072c0231b3201c46dc80b71b86022c1208d7d0b7a306c01a874101ca3524255807b1be60bac1858d031b8a1a742ef81511b82217c65d805d0c1221f44428fd91f161bcc25684b9112a36d41fe8fc3189505462ef869d0b7a0ef4319883d0dde21fc43e87630ec2222475c8fe11fb23ffc32381bb000606f43798423085e1d447dd8fbe81cb008c6cc8d7d00e236e42de880b10fe3ae42658c87063e03f465d40b7804636640388db9078a35f401a874d0a3a1d2c1b085130a161d1c0df85d71c8a0a1c35685b519be176c05b8197091502de6e28d490b7a0d541ad8d6506320bd40ce8b451faa312c1fe8db4811735f40118d9900e236e42de80e3006a06fc0728c8701f236f42658eb910fe022c6e185d7050e225c6a4408b9afa16f42658eb910fe10c41de86b1107a37042fd8151011602da0a8c74716c903e63a687471f2903960118d9900e236e401a804f03ce175c6e1859d03ca36f46be85bd077a038c3a380b71456022e3a5874901ca022c6e240e590721a742ef887d01ca2cac4a1863b10e1039631e864312a621c205bcdc31afa142c3a385191b6a12842498b5f165e190c5b840958e961d24045c4c7011501962fe868280672fc44dc859680470bdc01a80331afa008c66d8e45016e36142f0905500ca31fc306887d1e62018407e8cb280c3018422488a080cb02ac05b80350066008c66d8e4500a20bdc03182d300ca090412990571b1101966c7835f069a36142f090551c4e21f44408f310fee0a7c1d78065012a2ca4343826680cb36141eb84070816) (ReplayFast.packedGroup 6 0x161a033c1f3008223d429b80b70326073428280671c5615ca033c3c5079215342a78551138e019c4e640b783e623d429b83c5079213c405b840710d21c7c2b9854b0a9a153c26889c683270f140f98e471af635f402082450a6e060c0bb874f0e860eec2a48e8b0a9615cc43388690f9639e466184510606126401d85c111ee02bc31d84270f2e045434f819309221e2423d89c3119a1f841ee86d0832712ec2578e4b0e42392205bc4f103dd019e2758192808307cc12285371206010422887cb10d215cc2a789c8808302ac12a81f3048a240c0208537137a272421e854f0c7215cc7598498808309540f98245120623d429b81770e86168c00e80b1016602bc4e4897904be153c20a857310ce21a43cb87cb0ff639e41d88cc308660c0c0f4863b09221a7c1598e7909320c0c2e087cb198607cc12a8245120623d429b81770e86097c4ac83c51c8e35ec6be85af0b52168c1dd85b10a9e1e5c08a8041001602dc71e81b900ce17bc8244041822a06dc02087d90eba0f6c3c5425f878a308212ac46d11e9088e1118572848b160c6be8d7b04a907ce47a81f304890866279890283e707e413781f304be21a413785810431097e274890283e707cc122c25f08be39e424c87cb048a114212fc86904be09bc26e85371206088c2b8421984de137429b8903043215c212fc45f04be23da137c45f078a101c31688dc84d70e4c1d9425f8a76073212ac5790afa3a2a122c0ab0c7210f447b42238a9e23e210cc54f0a9a271a0fcc3790f9639e463e845083eb23dc0f9c46111f107be3e58e791306330a0f2ce9b0931077e1e4853903be128c0f1c6b1024a2efa0efc3c9204907361e390730876072631c81c7815630d20cbc493092a2efa0c7c517176d061e023841081ff171481d40f98b221af2072c06d0e79038e02d80370afd02ee114894a816f07042da8401003a3c02041c42b0105022e0228fbe80e33cec67c40699b46111c6f3406386f23a0424c4051865e3c2201acda71bf212d46e840318b020cea011c449088e331a001cbf717f22f646228b208003000c034803509560bac03d860300e2000403f803108be0d541ad80231f463b1c20884c9098e1394684831b0cf6339402882d31c5e018a011c023000200c40458807057d022e001807104aa0002034c023000601c40008031011616e405d8d4100b202dc424826d00d2363205dc03100460004001807101160afc75c887f10c9022e6c28d510072170c2148f591e6502062f182228047008c001800100e239046eb40238046000c03883c5000200c422f80e3006a1d2c0df81e50baa03e482382870bf602042158c8f192e31dc2de818e810306fc00185d5050e01c40008d850176350402c88468047000c018845f01c600d41af8355037e008c6c480bb0baa199c143828b1a8209e45994023800601c41e280010062117c071874b037e00e40118dd70baa03e482382870bb617ec6a881971bb5008e000803900fe000c038803108be008c20885bd1e52209c75c87af10fe02044028186810316f4040880b1aa902060018001037e0a1c2eb8deb1072003404080e4804700c422f80e3006a2d3a001c00100fe00c422f80e3004600d46bc80030816022c6d181e5190610ac5a7408b804635e4001803108be000403f840b01c600d42148b4e800700040118d79007200c43488da30b8610a479988211116000c1208fff00671a2c6d34003804635e401886911b4610a400080390b863ccc40e88190ba20ef401a874d0e9606fc8008fc7003a16d42f985f7038e36b46a28da91a4e0b546b040018062117c07180230e9a0d7c3a5834d037e00042e880711af2311c3f386911b46099c214868b1b4e00cc07d80548003008c0008003188d01562268cb68007008c01a80311af2367c02a8da30006021e0838c82800716f444681c90006369c42f8cb680ab008c6bc803108be038c01a81e501f2320c120803f085621ac4108eb90f6a21fc3058cb70006217c7828da68007422479c4001806200d400180550002315c62181e5030e1f7c6134001800202ec0c38585000202ec04381871b9a06fc3a5874d078a379c2fd85b50bae37ac249808b0062117c071842b01fd061e1e28031006a1d343a581bf03ca17542da85db0bf63ce464b40bb878a1d343a581bf1b1236342ea85fb0b690006018845f01c606fc0008d890baa03e414382411a8209e471a40018bba00c401a85bd010e182443f8eb910d602ec7cc80010bda391428040bb806a1474289850b0a3202ea000c5dd006216f4304887f1d7221ac01a81bf1f4e00042c281e50baa0a1c7068c76811700d4285851919c63914250408780de012c01a808680ab000c1e2803108be038c01a874d06be1d2c1aa81bf1bae36140f285d5191e0a1c2da842b1aa217ec6ed828b04f22942001c0550006022c6c281011982041c0e48c8e8117022c6c685b9030e35042f1860911021fdc2dc831f196601a407d826d202231fa0c3c035080609b471a8253014f041c63f408b809600d404581bf014e0a1c2eb8035030e37d442f8ccb0392041c64d4187837e029c14385d70a32142c2508031085218e422f80e30d3200d428e85130a16146442f80ff092632f40e481070c4d03fe01a8b5e814f00c42148639078a117c07180350e9a1d2c2858519037e1a642fd85b50bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d40c88867003a15042e381f50a4e00a44de41919cea22f42bb8219208900b646b801d0b2207940c889c7005a13740d08903036a15a40bd8541058a3a2c2bc835506be035c070828f1311068627689aa832300b400e8191120613b447a41918ab200b426e801d0b2215ac0da8569058a064417b84f107960f94280857110ce22f424789150afa1614365842e832316443c2402d803a16442d185b103be06d42b482f108660b1409d86db004b16ec47a401d91f2095400e4023865e310200ec3dd1206153c1e380230a0a09bc00e8f9f0ae221a473c825f004a0efc21d8439125e033431c84f8804b0f74481801d080a09bc2a78f9f0ae221a4011851304be39e443388bd0a2a07942d48025005a06940d08565048a0fc4493892f03e61fcc230881b052224841468e55123500b61ee8023120609bc00e848f0a9e3e7c2b888691cf2219c45e84e90f7e4114372890f07ba240c20285691f3e16440f2836d0eb218e434c878500d213bc2bf88d709921b2c4bf401d8b2223c41e6802307ba240c2c8801d036a06842b2802d08c223da016c26f03ca0f14016877909ee394422b8e5a805b384c3bc84f6803b00741ee8903079a153c4dd826f0ae2219c2028591034a112c27485210e8a00b478c88d6805b0f1422984571b26391c22e8796803b0f3447b83dd120609bc011859103ca0f14016801d08c206440a081b51c3a386c0d084571c1109be1eb8908832323ec1ee8903079a26ec2a784610ae606942748fb70cd2219c45e90450bca1d1420a83c50776232c46b81791e321e5c06f80db08ae11d4239904b1c8d008e2478023032209bc1e68523081a09d40c888d0881b0f74481854f084d09d61b583cd080a219c43488bd0f96161c0c588e70afa02ac13a83831d7906461ee8023034a0b141e5840d080a148c24781910915123e2c888f08917240c2c8854f09ba15c443388bd0896235c247848b1229123e481854f078a05e478c845708a6386c6cb8e471152117624788fa889713cc23083911e3227042268fc8881b10142c888f5093e1e12034c7370f09008e1ee859103ca16bc2d183c5081a05ec16283cb1d16008c08080fd08961994034869908121cdc7ae440d87ba16440da817d1d161d1c137402383ca008a0cbc3a9201d04fe78c827b1f91010602085910ef22662014c5b3005a009400e83c90052103427884a70946065c09f85c707c910364dd85c70819108e314869887e30fc4211845c884f109c0fac1f50ae5065e27881968b8f119c1df45bb88da127a2dcc36b04d501a62d785a30cca07941e289a3099201a46de44238f7e108a2c5c39f0b1516de1d08e9c8b2f03241304591835e1df4137458b86563f322c3c53111f5161647b88df1036243a2bfc3c5005a00940b584d70ad115f648a88f90f7e238a2bcc9d113a614a47c344d98aa2136227cc75909320ddc48d44cf800234ac68e84931a7113264cf896d0c8626c224dc79b0eb101561af849a804701540118dc108ae32ea02ac1e5078a369c02a8d988897009401e8e8b069a0d7c000826083cb079448183dd8b02077a1ebc4dd093e23d20f2c4f909d2079433384c907ca0f5c1ee81a50a410f760d783d78cce13a427c81e509920f947db83d710e60e740d483dc87af07941eb84f909d2154433388730ae60e741cd84cf089624dc4bd853981e633ca264c77d11e213e427481e50cce132447b45219f6e3f5c49b4501934611844cf44f983ca07d2279c93d08c224ea277c4eb093d026e04d82de89d3101448a44d98a9e2732267c393072e2632225c7450cce219c43488bd10761da43b283410726264c4cb8995082a112c22c44cb8aa21d92264c5271f6d131e1cb887283cb0f1c0f2868f0d0e3d7a0f2c26f0d1e0792262c5bd008a3f2a25dc0d71aed12de74a9058877f0f1c1df449b8002098a24ac39d1f91122e7e49059072624da213c4270e8e0f92235c37504a6062a22ec9d5008224c2227c00106be0d3413143bf8a8a0efa219c5411bd910be47588e711fa0c941b38e7712e5109e29183d702f63a2a1e9c38507a5108e48f8041131510362958525125510163b9890886770eac19d44019e3a0eca1fcc4610ae50fc6494804113950bde09d82f687bb0f7448b43ef881613d21f3c8671cea25ca1f2c5290a4e26fa1f1c54f0aa624f21eec04112810f5e2958527124d0f4e0648e90879b11a40f2c54303c90f2e1e3854508d20efe065843a86c3032c4cd433b8d020a3a182c65b11690bde1e485411f790bd62a280cb03290bc61e48f0c85ab0e240ca42c58e8e05ec2a38e8a857f1314418429f9d1e062213bc8d10a7e097a13ac8f70166237a137c8d104bf01044874245939e01044954223872615ba10cc14b0dca135a0f9c92312621c9449641ef90d239e43f941e99e2e15b20efc1b111ea077c316891911ea077c31680410ef6258a0f2c3c720c5077e1e288f50b06101a0e6c1a702d506e62b18520832f1b241e48efa8327079466140b7a0261f92033c1bb037a0d0a020c067120616040f9857d008209dc0dc8192808302dc020819711f506e62c18db0832715e474540b791ea02dc27681de816f240c033c1f30a6e088c03388f711ea21a43e58e7908a2126405586391c49019e020806710d21f2c73c845108621262033c1f30a6e088a020c255008223d41e280670432) (ReplayFast.packedGroup 6 0x1e640e582b300ae377c250849300a5015e39786da80a7007415980011a5e06dc3a6874b0e8e1d244d286e117fa2ffc2da8ddf0d6a176c438866908c5010e0198dc9000234bc2e58045183a1d0428587470e9214642e986552102377c7d38493104e20a45a98bf317fa2ffc3cc8243049641440e588b3057602945fd8397066a2f6a01cc00d00021d343a38039001635f402285cb0d0e37042ee80431e0a131443f841f0cca174c6e1805304fe08746da40438002002c6be804504821ffc777887f1e0900e6006804300721a1c02f810700ad017e02f85dd0b7a00042858519010200c426784a116a63b8c10d88491a310206000874b0e8e1cbc2e986d90db6122416b88a519a5017e2ee874d0e8e020c2628f83083e21fc777852d048219942e981070b7a011428e85130a161d1c28c8c9b04fe014c10e862680af000469b8083192d00e600680430072015c3438c5a80af000461b80450b7a1d343a385dd1e0a131443f841f1dde14b412086650ba6317c13f8053043a313a01cc033001a010c02f81c10b7a000428e85130a16146401c80810d0e34dc782825710fe22144578eb91f16180c1438715010a174c26780571dae33d2040c03300be216c34380e71f46369a02fc00106be0d543a4822d00be346461d8b5d10b61a1c6a281511ab1017e2de800106be0d54343828b166209e469b8c5b008a0202021c0011a3a16fc021824d18fe017c6a080b9188600dc04040b99a82000468e85bf063e03ec659405f80023474021824d18fe017c0838c4280bf000468e885b0619010e0008d1d0b7e010c62180370102216c1868d4080870d7c1a68001008609843438d8d0172350407d805f196502e600e804706b614640e0821b01ca01b47c481232081010e0218c4306be0d545948687043636346a0828b04f22df2021c0011a3a00dc3ff86871dde363443f85dd1f050036019800106be0d34131800d1a3a362412780430bb21cbc5c74043803a36140008d1d1b12093c2e28d7d0a16147421c835f069a098c3a6874b171225ac594842d0d3216d48278c7f1e8e03ec6a0831f19650036285851d087200cc000800d0086176417882eb0172099400540b985d6000421482651a7202e4695873b17e90bae000835f069a098c17542f1803a142c28e843900020d7c1a682630e9a1d2c2ed85b505e234bc6dc824f085225ba178c1c10bc63524214899c808700cc006850b0a3a10e4000835f069a098c39782f10086177c2f1834108522e241278d3b062634621a0cdc506263522178c00106be0d34131803305d734bc6dc824f08522e2215ac0311b91010e2e1800104ca002c21480010e8e18347e5887f00863ae466983cf05ae122436e42658b8601141278f7e801b00043a38d331bae01142e582650e5e0034792887f1d723bbc04581cb09120acc36e400d8bbe178c00683131aa9099600e8dd700021d343a585d91bd609942ed85e30b6a07046aa4265800234cc2e580450e8e3c94029887f1b9a09fc10ec73b180d00ce000835f0a3a0d342858739006617dc10e826506261a447c2868b0d2e098c21c82f116360bac1a083bf1bce34cc6f5800d1a1a17940188dcd09720ad21dfc0010776002c2148bf48777093c5944341800234746c4824f171d0c367d18d7884a7094c63942f180660874345835504ca144c0d1835f06aa0a3c3a48034856b0114411403596262d7459881df16a100ce019868b0bea00c401a86911f0a089e1af8355051600041a68263044e2ca415a824f028e355215ac5190a1612840008d19099e09e45dc422780020d7c1a68263056a2ca201ac00106be0d341aa82270d220a2c13182f1056a25ac01a42f180020bc461d8c3718ae09e4127896700690bc600082f11aaa34cc13c85e900b23d1481642f1806a00044b5897d049e09e468c40358c4607c2019c0310d160bc401982f706be0d54145801d0a32144c268874d0e961d2430c86230b6a26a44d989a112fa19c401a42f78a32144c268800106be0d341aa868b0d221a5c145826305ee35246a68d5d1ab2111c25a8bf685ef2ca40a382b5800234dc1278de6806700041af834d06aa34846a280330d161a441458da704c6368c13c824f164d00ce0008d21044e311c01b80590d22368c2e2824f1e561f6440c82b500650bc639c85130a3209dc162830d0062134a162c74b0e9217cc386427f808a3ae4777808b0d72072a112c74b06aa1d241ad8319062e17cc112409b80021d2c1a6874706b6173c04d8df684ef1d2c3a48caa84eb0d541ad86e504fd060600e83a3046e0a947438bd303020d2c6f4802f197239ea137c35706920b7a12fc01d017e38a2061c01d0186218a12aca231c72289a122cf731529086600e85d50af500f600e815b007907d600c8f7683e707cc0fa8e03085238020fac42d086239220f9ce591c0a10ac72641e58d1e043a0efc7bf1ce60fca0d0c3231c75010615180a48053155c3a284710a4a15b443388bd109e1d9c3b284c106821072012c52b0d263c742dc401d803a00a40d28909004a13c44928041005206ac48181a5003a242420284d9004a137427889250a5615c443487cb03420f24735812509521b2412f4025804a24220d0c029003a069413b402d81e60ea47654029880a0074016802909ce2422014c91511ae16440ef81b512060f8c01683c511e2)) (q (ReplayFast.packedGroup 6 0x1d242c081071eba098408081a9051e199c3438039171a2e445c98b190a52125200dc01d0e9a1d2c019801b1e8d00ce0198001069a000c7d1860706be0d541478101020a03f41308b2900a6015a019c00d0006181c000835f06aa08c4212801d0e961d340e081ff0b6a006e34380030c0e0004005872d0bb1003e788831b0415002e0188003001a002c6c08fa3000234ac2df874b0e8e366c4218f690566003c43f8eb91dde022c29684890dc2174c1278dcc801700c4001800d006e002c2df801b1af23da443f88851dde3e2c7ad8c431bfa029a00dc01b1ac217842df83531ed23f5461f887f10fa336402c8f3100e1006e2df874b0a261d2428c8fef003600cc1a98da9008601142df874b0e8e3ae4777808b0a5a072c24482b30dc2174c1278da2806716fc3a585130e8e14646238c5f10863da4159887f1d723bbc045881f0a5a122437086dd0ba61c6462b84d118c6190c25a8c0280373fbc2df874b0a261d2428c801b1b5200cc021c87f1c6636b438c885480673fbc6d480450e961d1c75c8eef0116207c29681cb0912107c12082b30dc2174c1fb8da280373eb47f785bf0e96142c3a385190bc2210c7b482b310fe21f475c8f3101163cec244804300b633bc00d86e10ba600ca02dc059021a340a021c5bf1ed221fc43e8f311eae01840218c6f18d6016608c80490535010e07d8ca50f763282005c01d0382000428e85130a16146468e88af0b7a1784021800b1ed23d5c7ea887d18e6334c798804d1e76018467a8ca9014639f2021c00106a6043461b40379f4600c2019cce919e2177c1324031801a0004001860704562872015c3251c41006e38c84a30db9003e6b382c11ba5000e007800d0e9a1d2c001801b0e6e2d6400e82291961006e3a3874b001a00c400d80010e9a0d7c1a6802b006600dc2e682630a32142c25080010e8e016402182fb1a71016628c850b09421d1c17d8d7280872ca41278dcd1b123fbc6f540378e961d34019800106be0d341aa868b006e35fc348878104c6252405d4037803a1d2c3a686150b6900ce00e8229006500ae006802b0c461d1c3a58031003600ac2e6868b006e3e8c113403780020d7c1a682630e96144c3a48519044e215401b8d611b3634846bc8fef1b5100de00080e9077630dc6958d391a3a016c7bd402b803a1d343a5802a80630074000874d0e960d341ad82e11eea1cac04d802b805607c42da85f70be6186417b819c805716ac318401b8e5637da001c00f06be0d54001801b0bee087c10781010421006e00e8003001a00dc00d835b06aa0c6438f82c502ce17cc3a6835f0e961d24345828b11e616d431180348037144c28c8031003600ac7ae8fe509a206a40b7402b8e9a1d2c01581ab1ef100ae00e806b013206ac0b586190c4600aa00dc03100d6144c28c80430032006c0b884d10c3e07c2021c06b0c56026201bc06b00020d3428587470e920d6c28c87370b02026c03484fd05c212a4024803702321b8c11281cc8007003428983550a160d6c28c80030e6e21dc2c0809b09fa12a401b831700623d9c26d403780da087c39e4003801a144c1aa835b0a32000c38f8031058a0c5c7d184d2800700341aa835b0636000c2fb821f1929000e08083550a26068c28c84d506b6003418d835f06aa0a243a480350c4600741af835505121d343a58749000618642da89b312fa077c49c40338c3a06b2018c71f04ed003e006800f1b0a00046978107021a323c0418db8801f00046978d6b069a0d6c118800f05c2377c1608b3c801f00041188c531ad600c47d18d51001e09d46f14031800234bc6298037046235ac6cf805b129e00c46c285cb041a3ebc6728c8f0066378c3dd829c806700740008d2f006e1d343a586010b6a174c07f8dd6806335ac1af83551aa209d46f1871904a217e4021400f9aa2000469780371ad61d2c1aa874906b60b3c2ff8d09062e0bcc3878719001e377a006c033001a00c404a80590102378c7d18d9f056a000469780370f71016634780011aa201fc116835f06aa010e14581471bb500c6006805f00620004019804300fe08b400687470e922d6c5ae873b08be0ee42c18084808700c4006803300b20224086835f06aa0a2c000834d187608b462d82790d2a098c0218b2680b300c4006803300be1cbc391873b20aa016443e88190172357444f8105199d02e628c851309a202e4000805910fe21f477780e31a4237f40848c8281c73cc440c80e302064192071c001096a3d2c68c81091bfa31da05cc001045a311c62784b516a900c67d180b900620034191800106be0d343a387490772017c34a8335066e098c5558a8b072605cc1d98811117a1c9453c403180660034040845f0a261d1c3a48519006213446028c030772160c02f8be502ae300205cc0310e9200cc0068b5d0e8e2d6c22f83b90b06017c042cb5702ae2d2a040c7230625017e1dc85831eb90166405860f0bbe357202bc001001630dc6908c7307fe34da029c24d191e309c42d8c828087000461b824f18ad00e6000803904a634ca01cc24f049a324a006c033000200e46978d850b960034120804318a61e3407180591b3e3e8c6a8404386be0d34000810704c1003601980391b0a0ef40008d2f0b9601146dc800d0e9a1d2c28587470a3200c46e486871bb6010c332841f103e207441088270fc6) (ReplayFast.packedGroup 6 0x3a82186c36d12690c1e1c885950b1a23043e988130f5206648048934860b025c46142df8efe241a12cc99b02760e04691825905bd0c066e586d516590bfe152903d05ce0cb47304263846e0d1c15582631d22013c00842fd874607ec145820d06ae0c8c3fe42279cea22f411342fb8746418217bc53d177e0c0c09288b919463492179c62920f10bc65388325152d0bae338887285bb197475642d78772001a16ac0191f110aee079828c856b1bb41114287842e0a1a0dfc1bf057509fe0df82b481eb06fc07a4119837e046212fc1bf04fd056e0df815a81f706fc07d40c3837e030a0f3c1bf04bd00760df801c813706fc04d4095837e0252045c1bf011502260df8088810f06fc0434085837e021203fc1bf00fd01a60df806880bf06fc02f405b837e016a02cc1bf00b1015e0df805680a706fc0294045837e0112021c1bf008500de0df8036806b06fc01a4033837e00ca018c1bf0061006e0df801a802306fc00840ff81fe079a167c63918490b2e2b08ec6837f06fc46c42c5917a39d42af819920721ea2160c3a90459074e0e988b48577025415ac5410066342a07bc4ab1fa503d607b80f50022022c62442a38c560a7e117804b04550a7602e809d0f0d0a6e155905a852f1bdc156831a8033006400b8170850f012c7e8427f82fe00c41a542778726154476c4119874608dc14482050e8e0e1c08c803102fe399a08cc3870e8e0e8c11b834b1e16046213ac65904cb11a4818425786ce095a043c32f010d03fe00080fe84bb0d3c18740558a7e01520b5c56502d5009e1d5802681030d44040425b86f23a0a02dc3a300b5095e19282fe810f0e8c043425386ce0bf2040c35f0101094615683ec849f38ec408424d846e25da125c4010ae1090e0668c5c845b1d1c77b4229870a165a106c20d1269089e3d68612844b0a84180421f8a6a335210ec55120d5086e1c3830484330dac29a818884231adc35a859a841f1e842dc420d902239d445e81ca84170c940f8c36d130e1d5a0e6c52918e9072e3098da120b1070622f810e837f07040df88f3012e18b411641c38a5215c20c6c5510ed10606315869880eb151c16a4073917a0294139876880e303cc1444065902616e202ac6c91a1501362a9855f0aba3042013c6810ed9001e01383a106f60ebc1368241046e2f4c026807302fa146c1ac8515069637a416f82e300e206fc0e7806503021a2c02a8c59000e06cc06680fd02160a2403b84db00ea06345cb8e351a0d063650f8461144101d66db8d631b2a0ca46804007800e37846d585e11f663cfc14b4061851e0184144407380e60e8411b837b162a009c74988b700b203f44564073804e3a1c1d08e85046e0dec746826103b601cc05380ed1a6901ce7f18687115a01cc2db404d846e009c1bd83a1009a2e741a5836280ab01d403d8288809b0e8411b81cb1cde0dec01382cb06c6019466481cf05ba31b428a850d0a3605f40e18181009a2f4c038818d01fa06cc0858289028212ac03b84a1039a139426d876b00aa2c4a0e6c4ab0f0213ec345840a83970e840138237009a2f4c0e6405596ba2d6c71b8ae680730a3c6bf8084804f0dec1ad800105be0e84001874d06be1d2c0d981af0352009c0e5813d026a11b402a81f1041600e41068d7f0d32185c00d420d80021d343a5802f00b21a2c1158944841703f4038802f051107c63a6835f0a3a142c3a386650d0e01c421d405580020d7c02a8261039b1a1c03841cb87420dec0d981af0352009c1ad800105c21d2c3a387810db1009e1ad800105be0494170800306be147428587470e923dd436b86cd0ba6015423684390d32009c3338039148e07345768ae515d62bbc5748525073a072a0e6cedb163e3b4c1ce87c919862e845d38b990397118443940279eaa37a401341c588de06620dbc217192906b611f8650833b1534071416b890a057c26a415b8e0e1c0400d41518a561a4a0a3c5510a4a1e6c3f9412f86da0f4208cc2371d960a24748821904c1045e1b5829f0b7104263e58e791d05041631c800a82071f2c73c8cc31d121d5a07fc25b04ba0d8a07dc5a5065e0a942d3859d00b503a6783843c81cf01d477040e5822e0bb415187c302b1038e29285708177330c097845081731a9c38c8712803b007418340a7803a0712051c01d1669026e00e8bba812b007435f408b803a352a044c01d0de9021e00e8d68810b00745c24083803a2c72040c01d173501fe00e870280e300742614069803a1b7a032c01d02b5018600e857a80bf0074823405b803a259202cc01d1155015e00e893280a700748344045803a192a021c01d0d8500de00e9082806b00748384033803a3b32018c01d208100be00e8f46803700742da4011803a00ba007c00f1c2a1124729400f888e1134708400d80221af2001c0030061002e29485510935000e0018607001a000400d82310016003c10785fd0e922d745988fa316a219c46d38d3710b6316a007c0030c0e0034000801b0462002c28983550e920d6c0078073034600d200dc00b0006006c7d18101000200cc6d38d370b7e041c7b48c9710fe3bbc6fe40338002184443f80331dde34846fe80868067000443f887d1dde3cc41f08ca91bfa041c633401b8e9a1d24032400b801a000c00d86070002002c1188b588017002c00d84dd00020d7c1a683550e8e))) (q (q (ReplayFast.packedGroup 6 0x99e5568ab908e20f020adc115025f1dcc55a411585d604440d2815b022a0d441d6411582b612b4097852713ba23845298a5f14ba05dc2a784150e8a3edc79b83f90cd219b443388690f2e1f2c73c86a31cd61bec63a81150c7e12441ff412f871e149c1348ac504ce2b0c2a88639025d09a61c785270a9e0f0c1fc8ae113ea21a4437836d0f9639e43d08e6b1f421bec63a83b3024a02ac31c86b1058628b41348a7482b7056c1a983ad945e277405b8a5c86a70a543b98a4282b7056c3b98ac082b71dcc0ad42f1864610a20adc5270a9e0fe4433883b06a621bc3d083ad02b62b74542836d1c420bc46328a28822306943b882eb022229444f38aad157214ac1e041118ee20bac088852706a2294c2a783f910d21f2c261ca2f0fca27721a8c5030a4e0f0c139c295148d0446293877105d604442618a530cb6099e4f48ac502ee0dac3a285511f6e15cc139886710d221bc0528a210f961e847358fa1076602ac15b8c6514d104461c385270ee20bac2a783f910ce21a443787cb0f42196c08889dd14be05dc1b58e6b1f421d141c98f37076602ac372832304ce08cc05282b705de29246428a4a8223196c293854f07f221a43e58387078627d47358fa1024a02ac0888267145a07441ab835104720c1c029905b01d5140e14a8a3a87ff1e241ff43ad875a031405e80fd060d0d4e2b28c7119e6199c1a942eb951e2a342938a4d152e1dcc54d839b05d51406018826683d307a43df435381ae098a03ac09b00e900f611b803c85630ac469a416782ce1c2c1a944fb90d210a673c902f085113e604a873e84c7153c814403d840a098c01e836284c70ab4103826283731d240dc44f38a0a3ed211dc2670d3208ec71844e993f61ea452f4483890613a2277c65d087913b67d584088537058414d44e98e0a09420bfc7d31cea1f2c73c88670b91046e0bf811a84c3073c5c58e8c8427099c2ea826082d308140b4821289b314a42938bc089ab0dcc1b88afc89a30de426844d381c2128a268c8c12086231a267c36d09250f3619b83cc89931b5c6a944c58c2a1a62261c393071e2f12260c543003912e66ab81e31b390c4e2b18312858308dc16044b590d221bc3d08446894f035c251c5531d9d127e1788a84893705a40b08010892f217c245415b8c9e195c0ad8687136d1256226857289270e4c4338c1910dd0d061978340891f141c7f5448b854a0c82242c41b006511d6396873b05c511ce0008ca688e314a42938ab688df2a241928a7488bb1fcc56644578a4a149c557444f89060fb2015c3670055112e45e87a91cea15dc0e686fb061a1a742e08dc7002510760e7821a83e31ae40f843e98d021be21f2c3e90811056620e83e4823f047c144401582b23dbc00a435b89020d6a224c3a320a5111e1b68e07126910ce31c8431983e1bea107c86910de381c107442f86e2062a213c553084d0f861f083fe885714a42b98eb320a110a63e58e70884f153c59144258e963c2a1f1c1cf1cdd0a7637987ef07c50016002829c8423001410840bb800a02ea20ec0051cfd00560028014881b00143684405800a1d72009c0050025100600287c087ff00143f043f1800a3f821f2c0050b350f8e00287c687c3001439340d18472022a01cc3a902fa19741bf8237116e3f8c58a844f01a201645e9803887bb101c2ff8ae287af13c417943d189e225c2069c65d01a638921e7c65d1c490f363158f088797153c55e431f863e1d5a1e3c2a50f45098e02f8262823f047c1e343bf8a520efa1e4c52900160b3c7e443c780ee05c21e2c059051d0f0e23083c18ce23eda1dfd0511d660fe217cc39d0e8a05e473a88bd05f202921dec2a5065a1ff21ddc5370f9222cc235849886b704cc764421f8a6a0e7410f86ab1f410b7e1a88c40800b241c3b9800481df1f2443388b308a231f42b940059226241c3c08004801b1b3c6ab400591de0b7c2a880ef0a560f0c1e0907710d215cc3a281770f2a22e41ad87cf102616642ca80050b1a16242c9836b07260ecc7358fa1120e1de448683030eb231f424b82c308d600321adc0ef05be14ac0bb83c307821d142a8850286ab08f404540078656001a1a9c9b708fa159c221835509a90c4e385802681df03bc16f43078aca014c0d140ef919e241c0778779121903be07789130ee6241a0d3c62902ad03be0d280ef034e0c1c0bc88d4860f1544294874307860f043c888c111aa0e7418941a7834e1544294874307860f0449f8179073a1e5c3c8886711821f4c2b987690776184a0d3c4ad0aa214a43a180ef078616342c983c1034e06940d788d511de05e41ce836d0f2223043e983070ed2184c451844d10b1069e2a885290e8613741e183c10ae6219c3cb817911aa069c48388ef02ae18ac46d40ef919e03bc16f83530a521d140d2835b11a90eee22689c486ab136c2728f7c81df233c077835512190d661c6824a81df0b7c077835885bf0b7c480435b87860f040bc8553115103be2a9835a81d703bc075801086b705e41e083c30e8614a43c8886903850d660d288d486a70d4c486435592261dbc48343538ef2241a1a7c6631fbd0d3682c844d0c250c4e189834b89721ea21a0c2a519110bde17b86b112e2142431c81c71e410ca60558d28863f1ac43ac863912e10c5e2ba801a862705e41e183c10a061f5c0cc430f812e) (ReplayFast.packedGroup 6 0x8dc0008ec101920f4c10986390112045445986fb0221045673a88bd1da6072c142810f042e0a1c27584048003000476040b181ca00fc230839d1c760c8c0888ac3187228ea01fc39d01ca154c29384ad0ae621cc2aa84a310ce21a443786e51cea39e43d08dcf00ba0a6c01f8115089629145438369092500fe25685270aa615cc1ce88730aaa128c4338e751b9e0174058818310de1e844348e790ff609041e9863907fa112c4858a87029a00fc56143fd80ba23b453b814d007e2a3a058c8671cea373c4348e790f96179429383fd13c623b454c8a77029a02c21fec86f0f4221a473c886708962a1c4f9836b09250a6e73a8dcf0296154c365811b1c7604540b983fc817b2b7c21a80e50806124405e85530a4e15ac2b98867036a0a6c54b836909262a1205eca43017a0cfc27680ab0a4e154c26b846113d22a3c10f8a7c89af15cc4348a970f963e844f8443595be100c2938491095a0e7425185530ae6219c73a8dcf00ba21bc3d088691cf221cc54b844b15b9100e07287810efa154c21a840315c221a473c9051148e0df40d78e1f13e910d62a98435035e123c23083b6891f149c2b9842b10d23d3c4f9443594860e842a98237035e3b4c43383f913d238dc56144258cfe35b2202c8bd1cea373c0e5814b18990ff6191826a84530e8c7a4420984120a32109c237045104e61d1817b070a08dc0648e910426109402f8059187904ce09c8133016b03b40788010807f149c06d8435206e00fc20280b4807b0cd40fd80970fa900061d18385046e0ff4646822901da000401e43899166414217fc045003901d63a3817b07120e8c1528363047a138c2a38207040a007401a80750136194c17f447386d22eaa1fec3a302f60e1411b80c907a61094109806087eb017c1e943c187460a3483a820500650d1634482d904510cfe06484ec853722f43d486e520b2199c73a8dcf0296184c06b81cb07460d1471d820503f63b4c83a833f0692026c14d80c3032a141c282848f09b613f41fe83f5021d0d161d185411cea22f476981cb069208f410280330782065208dc32f0de1031676983451c3d02f63a383a3046e0e1c2768119018a02f4078801102360a6a201c3f9158903be1bc852701dd09e62a78ba281cb09e4528840301ca09e43bb8ab8880703940d4827909a628121dcc46114a509e6072850d04f20ee42308ac3035e06a42308b0b03f21f4c23943b98f0203921dbc9e9016e2b0a1dac54f107e0fe218ed051147509e629080e5063a09e42ab431d81ca148413c85270a6a06a43bb8a1284f31e0452d85270aa615cc4338e7507e613fc13c8777158909e623685530a4e15cc4338e75073206640a584a301ae13741f988690f9622f43d490590dca09e41da83b7077206bc26b81f708060c7428a44ff8f0213fa2abc1a913f5148607287810a4114d61cd88730ce206a4503452d9f463e4a291ca1120a227e2290c52701ca1ddc5278aab073621cc3388ac089ff13fc4338e7507e62b02280c8bd0f7e281a18ec31b063a0d5c15582ad0406080402f850084f309ec13c8e0e8a3b1b5c09e8d868a3702440874519806a2e0228ac9e90fca28ea286c77d01c9142e2a783f888e72b0450783f314b50f0e29383c286030e0c18040ff8baa03fa1fcc52707f1098e230826285b30b64239419d89be067212cc35704b113561b384d489db0e1c75e44d9846e147a07dc3a301f504261bc8108838b0e440e2402989be00a20c8c551032105ae1bc881681cb03940b58a9c81cb03940b582eb88c22a7a0b5c2eb155a05ac1758ab50ee6136221bc529086d136652881df157105ae175816b140910de1b6824a85d70bac0b580e508c2142c293845f14a6281c56182950aa60db451d8ac109d618a43b98ac50f661bec63a86390d621a6433390591b06230419181f90e7e27a40648385047505ae26c816b05d6039421b8aad0ee6153c275845f14a22adc2388ab906da18a433887bf1b0623041918e7918ea1ac439f8a1f0dfe025c27644d98ef210de0b58ab487930e3c1c98bc282d7142c07282eb09b206940b541d186da0f220b5c4eb08c2117c5298ac313d2140c3b98629071e07e456288c1102615447e287690b721b94333832302d61a6451080970462230c21b81d101d6043a285c77909b30394248c46115810eb68288a3485d70394088ca8d08c22a3a072c111095a0eb407282eb0922136452e8a5f13f60e4c2a88fb71e6a15cc433886910de39d473c87a10332017422544918ef2039452d40b186061a74057c451093202c4057863b0c7e0f82214c0c913350f0614d80c281cb0eb408882eb08520394293850b1409039625683c11e6a0394070877915850f0650283c1142510a617583ad022210a424885270a172ae4269c1df155912461d682eb022210a42a9857310ce089c56f4429940a284c1ffc52707830f0c50343ad875a0ec63b98a5a875b1dc41d682eb095a0ec423880e5156d0ec63b882eb075a149c79a80e1095a2b0c072c3910aa615cc4338e75033221bc3d088691cf23cd406e81790e860db43ab830d04e2203435082b901c90eb608883518ee6283a05ac7b10169099e1bf83b104ce10a2175ca4d02222a345478a010a4e0b0e1cc84d284cf073c19e415b852a291208aca8d153210ac51a411182220bac08a815b04ce2942134c1a50d8d)) (q (ReplayFast.packedGroup 6 0xa5452e4203852a290a04fc09f0f022b5a04fcab3152a2b5c101831915060e943bc8773046e2b6456d809f141a05f41d48abf0ab608445378235916e0dfc58a80590059084604f8a0d06da0c946c186670059027e1b68533048223fc60f86fb18ea18e431d809f14de3f8c05580c9043e27ba04fc36d04da0c94015820d102207b473a82f904ae184c04f86eb046a08421d2cad7156629041d2877915b202dc1e043a594820c645418ad7152a2acc50683b715b60e941e3c36920290ede3b98ad68633080c56b831901ea289a18ccad704061dcc56d8a0d06323b7c5134319941a2b5c101877315b62acc5208319074b1de456c4319a0a222cc71d8335144d080e56b8a9514b20f6c56c836d076e080c541829514821dcc56d831914de0dfc0d283d913dd0c661e3802a840705f454a83a5052a29041ef8a6f06fe0a9419780d1185a30a436080570036080c18c43df952a1dcc56d838f034a27bc75d8c78876f283452c8773076e2b6a1edc77915ad080e1018a2687b32afc33887bf0ab60f366c182f111810f1e6408810878306944f743b783be2afa116c11f04590e9e19289e086fb06ac5074355949a0c060ef8a8e83a70e1c33081d281cf039c180433993c62a440968a62860317ec7d1828c85df291c05b89f485c306c44f14113822602ea16cc1ab14010b461c98ebb20b2111c3e9900485872b4c14dcae1188a2a1a14cc5290df509664cd80fd051a0a44102825901860c2415340f987b20f6c1f0407f854a01fc1bf80f8850f14fc36a8ddc850b1a4c00588690f9611aa12fc23d002108e619783c6832b026c0ca40d186fe05f41d2832f054a40f46ec82e1185a30a416c805701a107762b380270d0203cc15d8315088502be057845883b71a04016413b854a04ec4cd8d2d065a0c02051c74907562f4c11b837f067640d4076825f0062116c051416988c20b0a07cce790f961c2203fc1cf0e920dfc4ba8239074e0a940be8c2d03ba076c03f808b136e125c22140f781920cb40e78e8d04de08e404d808d040240fa057c3db07b211dc05740d181a2247207ac33503f60a8c07a851f06aa3a62072c08f021d014e2a6854f181d0006072805300020fa455a405380022ae4029877900022ad2029c00100a62a342388ab7156a05a453d836d0aa2039407b8aaf01f2279c0d28a050926307c2b986fb0fe6117c31c8a67153a32fc31486990cce01646c18323143e025c4b440f9800203dc55780f9147203940b48a7b00a62a3455b836d072615443a2817702d613441dd81d90b723f143b48a0505de199c6f8819681ef000407c8a3900a62a342388ab7156a05a453d836d07261d1407b89e7034a346c5028a6702f2087660f802b05421bec4088247014903de0008053151a2adc55a84e708fa03e451c80e502d229ec1c98551077622f47e287690dca199c0ec8a050aca3be415d814b03da03dc12983cd14cd07661dd836d183e0be4123849881f300040298a8d08e22adc55a816914f60db407280f9155e07644f381a507a610cc50241d981ca08dc0008ec514ce287c65f8c1707c607fc02f40f98002014c5468ab7156a05a453d839301ca03e44f38d1b07a6299c31c832510e903e60008053151a2adc55a84e708fa039411b824102d203e450283a90aca03cc0cb8cfb0512199c0af816501ee09dc0188e8d14cd03e60008053151a11c455b8ab5091205a453d836d0aa212b42498c1f0d2615cc24c875708be18e42e08a9d09c218a442986991112226c333864904ee03e20b4c00101ca058655a8a9d007a287a09bc6ff074605ec1c0832f01f60a9465f811b02d2138c00d8161010e347c09b801105c208f416c4111847a0d242a08195078203c4019405380021e0455a400180a6118422f800101ca0ea40798cfb02ca057c0d28cf305d6044451d83b703731de45604111846e00c405e8d3480a7000407283a901e633ec0b2815f034a06a4679856b00a6052c293811103720764142821d0a9e1de4247421d8a4e2b1410e8514850b2b042a783f910d21f2c01f41d98a4e276c5198a47147605dc1b5838d098e1d142a88f3707f2199c434886f051e1e84119826b05de0d0a0dcc2371d9600c469a82890cce3a340f68fb714ea094c54441118a4e2a6c53b89e3151e044426383f90cce21a476587cb0fca28d2029c565004e1c1c380868106261ddc3b98771075205f4079828d032e110c0d2907505a20d5c1a4823f0102133402983df0c46076404881b90462152419c813d1ea1084e343801c822b075411841118a9e15445f540bd812e043a044c03109d90006044800101ca0fa450740898002039405e80890ef2283a044ca130aa2284408889f9011210aa088ca01011209041b6855111a6149c1368f371f6e15cc2f288691cf21d5c3ac869d0c7e18ec1f887f5053102f63bb877d01ca00040448a130aa228442938573085621a44fc81af06fa387c4eb408988c2281a000c00101ca1dc41f4855301121244521842b15b902260728563004e1c1c38087770ad60fd40da403f94861f944f840018806039405e80011536022401f80b18ef22b82044c461158900fe2a985270ae610ac434886f148e39e43d086fb061a18e419183d313ea111c8038a7480031de401f84611586000451d905106ee22cc08880b1183e29f2000c0e5007e1184561845f0a4e) (q (ReplayFast.packedGroup 6 0x335408b814d089a080200ac375202e02b40c4803b0029033e0678a48862f193400d40cf819e1e0452d40cf80fe15ac06781b4840300ec00240cf80fe27ec5268a5b0ef22974201877314be0c5c3b98a5f149a1de452e840309ba0e044fd80cf06c20d04527862905ea0ff40988a2f09860cbc37f873f0d62073479382011165130e526877914ba1dcc52f89fb06da292c60f8299098318e4132440386da14a43a189fb0aa605e41c888e103863c647a1886710d2017445e8e79053207342e0877314be13a47e484930d3a1794319801307e212f444888a908a63bb218bc00114ae0d046228487149508061ce8200853f00dc18b407f8352100c03f8a4c83d708ac14f81ea896f21a40ce4403880601fc25b448f891e21a225bc1a9095f1dcc54b44a38c422b8a247c53d0f9639e466184510606126409280ab0d6218e421f85171de110f6086843c888f075c584440380fe100c0d48446863b0c745564447834a278a201c07f08061de4223448d882a123a201c4030a9e14ac03f81a9153619c43df88c1118a231c3ce880f091a00045468a9308c210542b6848fa0ee12bc22c448d80fe100c22381a915322a6c23483790a561efc4608e790a9e2a2c18f84d11521111e0d48a96886b1c9453b440380fe06a454743c38efa2a6a167c4dd08be0bda0c1c4df159901fe0c1807f1491060e03f818304731dcc5384183830601fc0d289de830701fc0c18a7514ce0f0c534418380fe08440c18a6914ea14ac1c786711f923edc26e845f05ee29ca108c77914e1060e5348a750a9e1efc53984d114d504161c1844681a31a1c21e40c58f9639e421a407f818a041452d807f034a277203fc00114a2034452f877114ba02dc03f8a2e81a3295c295818301a20d0431a822310d208443e584c306fe1de411c8a5c81a31b3c06881518ef22972068c54d016e03bc51788bd01a21c945254105834a03144ee80c5059e0ec452d846906d614ac3bc81050682054443487cb14be297400583fd08d628ba082c36b0a56100c0a888690f96062c055843d14be041452e440389ba0bdc52e4353854e04d409088928683295426f8a56859f03141d883fd018a0b3c1a08a5a859f0314234852b02ee2ebc167815114a6153c1a98573024a11dc52d8403145e297c52e8a550e8a0eec24684d10f2e11140c642cf975e219c43488bd1cf20b3a0a8c52b02a215c42a78bc488ef1de452d4353975e39ac3e487cf117a22ec167ca5b0ef2297452f8a170532063431582ce84cf02ac21e40c5818a1dc4133426988ce0bda133c35300ff06943b983af07fa09a40008ab515ba2b044f883cb08c215cc434807f04cd0f2e2a683ca85b3057415340c5818a09e43bc8adf0ef20b1455a83c3158109e63bc8202818b031413c81a513e909e6062827915be2b8451683370c56078c08388c281d703ac0878c9d0345031613c80c5034a0ff44f383c313d103162a8827906fe0dac24784a308ee0b6406244a387fa09e224bc53d04b5123e1fe8ab707862b0a062c0010aa20dfc5568ac101de22f47e280c501a208e43678869204e2aea23bc00115620f0c55e431f89e20c7a13cc1a504f211ce14a89da84f309e414a8a3914760f0c52342798a560e3c234829504f2291451d8a470f7e19c42688fc9147a116e26e82f6889712c43cb44478daa343a21ac46b053109e62a8827888671bdc732440586da11ca201c6cf1a850ff623480cd09dd0fe65418adb0dda2b3a1fac037087903062a08d0b0266030413f43eb81020a2a031c5370e860eec0318eb519a90f8e2348ee687c30e742af81790e861da425b88c107bf091c1a142df8126023c00842c58cc611a47ef408b8116068a100ce7505be0b14309820101ae079c458801087b303b483a412983ce10f200ac12900290f361b1828306410f0632f84c0876f3aa419043a586ae0aa4030437d8d2a1a3c00e823f032d093e12783b286ab1d6c68b42df86ae0b7a18cc7d112e506f60dd81bd01490c063768a8484c30de41bb89da84af0dcc1bc89de843314cc25b421194961bb452b40c594fa1bb455e409f818a1e0c04f40c5813e084410c80c50efe2a5a0e4c3a303f60cd402b8ee4818b1dfc06241b19dd6286a062c1ab141e1dec3ba81b115ba2b7c5148393046e3b7c4f881c9093e0c3440880c51025072613081c907c5086604f821904ad0b6633883cd0f7d086604f821905b10b861808a9a85b30b643ba82bd86aa2a6a081c3790205086604f82110efe0862120cc171922230a10cc21904820af40d589f6857b296c0ef8ac084fb077c4f442418eea28b210cc24104320df2130cc6503c618e4191806283c7073c746826103c609ba10cc3930e8a06c43bd817915ba14cc1b68a5b13e21ecc11387570eb2114410c86390156319453882d11d760af44089059014a39d413e8612844f089c3e442418eea2b7a108c09f0422090412bc77f156909061208a350ef62a6405b82e0848309043bf8a4281cf039c1f54241836209020d0c7e50f920e4c0d087da848309040d5877f0ef6095c05b89f084af0e4c4f98a110fca02cc3ed821f0f920c8c71d8a8684831dd44fa87e50f9e22ec3bd905115c10846120809f042206ac3ba877f04ae28bc05b81b113b9095e521829514022a6c828822711650846108809e84832a3451c829514a108463bd8a99148a) (ReplayFast.packedGroup 6 0x15c42958b0086170a1c551402995462a7c550802915550c06233862f012e102a17fca330e4a291a166c43515350a1e26f8aa084bf0b34041423589e6068a110c3a902fa08dc11a4213863a2b0a05cc30115bd003e0d2800f054a0acc07080f30172147c196879281730acc070800f035215ac19d84ad01721e1407981190aae153412f821306120a343438dcb0441084e0be83a9054a0e0c27180f30346143c282828706160a3433f8212850f122c103851905fd097e15980e1001e06a42b5833b095a02e43c280f302320a942ab854d050e08867a08b07042b15c40f2c869003b1f2c2a3400f803a003c19d84ad056603842b581a901e602e421287850e22372c24e8044803b0acc07080f3001e0cec25682b301c20ea42b581a9067a02e43c287111b9614fc7d4849d0ca61a54348801d00c1075601f8ab4805f279c6618ab6802f097c69a400f834a00bc0d4833b095a3d042b584f70aae153415980e107522c1c07980b9084a1e143888ab5001e005c0ea81a315821414230841506fa39747118daf1b6612f445441d5883a0e0c0798425075205f408f8af31e46138c06a803505ce085411081e50519005e19d84ad0566038405c871101e63d042b584f70752005c00c81a315823b1c282846106fa397471184bf1ca1003e15980e1067612b405c871101e610947a0856b09ee0ea400781d503462b04282846106fa15220eac3830752047c7918534801f0cec25682b301c202e438880f3084a3d042b584f7002e006404881d504622b04763868b0d2e003c2a4402f834a00ba1aac5670d02009c7a98442841319fc104402f83520cec2568f410ad6155c2a682b301c20ea40be8b070ae203cc05c88690f0a1f2c1c18547046e22dc0168289162a19f4017401d87060d5c11f8355003a19fc34c444786ae111c04045578566038407985568ab3128c02c4557867612b42b582b301c214cc05c81a90f0915262568e131c86388c72e805d097e39442c780e71c7e18b44268e568a8f276450f87e5142915061968e988a3f07ec28f8163065a057411e801103aa37541374535875205f4271803505c5047e1ab811e867706a419d452188360c1a19dc33b07f70004568433b85660384079856b08d214842998785017303cc2b381dd06761a04013844306ae0d2414688370c0201dc05c82e707f60b8a299c4690706196468786d30d8a01640d6828d0d3217dc01a452181e60ea467d8cf302ca057c0f3842d021e0c1c048804b00920cf41378d348a2f39a415d44ef956213bc4f6442d847a22c207bc47d1b7d0386070878101ed0e7e2d0859d0e2d0bc655c845b13e909265558c4514f103de07082490a9a033c03f842d073e0a9419582f10efa06bc507839901ee122427e82bf15ba2b7c4f88ab5188203ba27ec86710d239d462087cb0332260448889f515c2054c0a780ba81ef03dc4338c4115bd0afe26682be885b092403f82f1060b0c14507432789fa2822182ca85188a2b7a178c77701c10afe15f845f0a9a15c456e845b13e10afe2a685730a522b7207bc19d0a9a12b47a085710a522b2a070c3270492033c03f856b01c20c1428b80f7090e06d207bc249019e0c9c18282bf01c2145c3bc852101ee1374294854d0a6610a41788a8914f227843d982270c5209a437d8fa102ae10b427f42f186fe0db4622897302aa27d43e982f1038914ce0678249064e0c1415f8273188a0a5451945218d9e2b846228a87065e121c4f982271cd6049481e837f02b5145e3b9877909d203dc26f8183043f077c55d40f78a520e3c2a684371e8604fc14a832302aa28b4523821f151203dc4fa430581c2033c193807f140618a414a89f913ee0cdc18242bf8ee603861938249019e01fc2b58a0f01c20afc2568f41071e2b2456f8525027d038603f80cf04920c9c2b580e1057f06d4214820281c3283c1c7854d095a3d043b880e10a52070c21b886906460a5473c8a430df631d431c86b1057e28a2070c4ad1e822b2c29280e11e310c9e067807f14020e6447682490a9a12b42b58515153214a454b832709ba137c1228a8b0c521dcc54d8c4514ee014424386e513c61d9c75b883506f2339c08943278732145454c8529064d14563bc8a968a1b29dc6228a9a8a0f0e0417a44ff94f6311455c44fd94fe311456644fb8f022b421e7c0cd079d13be51f80b715a5114683687e48493033c12484510eee1e0456081df15bd03860708ac288a309243c0845089b7185401b445180fe283a124c249019e01fc2288a0b0a4e05a455e44518492114455844d786f2154c8468f430ae220fc089424988a20002100c55306f214a42b88201049221a20bfc37902fd114626b83fd09b6114406787730a06077c13944e99586077c57044db89ae033c228877305c1135e0678a9707fa080a266c5290a5627ca263c5290a4a2b2a228c07f08a2033a261c07f1d81114650083fd08070a544fc434186c206d2193d08d01c22a3a124c7cb0029087e1bf84fb038501061c8836d0aa605e4294874309be067421b8f4310ce21a40aa814f1cf20c9c0e6829910021acc123804080270e441b685530a52070c78c8f430016088c7e48869092601743208e7900261acc0e642018aa614a4005857110ce21a417c87cb049211420a6c0b3043d044e02e8113031102b62a98e75117a371c2bb819b20b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6d205fc0390a6603c404d4019873a0062011c3a3054a008a054c00109fe2ac2053c50d1525023e0018ec0810b29ec5199051150d020e2918a0480c30e441ca8a7680af119c0724039847a03b420d80bf015100be2338f20805315342134019872a2a2200bc59d0b3e0f02007c5110a0a031c21d400380060acc11080e08007003c0018337065e00a43bc803908e2000415980e10d9e0ea407981a5036e153404181e5047a117c00c82a70346143c11a802f01aa005c087808f00c100be09e81e11e79006611e81a501e60cdc19786cf075200640cf80d501d6043c09a898f05a9000e15980e101e600a40078779007211c400082b301c21dcc36783a9034a06dc2a6802f054a03ec16c8d8b0006046c14b81a31d8e1b942888057002208f41ec80a90cce01640858107021a187c7dc806185d62a7202bc51d067a0f12001c02f054a0acc0708d8b001e03d401482d900721de40d281b70a9a11c436783a902fa015c008823d07b20a2418a868b0d1e3c2426e84f11f1215c4001810f10d208a405587cb06ca062c4f3808513b5015e28e833d05120a3c18a8056805f00e4014800f0ef206940db82b301c21e043b986cf075201840d1850f0a0a12842a684710d9e137427885710952219c4348125117a1f2c17f82cd005e39ac042c2eb103627ca030c2b301c20184212800f0c5600a436782e900721de40d281b70a9a11c4000877307522bcc08f80a701aa0a2414780770cce19f40b8813505ca318410b801b021e398c22f86e50219018601c8029001e1de40d281b70a9a11c415980e10ee61b3c1d4808306920df41184057893a016201cc2b301c200a429e800f0d9e0ea40be8039065e0cdc079808501ee015c15381a3002e143c28982090e76129426482c9200602043918e6280af05f41d486cf066e0cbc079808501ee11a407f8d471e7a3bfc104873b009714f46a9850903e610e201cc2b301c2003c01486cf00720ba402b80f30096039c0ba82a700c201f604681fd00f905d607984250c5603d436783a9023e029c144807702e2120409a8ef0814f1b3c1a4844705c6398c0ba8837045d00e615980e10052003c36783a901e6084c0d1850f1aa60acc070800f005203cc1d486cf0072029c10982a7002e08240d1850f08d213cc32a8037074a3b72109c2b301c200a400783a90d9e03cc01c80a7010a11a408f8d470692345c1e88a1c83e711fc01b41c18a56149c4f3418f9c2e21a208ac467080d03fe29e82c705a603fc0c784a881ef14f409e80191b4a12a2029c55100a5029e07982a505b2362c030c115002100e629e813d0a3a0cf401c84a908fe0182042c4e701ee0c1a02bc6cf075205f42b284e7001a0d4c00180850a4234c201cc13d1a7e1102014c2b301c20884007877301e600e400083a90ad60f2c01481970512199c33f858f014e1de410a8471066e015c37281c1034a075c0db40578c561cfc34784f5012e015a0e0c0010796070408641d7960e00042b8819d1ee22abc4f580b7147907064338869117a39e4265821308c22ae2086c57310ce22f426580d181a2291a041cd351932079400f81c08053069401c82b301c2088410a800f066e03cc21280a71716075c11f83a906ae0d243bc866506be05f404182e3024a18ac048823d00020f2c3b981b71eaa05041ae86e5021a043c22f846d0051043623880010ad6025c08684f5050e15c40f988690f9600ba10ac1a500720acc070800f000208843bc8471079608542b58254846b08fc332872317020164262808083cb07942b9423188e200041e5800f056603841d482a90e7e137410a41b7800213ba074c1b7021d034655c842b15c1015e1f7873e8073003c15980e101e611a401c862b066e109402b80a701a203cc5c58217051a1a1c1cf40a78d9a1b040408059032d015e2b582b301c2003c01c83370c56024418380f3009613d421280030ef2069458784690ee60ea40be8969046208bc087825f03fa02ac05f873f014e1b9402b819706c6199c1b2830b1546153418e886710d222f43e5876503162c1202bc00f00720cdc15980e10c56024423480f3021e08bc183804b0ef202ac0d282830d3218e45548c3513c9012e19b862b012e08bc84383008073069423482b301c203cc01c800f07520b6c02b804b065e1cbc64c83570692107404c8de501d20b9a025c04b013237946dd8cc88097031c0258049087a0b9413786550d82018202bc2db001e11a415980e101e60ea43148093011e0c1c02b832f1932005c39d843505660384397873b0cfe128c040872306b9015e15980e105b6024c183800f0c52069423480f300720ea4196848b046a1cfc0cb8c990dfa19f4251805689170acc070800f05b60cb404983070c5211a407986cd0d82016421ac28d0b1e101a196c1a508d203cc01c83a90e5a08d4068c197020e034216dc2b301c2003c50e84690c520b6c39d841085b703cc16d862908d2043c0638307034a00e41d482350512163c205423586ae0d241968d1704690b6e31484690d9a1b0402c872d051a1a647c6840e84bf1b0416d825e885b13ac83c40e9820e03a220ec04b1e990e7e117810d20410c1e07983a919f605940af8307022b079c216409181220452154c39f16de0d5c1548c69051d0df61ab834906750cf61ab83491bb10cee7ba8b6e865b37646b7431d81c6) (ReplayFast.packedGroup 6 0xa0c12c40239336372c02280c301fa082200bc0170ee6008a025c00107962ac451f83bf1579008e00680010566038400b83cb0d02115c0018f410ae221a473c80230096016c3b88a971e32035c1488a2b0532290c3218a1e80b7000c0068017004600041e584571e8215c44348e7910ce39d43b8808512e62b42025c00d00023d043be810c804700041e584571e8215c44348e790ee2020a00bc00d0002000c15980170f02008c5098a9b15aa291c56680410161008e15980e1002e1e04006800100062c9422b856b003213741228057004605ec1c087791ee2012c1d182a5065e0ef42718c41010e219c459833b0ae60a6439f845f07ba0fda025c00100ae02a405f8029947e0f1c5404023800600340008457002e006402b82b301c21e042b58245164a008c1d182a5065e1de462081b710ce075a011c00100ae02a405f89ed147e05345404019856603843c0800d0002000c592857110ce21a445e8e790ef2020c1ce8f430f52052c372811b014e021426782c2802f00340008003164a115c15980e104da3d0407f80190a2a15c44338e75002e284c56a83911e323d0c4b980d702962a242a08a2c802f003415980e104da000c0008f4101fe006428a801708ae0e4c507802300ea3f242b7908d05263d0a011c0010152149c2b780b915a1006600680011e820acc070826d00061df407f4017801a00040018b25038215c443487cb03a9003600b87730032005c20f80230d9e0d84006805b00520bc42328aaa8053005c00c80230d9e000c15980e10f020d84006805b00521de426684dd0142280c04d83a3054a0cbc07d8c4110ce15cc22f804a8137026c05340a18d9e119417b804b13da275c07d8c4513c1016e26e8779056603840018a1105860cbc07d80e51551003600b877900060acc070878100460d8400c84dd197e11f400684c900b62aac5018aa901362a2a02dc059054a0cbc07d805b006e00d604083d48047006415980e1004603ac0508035061503ae0c18ad481430acc07080170f0200642b58023048a000c02b87791ee202841de825481cb18a4232873f0dee01a42ac86988143015c05080bf89be0c9a050c9ed147e076454040579412137c50540238566038405080351556008c15980e1002e1e040508035151604dc02b8779098e0db42a98a79183e124c3ac85730c72117c81840a181d6005a04dca3714f207644f240578046005c65f801909ba0acc0708781000627e45018a09142628041bb862908ca15441c9803513ae05ac268826b1f8a063419186e50cce27dc3128699102a0c5a011c0170ef20acc0708781000615ac02b8aa88033005c2b580030f020d0400b87730566000c00b8781003200a43bc84c7083e008c04d80a1159a2a6c56a8041148d02863a1857110d239e44338e75056603841ce856f1b9e1b940a5811b014e0db414c81cd09261704540808f82f215c44338e7510d20e747e4856f0c26373c03386330bca1b9c25e84011152114c05084168047005c3bc84c7056603840018781003200a42b8886714222b84011808e8033005c3bc84c7056603843c08003095a0fa400c8137011e1d0c04d81790aa601842b88f4310d239e405f8a9b148e2a2420280f7086d02fe2a9857110d239e4030886702f21d0c25680bf06da0a640e6849300ce039205fca3514ee0ddc17c82470eb1026e4fc8a1314020ddc00583930c723f244fb866708d20602047ca11148a2a645708a8706d2124c3494019898e0064130808f0aa615c443487cb1cf21d6404d89f508d6291a04dc4c70aa615c44338e7510d205e41308743073a02fc6e7861300ce28d454889e300ba0802047c26113f2284c14289d68033284454c80bf15c1005e00c84dd002e04141b08aa708ca2b7417b89f0802f005c0018aa7056603842b58057836a00d601c85070196026c0788056802f005c2638003141e154c15980e10eee2b7c0d78ac115922b744f8817f04c213446e786130f5241640a580d70dca199c22690190b1615cc1198a8505f2219a00bcaa708ca0acc07083831a1e196400b86c500b206b46668034803315ac047800306821ddc2b5808f000600641a040ed899a2b8454d891113ea0e4426b401981da023c082811f0032041424482b315ba241429484d7035e27c208fc2b301c20a94195811f0a52133457083311a45047e19582a5056603841bd85530ae2219c4348e3b1cf22b84523901b0f461ac45da89f481db000c507408f80060acc04780ed141e043454b8ac915a22b740208a42821b000c15980e104da1ddc07fc4c7141e2c940bc857115be21a43a2839d1cf23f242b78f43211a179456e8a4306ee002c3ab80670c7a170434e83f1112219dc22988a9097a2b42076c08f098e000c15980e101da1ddc1898a0f02f2154c03085711e8621a44378e790f422a5c56e8a43150a1d0c1b6830d01ef0a6417683de81db12b40478003141e2b7c0768a9715922b740098a42817f131c2a9857110ce39d46e7861300ba0e7443487cb15e2092c24983231c7602fa076c1af0eee2b7c04784cd00060acc0708a0f0aa615c443487cb10ce22f473a83a1095a373c30987a902960174372858b017e33144f88375148502fe4f08a7f11d20054519408f8566038404780bf0a0d023e3be808e81d71e0404740e58b82088c7e485e50d3a18cc14e40d58006)) (q (ReplayFast.packedGroup 6 0x1d142a9817902e2294c2b98555082a219c3cb8e75097a15da032c01d00ca021e55c8a5f01422b1203ec4d314a1019600e847703be06e2030c08701c900ee76a801d807600743c08a0e807706a400ec01d00760d44509403b803a00ec4fd800313fa28040008a0b00ae27fc5078a03007a27da01dc01d141e00ec3b98a128077007450283ff140100760d2856b036a07040018061003a298c4ef8a67007628c405b804f842229ca01dc003005a076c534866714ea11847db401d81e6013c00e868103ba1dc422182bb011e052c0f682531466278453d80b7150d007602780f300ca1354047800109de15340e0801d007605dc03e808915722ab451c8ab70e8a0e4c22283bb1d76036c3b387970962070a03ec0d10ae6018c1c980db14890196027806501e6060403e4089826e1184562805702a629f407a8a2080fb007400083cb038215cc43487cb00fa1f940318ab880fb1de4521401d8002279c4f689e913ea01f428580570cce21a44f082910039013e0018001005a076c1e58667009e135401d8a8d11da04f44f18a9b151e2a64230850b082a03bc434907710761f2c73c8479015d00ee0e0807d007602242308ab904ee2ada044cac504ee2b0a01dc001079615cc7db886710d22ae456a891115c22b1441d87cb1cf21054131818b03121d641818459013a00ec093863b0c7e1ad407c407d838227d40b58fb6809f0ea407982370512163c0be821b0232047c0ba84ed009e03ec0e9807d078a0abc044406180c205a2047ca8d146a278c05b8a9880cb2a3451a89e3011e2a3a030c06100ca05541d88001079607042b984af00e701cc3b989f080cb0194030c06103031de40a940618ee21de403041558ee6054e2488ab480e70e3c06d877315b901960e080010796019c2b9816b02e2019455c8a8d07922ab40a98ab680cb142c5478ac5158607e4039806480cf219c434886f117a1e840bd8067153627d40aa8ae080cf13543df89e9151e019c561417b90de1e8443484d5149a277452f806714b901860008a5b15a22b7c0e0806113e105d611b8119045904de0008abd08c204da0b8c3b914a105ae4f3846113d1018600083cb156a2b0433881e900c21efa0b4c0e100fe27f2039c36b02ee05a403987c9116637ec7354169856e0ae45df4061918223143ce806082ab0e3c06d41539d761efa06fc2b700e5036e1b88869130a21ba002c00508a6037c06d8797081a12f4351847a80e70e6c3a28072829f0db421841358cba090c09a80cd1fc5053629487430722154c0bc83671e6a15cc138886910de0d0c73c87a118ea0ae449a413f8c5210b209ec001152504ee1d1905e80fb03c403e413780022ac2023c047087904d61fe83e2825b16840e440c38722030a08fc17d0581044e238809e81c30acc070410d9d2208ea082c39303a103fe1c7813e81f70d5c15840f786e2149409680ea81db020c45940eb8aa6063c2b840e58aa6149c22840c58aa20312020c04101ab07bc0ce40c58726092a061c39d07322eca05fc52b018902ee82c866705f9016e1c6805a81731f243e580a71ff1018e29581770ae621a443787cb0f4239ac0318fa08163190c056c8b30106002a053ce75117a0d32051cf3504f63eda050c52702d1026e1a68572802f00ac1928811002e0832047c3b50fc9021e3e480839cea22f41a58dce80470dac01580231021016e1b582a100b5001e192800680eb0e442a985770336017423188410f6e402c78f40679c0e09aa031c36f0e8a0e4c436826a80c31534246405b864a018a02bc7250f9a00aa028c86710d222f473c87250109012e0058641011d011645988b91cea1e7c0cc8e750e8605e40cd81bd0225008e2a9852b092615cc1c880ad03760be200bcfa3032100363d48dcf03961b94296400782aa0712001c00d05660384001856b002e001c0da83a3046e05ec1a24017801a0dfc15980e1046e000c00b80452046028c0008471164a012c21483d30c72008c03080a7058621d41b68759116622e473a88bd101e15dc2b88e2d0f5203aa011c0011416280402b8022809715ac00b80d4808b005c00682b301c2000c19f8ec08047284c15a89fe802f003415982d701c1003600680170ee21dcc0114029875a2a32011c0010796290c55a8add077e2b0200cc00100962b4a00bc017001a008c3bc8029090e006455c82ef15c10066006801700461de40148487036e006426e8003008a05e419782a5056603841d1847100022c942448745073a310427e87c9116615cc02d82610eb20fdc31480510dca3adc3d4883502a612cc0a788c1118e1e5403384210176279a02dcab7148a1f944f940198006003400b80230ef200a4243804508e20acc3c08489003203b2022ca05142227e405b89d68053008c3bc8781001a0004001804509ba00a402d82c30152029c1248075148e2a2418c905080eb18a40ab8c4508c229f202dc083142632d44ff40298002282c5588ad515a600a45494045801a008c3bc84710002000c59280190ae2284c56a83e71511008e0068003002e0acc0708a430046016c5078ab515be2b7405b905113e20114459405b80060c1400683fa80470034521801700060acc070877d0a2a008c09d8a0f156a2b7c0d089f08047003400b877d0002000c15980e10ad61c440b7849d054e008c0da4045917a39d41d18ed30396) (ReplayFast.packedGroup 6 0x12da00ec02f08360072003c771000d00766ce84e506b60b7c1f28032800f001c00e8018804f3f3c0928d9d1551001e3bb804b0032032c521805708d2001c5688563004e1c0438383f480af2a5c14a8a5a809727c43bb817700962b74762800b152e290c02b805b1509015e564816715a1012e3bb8ec080831f2c217403f8c5211a406583d709e23c8408a806f090a34a2014c0cd0cc60e1c748400b800e002c3c0800314e1002e00c8007035e1df4234800b000e1e04003877d15b9002e06a8781003227c4564848f057d001e0038003001608e453a400b8006001c531801908d2002c014824d14620da40d289fd188a298401d8a730a52023c538804114ca22cc18f8a6a807709d400c4029800605a406781df14d1002e001800714c600644ef852b06d629c4005877914e600ec4fe8c4514c200a404783bb146100ee00380030032298c4ef8a7100161de4539854d01e600b451883bb117a411439286e514c2052450c400b8986001e01f8773007e002c00c8469083e00ec0038a9b14022a64294837301aa2a441fe8a3500962a2c04188b3063d00a676f813480470af45004007807600fc00580030a9a00641b380290046018402b8a13000e019654480511459015e294836700060064234841f00ae0194033804b01062044459830d0df6073431c82b907c201cc333842280e729e40288a1c809714a43a1854d0095019e02b8019049a000c51980511429019600c800300c727fc02889f680c30064011800314220a6c5158051849a18ac0fd833503d60992011c01900a2008c52f83fd04e5008e06a80610046087c52a40238a520d9c00c84690046018c3d98295063e28da031ca2f1e4e0c3c527406193f6008c2014051942213a452e403f952e002c01f87710a9a00641b380510196018452d83ab0d022b7406a8ac9141e001c5428111051607ec51440618032002c01f877100a20a5455380d31485014600c89f115ba03545648a0f096a0afa01fc56b0f0a00ee00c8275005315ac0da800b805203cc00587730d02077422182bb029607b45428253152d002e00c8029005a0694234854d00761de426684d500a2278c51a8a9b15320354548803f003215c400588690c721f2c133901680a300643bc84cd005a11a42a6805100c22b8452380d5159a116c2b880bf10d101860bb80190ef200b4079854d095a1d141c9805700ca137403084df15423dc451e8abb0c520eec13b8ebb02ae11142258fc480c3153407980190ef2015c03284dd07261d140bb802d00c2018c03383bb04ee3aec1348fc5153e12c4222879680cf1de454380f5145501961c985711f92036c3338a2b05222a1a030c54d0032291406d857109ba09a451b405193ea015c4f080f513b100ee00c856b007619643c2403b80522a5c079801900720ea456f801900ae2a1455384691c4a031c279808a805b03cc1d48469005a08dc0668243026a136433f80e9051100a60148773034a00a452d8a9700321dc4039819d057e2b22014c029034a153400c8779099a00ec4f18a9901aa2a440338571007f13741348a8a8077069401480230ef200ec2398273052a291413b8671147500ee2a6801913ba14ac3bc817b14ba06742b88a5509ba09a4527402994b62a5c101802387fa006200ec3cf154d006600e87770031007600c801d000213ea00ec019035e006401d8029003a0e843c0855300462ad456f82371da62b7407789f08077000c01d803f14e100ee00c81af0052006400e8781007500fe3c080188077000c089855314b62ad456f8add120a27c412b80ef1cea22f4041861320b21ea400580eb01ba0364337866b0dce18fc0ac40298efa0062011cab515be27c45218061007d006601184af0031008e00c812f003200a43408023003a154c3b98add0076290c0a9842a8077008c089801900520eac00e83911d96054c2534029803204bc00e8003007600a4067403b803a008c00c877315ba296c0a9814c8053028453440238ee200660328019153600742a9800115aa000c53a8367000e2a2456f8aab007a28b200cc0030032298c09e8a8d003a008c54c8373005200640118a99003a04f46228a77151a01942a986cb027203bc4f140238a2a0066032801d003205840544019810e044c0328003003a000400c8a6d14e631141b68a610076023c1c48a308033021c0898065000201445698019003a000401189ed02720f4c5408639029d008e136801d0aa60004011808901dd01461b380870226019400e8553188a00ec03e8051010a03b42b8408f810638ec19180c480fb0d9c00e807d05d611840a9803d144100ee043811300ca007401d813907a60a6c31c80ad0df5021e0438779156902263658a80810f0194001800100760cfc0448a6d14620da40434089803a00041b38087157a142c4338493144a22f405d8a80810f00740c0807d988a149c1ce87450aa605e42b9855510ce39d40418577018a12f419188a91c76105453e4065803a021c00e8065057900a651a80b10051019600e807d00ca007406180010112077c55e801d0186019404481df000629a40328113003a030c044829503be0d9c05180ff08be13740418811116624d4191808f148628dc50a80971d55023e26e8065022600ec00e80c9070a117c56084e905d61d643ab86290c721ac4086873e8113044c00e800114ae))) (q (q (ReplayFast.packedGroup 6 0x127a017c0050096005c00e80290aa200ec1cb801313e600bc4f1403b8aa2004c57c8af7072600be1d384368053004c041401d802e001400e83710a56001c5448a13158a06a42a78a9b08de0d62002c017005e00140148005073a154c009800113c213344f985711f9242341b988670926199c06b82f913c608cc80c40058aa605e4000826d0a560dc407b80eb0ae204ac093886710d200140204029805e005c00989e100c6004c62289ed0002006401489db06de154c249804301c627aa017c553002e00640098007005e01bc29580f70ae221a45708acd001614f4030810915a900be2a98007003a14ac2b8886f15121e8401583c2802f000413680170aa200bc0bb852b06e215c443388690f9610bc7e785310256049c0028057007601f40d4807f8aa214ac2b888691cf21f2c00c8a09142214f412d808680fb0004136855102ee14ac1b8886710d21f2c21785311f9e04ac093800500fa002c29c8a93041e2b4a03eca01041e284202bc7790077000413680170aa200bc0bb852b06e215c443388690f9610bc2988fcf0256049c0028a0f001614e45684005917a39d43a2839d0c26373c82c87a9037a0012017c03b005e012e0098056805f000401d802f002e1544009804b066638ec43384cd0ae101d629c81b4807700bc00b8013099a00ea039c0131d8100be009802f13d6002c4f680438026006402189e4805f005c0098525005e018e3be89e280af06a44eb4017803a018c00b8019000e2b840058056802f005c00e40638016007400b800106e214ac0038ad50a72284c075812500aa2b7a00bc001002e001c5668ad501ee14e4509405395322a1c192802480a3004c1d3826a8097004c4f8403f802627ca01dc9e3005f0e4c1b380130002088c0628fc90dca0c8c4ec866705f5005e0038016803b004c0374017805e2b32009c03b0026005c29481a51421005e000800b0026006400e803b0a8a000c065804b08d206944fe8a0b1422005c35886b91412342c0608133021e02344fb4017834a27f410580628027007401d800b00a6000c00c804b0002004c126803f02e601442948a7315a6139c00b807e80a300ec001801d0002006412681730096004c01f805300a201cc03e8a6480e7000c00080190096004c01f807280a3000400c800300a600ec00e824d02e605e41c9874500962b0c51d8a691442014410e8a7c8027014c00e803b00160064001804b0002093403a8a73146229ac00984dd1432299404b82f280eb006420f8053001600ec00e80010006131c126817300ea11a4025807d00fe0214028862b14fe04143f984dd011222ca042ca23028e1fcc26e8a1d010a22ca044c0a702ad01fe5158051150d01f61c98551064a124c6c184951e5d01d62638551000600041368ac3157629a43f988b31172307c73a880f00ea15ca00ec03b0016014c00c81af15322a4c0d28a0100fa0074545407d8a52000c531855115221fcc45988b91cea22f4407809b151d0196046810e80a7000c00c80cb000200e4025800714ea002c56a803b15c211a402986b10d722b3413f80f1021e02345164053800e00ec5708529035e2a6c000800314ea0064025820b00c9012e01d81af0ad6001c3c24033812604fa000c00b00a6295c000804b13ba293c0198a55008612e452e403380a6012c4ee803300fe3b140a88a5a80a7014c0d4803280cf27cc2988aca80a7012c029803300fe01f400c806707fa11cc13b86710a05019e019807f00a6012c03e80190aa2022429580670ae6022c13c815a8117117c1e7834f155102264f980838ef227c203ec39b05662a3c4f186710f7e006429588731f92230422f84dd0f963f3c217812506520ce2033c17706ce0e6c433886910de1f2c3d08fcf01be0eca029c00700a601843c08a9a80af01f456a40538032001c019807f00ae012c4fa8ec5159a14f4294838f01b62b7c0338ad500a618d4167857280cf00cc03f83730566001c23e810909ce204c83e846f0765015e0038ae10ef22b7a017c02f0a61012e0d28033806627ec025803301c2006402b80671422020c4eb80870972280a043c00b1415020e019804b01c2015c00c8a0f007e280a033c0190016282c0218a0280af27f4504805714221fcc28088b280af28244fe803b13ae14c428087c88097012c019c0570066020c29485530032021c4ee806714a602e4661800b024a295c6ce8a4e810f00640d78a4d14b6294c043803f149d021e52d80cf14aa1fcc0a388b309ba293c042c0a7034d020e0198057019e154c00c8a5d007627742958a53017210bc32c80ab1c4a293a033c52b019e154c52a85310172294a019c03300af015c033808303be038400c800714d23b1455d853d00162af4560810910260b443c082e08107019c02b81df0a52038400c800713d229a40d7837305c21ecc260875880cf015c070800b00ce00640038a7515aa3b14566807d89722aaa033c05701c2006400389f514ea2b7c56283f30fa62aac73c803f08b9015e03380570016077c00c800709d22af40218a9e80af015c03380e103be2aec53482270a61019e0038ae10032001c3be8067058a09ca02bc07d00ae09f203ec05700df001c4fa4057803209d402b401d8196119c00e4067800e2a6a030c00715bd015e00384e88097001c509403394be001e001877314e21dcc003402f8f96) (ReplayFast.packedGroup 6 0x3cc03784430f0a0ea4079806f0346152c2888443034a06a40d5800d00620c8c39d87390012041c01f858f01ce0aec03881870d0e39a41ab8349046e0004010801f01722edc0a0400980621ce419181ab001a014c1d480f300de068c2a58443034a06a4044810f0076088419b806100120aec3338687001e30c429b8067010e360c66a8017002500ee19181ab075203cc0d1854b088606940d48000806701cc02d832500c500c601d80310b1e00cc31580b2807f103c0274033812e013a000c03300e6015c000809a807706ac022400f807e360c01d40098356014c1d480f300de068c2878089192a01b464c867f06ae08dc34c86390012003c091812503260282018c1ab075203cc03781a305761a2c3438031020e027a018c22f0089003603780f30752003403880a506ae1c8c7b2400d875203cc10380310dee1c8400684a3009d00c61d480f300de08140d1850f034a046c01881431c16002c007c039001e0042018c06f02360ea407981ab040e08140d185130a0a143c0d281a9011205f4018838b001600e400780110556398c27183cd003500c6765867d0d0e0254018831b0e761282018c347055600c4748406f81e601bc03b816302ba097403c8ffb018202bc06183151cc6023c00540c382ba058c15d86870252002a060c0770356077405fc1a9016d01e603b81dd00de03cc1d4807907b208f433e867f05120c2418a80bf0c5213c427c40bf835206ac05bc0890f0901e603b815d02c606ac0ee806f0352022416f906f09e21e1203bc06f00f201dc2c7804f18423f7480e81a90356022405b878480f301e402740bd806e002a03cc06f03560aec33f8681035202243c2862909e22b8a037c1ab00f213dc27a806f020e02f4022873b0fa902f627a84f70c52163c05940bb81ea011203cc04f017618a40378107081e163c03c851680df06ac079806f008902ee0d58050817318a4236810708ea104205bc0f306a902ce205804e81631efc00e409987020652027caa70efe013a035c16f03ea01ac19a8098815f185437e867f040e1812056c469001501be23680bc80cf019c037406186da0ddc0254033815a01841b58032815b0d9c1b8803e81571efc01440a986ae0a02045c1b30115005e0598016814f113c1ae816c814b0e8c1db4015802a00941cd8018802b0e4c1c7801481470e4c02b40a1834a015204fcc31001502760fa8f8881370e4c62840538112014a049c29500fd019e033804b016e00fa047c0370251022e3c08050800300041fc408980020f6a043c00117c502160008a0c81070004520407f8002296203ec001181501d60008ac680e7000454a406f80022fb2033c00117cd018e0008a6e80c300045e7405d80022b3a02dc0011505015e0008ada80ab00044f7405380022b62028c00115ad013e0008aa4809700045c3404780022e92022c001144d010e0008b388083000458b403f80022bea01dc001162100ce0008af4805f0004586402d80022de2015c00116c100a60008be8804f00045b4402580022ec200ec001157d00660008bee802f0004606401580022f22009c0011751003602c8081051d002e000809e800f00045a640058dee0942001c6ff18a900060018007035200342a88013003a0de4005852b003200144fe8a6d073a29a405c800114d6011429e825b14e1000600289fd001a1544009852b000200640058a690172001c00b8a3111ca00741bc83a109a205fc1a686131b9e15cc02e8867198a005200dc0370036187c34c4007800e0074000807301e60064234800b000a298c5368393060e14e4063851b021e06c40124007803a000403980f3003211a40058005000e2f5c5e883070a72031c5e6846f021e0e34012c8750c72011a00ec005009d005e06682dc8027001400989de801b001c53a8005800a007400b8025004e006426e82690a7a0004295802908fa040c46087d3102600345018539035229e40158a8a8053006426e826900162a8a013c0170032007400284dd004a09a40038aaa804b001c00e80171d8a2b342a880010032001455d800b0e8614ac0bb80130ad6009c548839304ee3aec7e280db159213843368573004a21442228a3d1fb20eec02d86f30d461e5a013c01d002e3b143c08ac8802f007400b8019001614ac5698ac30052009c0038ae10aa214ac00087cb0172204c508853903522a1c0158a988053000400c800b15a62b0c0038ae10aa2004c56e806701722aa45088033060d00963c0802d036900760028017007e0dcc294801909ba004c00589ed13d200743ab87f30d6227ac23e8d52803b001c00989f50aa2000445988b91176203c3d08573014e012c4eb89e30a72014200bc77d0ef2005c28a839306ce00642a1801d0aa21d14002849f04d6204440988bd0f963f1400584690cb200a40bb852b19aa045c29880ab024e10fc20987970d461e3c42984e0803b1de400080130ad6002c03a8ad0802f1de403040058002005c002801d0e8a154401781770a560dc42b8886710d21f2c298803b004a01041cb82a11f9202943338233032e01fc50740258aa214ac2b888690f9614c473c801900a6381c005802515222a4c24b8a9680771df401d4041835227fa01dc02f0a5600742a8857110d21f2c7e781250a6221bc3d08867117a005c01d872500562a5c5488055152500ee53b80250ef2)) (q (ReplayFast.packedGroup 5 0x7e37b8ee4803b199c04580510ee6014c31c80030002017c01b8061008200b410c802a8037039c1d1800300a202b4000828b051a04ec0548721013a00fa001c0510c56006c0088335003a00f400f81fb0006039c11580af0baa008200ec01b005e01e400a4011802a0ebc02880430021000e37f8335000607ec0a482ab054602d200dc051015a1e0431586990cce1dcc00bc0730062015c25d8005800a015a00ac08b00e500160008085000a01fc0ef801c800b014c00a8025011200c401987850746028c1b683b310223b4c026836d002e0cbc10682071b06199c005872f047e0d2406582f50036043c0888049028a04740024033804a0c8c028804502923a6418887fc8063000404240298c3e185426d8059006a006a012c0730023005402b8029015a007400080850016032c2a2843f083202dc0ef807f008a18ac00880248053000401481b4802300e42a280cb0a0e026419b8131011a0042014c02f015a002c04182950c9a032c2a2807f008a00e4012809901e20192012c05b00a600cc031802500ea14bc0f840258066016c02b8001010a018c112805d001600e4029836d041a02dc0ff81fd037d00660808008802b00040da4011845e02440084001808a020400a8031000200643968455010d00660298001010200c419b81a500aa18e403680868003020431581a500aa06a403380ad00a6000434c863920560062000c0810c5600c419b81a900de00040128241009500960d480670032014c0d2808f00a900560d480670002005401d801900a6069402a802906460de4038401980020064012403b80a600a40d2805506f2019c0008015064623243d083b300e500a603380ad00de014c00081a900f600a40fb803f19221a6405b8639034a00ec02a4029808a01ec01881a90456073c033805700a600040d28055010e009402580290f7e023e45e83ba810f000403c407180ce0004038407b80f60112040c1a900ce02da03dc1a900ce18ac05b4031834a015402881a900a600043b9801500e601fc01880631d7602c2010c081004100460fe801080df019c05f808b017601cc03780798126020a037c3fd001500ee24c88b3117a0074037803a80ef042c083800880e30ecc40888bd00ae0074037c7bf00fd010e3af803a804f0104013802d03be010a036c1c703c5019e3af805100771dcc018c0570efe2b7a017c65d0015008602c8448803302ac00c40038746000a00fc5ad0259005e1ce824e802714bc29b802e801f120c38286a920ce106c24d400d8c0601ec16540098822013a000c3a901e606ac0008cfb02ca057c005846903ce0c1c28d8044800302b40d481ab0112) (q (ReplayFast.packedGroup 4 0x22000c007015a003c001804f00261a64316808b1fbe389400b810701fa031c00a8001051a0032007c04f0d16000c03b8e2480030044000858f0956061400740178c2e0044310829e802b1024027400d80463c9c50a4001801a0002009c7750001004629d8000800f06ac00040058efe0002001c581000301443b9800500060004013400580a21e0402880ad0ee600143338016800b01443b98025015a001434c80510e3e1ce409d8205000e0e8c000800b003a00a2003c051015a1cac34c4005802200641038051000e01443b98053002a015c0028639003e004c00d86fa8027014c29780130272011a00fc0510ee6014c00a8057000a00641028207074618e4000801b0df61d54828852f0d6201f40348037003b0ab40538296803700044598e3b01090016002873900a1001e21980bc800b0144056873b001204040288003015a022c3b98005000d0066343801b00a21c8c00e828d07460a2c1ab8051003602b4190801f00320e8c39984830041007e14680f105160d5c02880011f1e05b4090801f0e660fb4010401f80a202b4000873b007e2b8c035401d851a006c02880ad0c2a006639d80188037014400d86fd0cfe04ea00dc0510746007c010801d00361bfc09d40218c3e1a141f5401b80a20e8c00f80ad003a04ec00d872115c5) (ReplayFast.packedGroup 0 0x2c000804f000a1a44001871d015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33314 : (runProg 6 (evenMask 217) (s33314,get4 s33314 0) p33314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h60 h64 h72 h76 h80 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R (R Z4926 u12 12) u76 76),Z970,Z970⟩,⟨Z1861,(R Z5774 u36 36),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z6994 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3795,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1186,(R (R Z4996 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 Z2822 120)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1383,(R Z5150 u36 36),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6262,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3037⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5423 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6544 u98 98),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z1029,Z1029⟩,⟨Z1927,Z5935,Z1927,Z1927⟩,⟨(R u120 Z2666 120),Z7312,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3852,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5014 u12 12) u36 36) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u98 98),Z6104,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5269 u36 36) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u80 Z759 80),(R (R Z4558 u36 36) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),(R Z5486 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4961 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1975 u98 98),(R Z5990 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2752,Z7625,Z2752,Z2752⟩⟩,⟨⟨Z282,Z3882,Z282,Z282⟩,⟨Z1322,(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),Z1322,Z1322⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,Z2976⟩,⟨⟨(R Z507 u76 76),Z4248,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5344 u20 20) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z6412 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6616,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R (R Z4979 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨Z2778,Z7825,Z2778,Z2778⟩⟩,⟨⟨Z320,(R (R Z4065 u12 12) u76 76),Z320,Z320⟩,⟨Z1355,(R (R Z5056 u12 12) u76 76),Z1355,Z1355⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6208,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,Z2997⟩,⟨⟨Z554,(R (R Z4304 u20 20) u60 60),Z554,Z554⟩,⟨(R u93 Z1498 93),(R Z5385 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6500,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3228⟩,⟨⟨Z929,(R (R Z4909 u12 12) u76 76),Z929,Z929⟩,⟨(R Z1787 u36 36),(R Z5671 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2578 49),Z6666,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,(R (R Z4930 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1866 u98 98),(R (R Z5787 u36 36) u60 60),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7045,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3811,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R Z1195 u88 88),(R (R Z5001 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,(R u120 Z2869 120)⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4112 u12 12) u60 60) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6272,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3043⟩,⟨⟨(R Z694 u16 16),Z4400,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5464 u36 36),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),(R Z6552 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R (R (R (R Z4949 u12 12) u20 20) u60 60) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨(R u120 Z2671 120),Z7514,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z244,Z3856,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R (R Z5019 u12 12) u36 36) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2187 u98 98),Z6116,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u113 Z2927 113)⟩,⟨⟨Z466,(R Z4160 u103 103),Z466,Z466⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5317 u20 20) u36 36),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z6372,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3088⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4566 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1593 93),Z5502,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z4966 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R Z2757 u56 56),(R Z7741 u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3886,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1336,(R (R (R Z5039 u12 12) u60 60) u76 76),Z1336,Z1336⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,Z2984⟩,⟨⟨(R Z511 u76 76),(R Z4258 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5361 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,Z6420,Z2381,Z2381⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z906 u20 20),(R (R Z4640 u60 60) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6632,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1146,Z1146⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6034,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,Z2801⟩,⟨⟨(R Z325 u8 8),(R (R Z4073 u12 12) u76 76),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1359,Z5093,Z1359,Z1359⟩,⟨Z2273,Z6216,Z2273,Z2273⟩,Z3015⟩,⟨⟨Z558,Z4316,Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2433 u103 103),Z6510,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3235 u64 64)⟩,⟨⟨Z933,(R (R (R Z4913 u12 12) u76 76) u103 103),Z933,Z933⟩,⟨Z1800,(R Z5727 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6678,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,(R (R Z4935 u12 12) u76 76),Z986,Z986⟩,⟨(R Z1870 u98 98),(R Z5831 u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z7138,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z3820,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1199 u88 88),(R (R Z5005 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z6082,Z2146,Z2146⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z406,(R (R Z4117 u12 12) u76 76),Z406,Z406⟩,⟨Z1402,Z5186,Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3048⟩,⟨⟨(R u80 Z710 80),(R Z4516 u36 36),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1556 29),(R Z5471 u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),(R Z6564 u98 98),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R Z1041 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z5966,Z1943,Z1943⟩,⟨Z2678,Z7540,Z2678,Z2678⟩⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,⟨Z1304,(R (R Z5023 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2192,(R Z6130 u98 98),Z2192,Z2192⟩,Z2946⟩,⟨⟨Z491,Z4188,Z491,Z491⟩,⟨Z1444,(R (R Z5330 u20 20) u36 36),Z1444,Z1444⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3092⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4584 u36 36),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u24 Z1611 24),Z5537,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2518 113),Z6602,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1109 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1990,Z6006,Z1990,Z1990⟩,⟨Z2768,Z7769,Z2768,Z2768⟩⟩,⟨⟨Z292,(R (R Z4052 u12 12) u76 76),Z292,Z292⟩,⟨Z1345,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1345,Z1345⟩,⟨Z2236,Z6172,Z2236,Z2236⟩,Z2989⟩,⟨⟨Z528,(R (R Z4276 u20 20) u36 36),Z528,Z528⟩,⟨(R u93 Z1490 93),(R (R (R Z5374 u20 20) u36 36) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6428,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3176⟩,⟨⟨Z921,Z4688,Z921,Z921⟩,⟨(R Z1734 u36 36),Z5607,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2552 113),Z6640,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),(R (R (R Z4988 u12 12) u60 60) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2807⟩,⟨⟨(R u72 Z332 72),(R (R Z4080 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1366,Z5100,Z1366,Z1366⟩,⟨Z2282,Z6228,Z2282,Z2282⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z562 u76 76),Z4336,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5401 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6520,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4918 u12 12) u60 60) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,(R (R Z5753 u36 36) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6683,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z5879,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2661 120),Z7207,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z191 u76 76),Z3842,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R Z5010 u12 12) u76 76),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2154,Z6090,Z2154,Z2154⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u65 Z434 65),(R Z4128 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R Z5212 u36 36),Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6352,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z747 u16 16),Z4548,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5479,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2504 49),Z6572,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1971 u98 98),Z5978,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨(R Z270 u8 8),Z3878,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1311,(R (R Z5028 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2199,Z6138,Z2199,Z2199⟩,Z2965⟩,⟨⟨Z503,(R Z4214 u36 36),Z503,Z503⟩,⟨(R Z1462 u76 76),(R Z5335 u20 20),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5544 u36 36),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2523 49),Z6608,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z4974 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1998,Z6014,Z1998,Z1998⟩,⟨(R u120 Z2774 120),Z7798,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z314,(R (R (R Z4058 u12 12) u20 20) u76 76),Z314,Z314⟩,⟨Z1350,(R (R Z5049 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2240,Z6192,Z2240,Z2240⟩,Z2993⟩,⟨⟨(R Z536 u12 12),(R (R Z4284 u20 20) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),(R (R (R Z5379 u20 20) u36 36) u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z925,(R (R (R Z4905 u12 12) u20 20) u76 76),Z925,Z925⟩,⟨Z1782,(R (R Z5664 u36 36) u103 103),Z1782,Z1782⟩,⟨(R Z2574 u98 98),Z6658,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z4992 u12 12) u36 36) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2096 45),Z6058,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z2811 u56 56)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R Z2292 u76 76),Z6252,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3031⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4360 u60 60),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5411 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6536 u98 98),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z962,(R (R Z4922 u12 12) u76 76),Z962,Z962⟩,⟨Z1851,(R (R Z5767 u36 36) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R (R (R Z4927 u12 12) u36 36) u76 76),Z971,Z971⟩,⟨Z1862,(R Z5777 u36 36),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z7009,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3797,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1187,(R (R Z4997 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u72 Z386 72),(R (R Z4104 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1388,(R (R Z5154 u36 36) u60 60),Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z6264,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6546 u98 98),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1030,Z1030⟩,⟨Z1930,Z5938,Z1930,Z1930⟩,⟨(R u120 Z2667 120),Z7370,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3853,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R (R (R Z5015 u12 12) u36 36) u76 76),Z1278,Z1278⟩,⟨(R Z2184 u98 98),Z6106,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u49 Z2907 49)⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨Z1413,(R Z5286 u103 103),Z1413,Z1413⟩,⟨Z2329,Z6369,Z2329,Z2329⟩,(R u128 Z3085 128)⟩,⟨⟨Z776,(R (R Z4560 u36 36) u103 103),Z776,Z776⟩,⟨(R u93 Z1590 93),(R Z5487 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z4963 u12 12) u60 60) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1976 u98 98),(R Z5992 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2754,Z7705,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z284 72),Z3883,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1323,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1323,Z1323⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,Z2978⟩,⟨⟨(R Z508 u76 76),(R Z4253 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5345 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z6414,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5558,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R (R Z4980 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z6024,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2780,Z7835,Z2780,Z2780⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4068 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1356,(R Z5057 u20 20),Z1356,Z1356⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z6210,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,Z2998⟩,⟨⟨Z555,(R Z4308 u20 20),Z555,Z555⟩,⟨(R u93 Z1499 93),(R (R Z5387 u20 20) u60 60),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z6502,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3229⟩,⟨⟨Z930,(R (R Z4910 u12 12) u76 76),Z930,Z930⟩,⟨(R Z1788 u36 36),Z5701,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,(R (R Z4931 u12 12) u76 76),Z983,Z983⟩,⟨(R Z1867 u98 98),Z5797,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7082,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3813,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R Z1196 u88 88),(R (R (R Z5002 u12 12) u36 36) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2138,Z6076,Z2138,Z2138⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4113 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1395,(R (R Z5169 u60 60) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6274,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3044⟩,⟨⟨(R Z695 u16 16),Z4416,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1552,(R Z5466 u36 36),Z1552,Z1552⟩,⟨(R u49 Z2495 49),(R Z6554 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4950 u12 12) u20 20) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨(R u120 Z2672 120),(R Z7523 u98 98),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z247,Z3857,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R (R Z5020 u12 12) u36 36) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u98 98),Z6118,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u113 Z2928 113)⟩,⟨⟨Z476,Z4164,Z476,Z476⟩,⟨Z1440,(R Z5318 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z6376,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4568 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1594 93),Z5508,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6594,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3704,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1106 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1985,Z6000,Z1985,Z1985⟩,⟨(R u120 Z2762 120),(R Z7746 u98 98),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z3898 u12 12) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,(R (R Z5040 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,Z2986⟩,⟨⟨Z512,(R Z4270 u20 20),Z512,Z512⟩,⟨(R u93 Z1487 93),(R (R Z5363 u20 20) u36 36),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6422,Z2382,Z2382⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z907 u20 20),(R Z4644 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1729,(R Z5585 u60 60),Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z6634,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2073 120),Z6036,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z2802⟩,⟨⟨(R u72 Z328 72),(R (R Z4076 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1360,(R Z5094 u103 103),Z1360,Z1360⟩,⟨Z2276,Z6218,Z2276,Z2276⟩,Z3017⟩,⟨⟨(R Z559 u76 76),(R Z4330 u36 36),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),(R (R (R Z5394 u20 20) u60 60) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,(R u128 Z3242 128)⟩,⟨⟨Z934,(R (R Z4914 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5731 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,(R (R Z4936 u12 12) u76 76),Z988,Z988⟩,⟨Z1871,(R Z5840 u60 60),Z1871,Z1871⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7145,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z180 72),Z3821,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1200,(R (R Z5006 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2150,Z6084,Z2150,Z2150⟩,(R u120 Z2878 120)⟩,⟨⟨(R u1 Z408 1),(R (R Z4119 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z5198 u20 20) u36 36),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3049⟩,⟨⟨Z714,Z4520,Z714,Z714⟩,⟨(R u29 Z1557 29),(R Z5472 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2500 49),Z6569,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4954 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1945,Z5968,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z7541,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1307,(R (R Z5024 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2193,(R Z6132 u98 98),Z2193,Z2193⟩,Z2952⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨Z1446,(R Z5331 u20 20),Z1446,Z1446⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3093⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4586 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5541,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z6603,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3726,Z88,Z88⟩,⟨(R u24 Z1111 24),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1993,Z6008,Z1993,Z1993⟩,⟨(R u120 Z2771 120),Z7778,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z293,(R (R Z4053 u12 12) u76 76),Z293,Z293⟩,⟨Z1347,(R (R Z5045 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2237,Z6180,Z2237,Z2237⟩,Z2990⟩,⟨⟨Z530,(R Z4277 u20 20),Z530,Z530⟩,⟨(R u93 Z1491 93),(R (R Z5375 u20 20) u36 36),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6430,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R Z1735 u36 36),(R Z5608 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2553 113),Z6644,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2089 45),Z6048,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2808 u56 56)⟩,⟨⟨(R u72 Z334 72),(R (R (R Z4082 u12 12) u36 36) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1368,(R Z5107 u103 103),Z1368,Z1368⟩,⟨Z2285,Z6238,Z2285,Z2285⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z563 u76 76),(R Z4338 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5402 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6524,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R Z958 u20 20),(R (R Z4919 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5754 u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6684,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1023,Z1023⟩,⟨(R u109 Z1906 109),Z5922,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,Z7257,Z2662,Z2662⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z5011 u12 12) u76 76),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,Z2893⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z6362 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3080⟩,⟨⟨(R Z748 u16 16),(R Z4553 u36 36),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z5480,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1972 u98 98),Z5980,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2742,Z7559,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z275 72),Z3879,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1316,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1316,Z1316⟩,⟨Z2203,Z6140,Z2203,Z2203⟩,(R Z2967 u60 60)⟩,⟨⟨Z504,Z4220,Z504,Z504⟩,⟨(R Z1463 u76 76),(R Z5339 u20 20),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z5545 u36 36),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6610,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1128,Z1128⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨(R u120 Z2775 120),Z7799,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z315,(R (R (R Z4059 u12 12) u20 20) u76 76),Z315,Z315⟩,⟨Z1351,(R (R Z5050 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2241,(R Z6196 u98 98),Z2241,Z2241⟩,Z2994⟩,⟨⟨(R Z537 u12 12),(R Z4288 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z5380 u20 20) u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),Z6440,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z926,(R (R Z4906 u12 12) u76 76),Z926,Z926⟩,⟨Z1783,(R Z5665 u36 36),Z1783,Z1783⟩,⟨Z2575,Z6660,Z2575,Z2575⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),(R (R Z4993 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2107,Z6060,Z2107,Z2107⟩,(R Z2812 u56 56)⟩,⟨⟨(R u72 Z380 72),(R (R Z4096 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1380,Z5143,Z1380,Z1380⟩,⟨(R Z2293 u76 76),(R Z6254 u98 98),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3033⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5417 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2474 80),(R Z6538 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z967,(R (R Z4923 u12 12) u76 76),Z967,Z967⟩,⟨Z1852,(R (R Z5771 u36 36) u60 60),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6798,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z979,(R (R Z4928 u12 12) u76 76),Z979,Z979⟩,⟨Z1864,(R Z5778 u36 36),Z1864,Z1864⟩,⟨Z2626,Z7017,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3799,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1191,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z4109 u12 12) u60 60) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1391,(R Z5156 u36 36),Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6268,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨Z689,(R Z4390 u103 103),Z689,Z689⟩,⟨(R u93 Z1534 93),Z5441,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6548 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1031,Z1031⟩,⟨Z1931,Z5954,Z1931,Z1931⟩,⟨Z2668,Z7390,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5016 u12 12) u36 36) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6108,Z2185,Z2185⟩,(R u49 Z2908 49)⟩,⟨⟨Z459,(R Z4152 u36 36),Z459,Z459⟩,⟨Z1414,Z5302,Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6370,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3086⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4562 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6586,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1098 24),(R (R Z4964 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1980,Z5994,Z1980,Z1980⟩,⟨(R Z2755 u56 56),Z7725,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3884,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1327,Z1327⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,Z2979⟩,⟨⟨(R Z509 u76 76),(R Z4254 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5353 u20 20) u36 36),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5565 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6624,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4981 u12 12) u36 36) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2068 120),Z6030,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2785,Z7844,Z2785,Z2785⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4069 u12 12) u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨Z2270,Z6212,Z2270,Z2270⟩,Z2999⟩,⟨⟨Z556,Z4313,Z556,Z556⟩,⟨Z1500,(R Z5388 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6504,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z931,(R (R (R Z4911 u12 12) u36 36) u76 76),Z931,Z931⟩,⟨(R Z1789 u36 36),(R Z5711 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2586 49),Z6674,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,(R (R Z4932 u12 12) u76 76),Z984,Z984⟩,⟨(R Z1868 u98 98),Z5810,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7087,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3816,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1197 u88 88),(R (R Z5003 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2140,Z6078,Z2140,Z2140⟩,(R u120 Z2872 120)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4115 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1396,Z5173,Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6276,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3046⟩,⟨⟨(R u80 Z708 80),Z4472,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),(R Z5468 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z6556 u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4951 u12 12) u20 20) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨(R u120 Z2673 120),Z7531,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨(R u93 Z1293 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,(R u113 Z2933 113)⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1441,(R (R Z5319 u20 20) u103 103),Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 Z813 80),(R Z4572 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),(R Z5522 u36 36),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1987,Z6002,Z1987,Z1987⟩,⟨(R u120 Z2763 120),(R Z7749 u98 98),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z289 72),Z3946,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1342,(R (R Z5041 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2231,Z6162,Z2231,Z2231⟩,Z2987⟩,⟨⟨Z524,(R (R Z4273 u20 20) u36 36),Z524,Z524⟩,⟨(R u93 Z1488 93),(R Z5368 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6424,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z908,(R Z4648 u103 103),Z908,Z908⟩,⟨Z1730,Z5597,Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z6636,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4985 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6038,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,Z2804⟩,⟨⟨(R u72 Z329 72),(R (R Z4077 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1363,Z5095,Z1363,Z1363⟩,⟨Z2279,Z6220,Z2279,Z2279⟩,Z3018⟩,⟨⟨(R Z560 u76 76),(R Z4332 u36 36),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5398 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2456 u64 64),Z6514,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3263⟩,⟨⟨Z936,(R (R Z4915 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1813 u103 103),Z5745,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6681,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1017,Z1017⟩,⟨(R u45 Z1873 45),(R Z5850 u60 60),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2659 120),Z7154,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,⟨(R u24 Z1203 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R u1 Z415 1),(R (R Z4120 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,(R Z5199 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6288,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3050⟩,⟨⟨Z722,(R Z4524 u103 103),Z722,Z722⟩,⟨(R u29 Z1565 29),(R Z5473 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z6570,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R (R Z4955 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z7542,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3874,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1309,(R (R (R Z5026 u12 12) u60 60) u76 76),Z1309,Z1309⟩,⟨Z2197,Z6134,Z2197,Z2197⟩,Z2953⟩,⟨⟨Z495,Z4196,Z495,Z495⟩,⟨Z1448,(R (R Z5332 u20 20) u103 103),Z1448,Z1448⟩,⟨(R u45 Z2338 45),Z6386,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3094⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4588 u36 36),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5542 u36 36),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2521 113),Z6604,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z4972 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨(R u120 Z2772 120),Z7789,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z298,(R (R Z4055 u12 12) u76 76),Z298,Z298⟩,⟨Z1348,(R (R Z5046 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2238,Z6182,Z2238,Z2238⟩,Z2991⟩,⟨⟨Z531,(R Z4280 u20 20),Z531,Z531⟩,⟨(R u93 Z1492 93),(R (R Z5376 u20 20) u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z923,Z4732,Z923,Z923⟩,⟨(R Z1736 u36 36),(R Z5622 u60 60),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2555 113),Z6654,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1153 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z2090 45),Z6050,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2809 u56 56)⟩,⟨⟨Z340,(R (R (R Z4084 u12 12) u36 36) u76 76),Z340,Z340⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨(R Z2290 u76 76),Z6240,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3028⟩,⟨⟨Z618,(R Z4340 u103 103),Z618,Z618⟩,⟨(R u29 Z1508 29),(R (R Z5405 u20 20) u60 60),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6528,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R Z959 u20 20),(R (R Z4920 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1849,(R (R Z5758 u36 36) u60 60),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76),Z1024,Z1024⟩,⟨(R Z1920 u103 103),Z5930,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2663,Z7268,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R (R Z5012 u12 12) u36 36) u76 76),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z6364 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3082⟩,⟨⟨(R u80 Z755 80),(R Z4554 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),(R Z5482 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1973 u98 98),Z5986,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2743,(R Z7589 u98 98),Z2743,Z2743⟩⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1317,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1317,Z1317⟩,⟨Z2205,Z6144,Z2205,Z2205⟩,(R Z2970 u60 60)⟩,⟨⟨Z505,(R Z4224 u103 103),Z505,Z505⟩,⟨(R Z1464 u76 76),(R (R Z5342 u20 20) u36 36),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3098⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4612 u60 60),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5548 u36 36) u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6612,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,(R (R Z4977 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2003,Z6018,Z2003,Z2003⟩,⟨(R u120 Z2776 120),Z7801,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z317,(R (R (R Z4060 u12 12) u20 20) u76 76),Z317,Z317⟩,⟨Z1353,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1353,Z1353⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,Z2995⟩,⟨⟨Z550,(R Z4292 u20 20),Z550,Z550⟩,⟨(R u93 Z1496 93),(R (R Z5381 u20 20) u36 36),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6444,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3209⟩,⟨⟨Z927,(R (R Z4907 u12 12) u76 76),Z927,Z927⟩,⟨Z1784,(R (R Z5669 u36 36) u60 60),Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6662,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1164,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1164,Z1164⟩,⟨(R u109 Z2110 109),(R Z6062 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4100 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨(R Z2294 u76 76),(R Z6256 u98 98),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3034⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4382 u36 36),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5421 u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6540 u98 98),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z968,(R (R Z4924 u12 12) u76 76),Z968,Z968⟩,⟨Z1853,(R Z5772 u36 36),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6876,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R (R (R Z4929 u12 12) u76 76) u103 103),Z980,Z980⟩,⟨(R Z1865 u98 98),(R (R Z5786 u36 36) u60 60),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z7029,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3800,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1193,(R (R Z5000 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6072,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z4111 u12 12) u60 60) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1392,Z5158,Z1392,Z1392⟩,⟨(R u109 Z2314 109),Z6270,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3042⟩,⟨⟨(R Z693 u16 16),(R Z4392 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z5459,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R Z6550 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1035,Z1035⟩,⟨Z1934,Z5956,Z1934,Z1934⟩,⟨Z2669,Z7493,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5018 u12 12) u36 36) u60 60) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u98 98),Z6114,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u113 Z2921 113)⟩,⟨⟨Z465,Z4156,Z465,Z465⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5313 u20 20),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z6371,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3087⟩,⟨⟨(R u80 Z806 80),(R Z4564 u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),Z5501,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1099 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨(R Z2756 u56 56),(R Z7733 u98 98),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u72 Z286 72),Z3885,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R (R Z5037 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2223,Z6156,Z2223,Z2223⟩,Z2982⟩,⟨⟨Z510,(R Z4256 u20 20),Z510,Z510⟩,⟨(R u93 Z1485 93),(R Z5357 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6418,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z883,(R Z4628 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5574 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6630,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R (R Z4982 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2069 72),Z6032,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2787,Z7846,Z2787,Z2787⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4072 u12 12) u76 76),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1358,(R (R Z5078 u20 20) u36 36),Z1358,Z1358⟩,⟨Z2271,Z6214,Z2271,Z2271⟩,Z3011⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨(R u29 Z1501 29),(R Z5389 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6508,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z932,(R (R Z4912 u12 12) u76 76),Z932,Z932⟩,⟨Z1799,Z5720,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z985,(R (R (R Z4934 u12 12) u60 60) u76 76),Z985,Z985⟩,⟨Z1869,(R Z5827 u103 103),Z1869,Z1869⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7099,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z174 72),Z3818,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1198 u88 88),(R (R (R Z5004 u12 12) u76 76) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4116 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1400,Z5176,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6278,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3047⟩,⟨⟨(R u80 Z709 80),(R Z4503 u60 60),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),(R (R Z5470 u36 36) u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R Z6560 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),(R (R Z4952 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1941,Z5964,Z1941,Z1941⟩,⟨Z2674,Z7539,Z2674,Z2674⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨(R u93 Z1299 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,Z6128,Z2191,Z2191⟩,Z2942⟩,⟨⟨(R Z483 u12 12),Z4184,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1443,(R Z5320 u20 20),Z1443,Z1443⟩,⟨(R u45 Z2335 45),Z6380,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4580 u36 36) u60 60),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6601,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R (R (R Z4969 u12 12) u36 36) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1989,Z6004,Z1989,Z1989⟩,⟨(R u120 Z2764 120),(R Z7761 u98 98),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z291,(R (R Z4051 u12 12) u76 76),Z291,Z291⟩,⟨Z1343,(R (R Z5042 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,Z2988⟩,⟨⟨Z525,(R (R Z4274 u20 20) u36 36),Z525,Z525⟩,⟨(R u93 Z1489 93),(R (R Z5373 u20 20) u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6426,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3158⟩,⟨⟨Z920,Z4668,Z920,Z920⟩,⟨(R Z1733 u36 36),Z5603,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2550 113),Z6638,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1149 24),(R (R Z4986 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6040,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,Z2805⟩,⟨⟨(R u72 Z331 72),(R (R Z4079 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1364,Z5097,Z1364,Z1364⟩,⟨Z2280,Z6224,Z2280,Z2280⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z561 u76 76),Z4334,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z5400 u20 20) u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),Z6518,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3291 128)⟩,⟨⟨Z953,(R (R Z4916 u12 12) u76 76),Z953,Z953⟩,⟨(R Z1814 u103 103),Z5746,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6682,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1018,Z1018⟩,⟨Z1894,Z5875,Z1894,Z1894⟩,⟨(R u120 Z2660 120),Z7165,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3830,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z5009 u12 12) u60 60) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2152,Z6088,Z2152,Z2152⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R u1 Z420 1),Z4124,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R Z5203 u20 20),Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6350,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3051⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R u29 Z1566 29),Z5476,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2503 49),Z6571,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4956 u12 12) u36 36) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨Z2731,Z7543,Z2731,Z2731⟩⟩,⟨⟨(R Z269 u8 8),Z3875,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,(R (R Z5027 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2198,Z6136,Z2198,Z2198⟩,Z2964⟩,⟨⟨Z502,Z4212,Z502,Z502⟩,⟨Z1454,(R Z5334 u20 20),Z1454,Z1454⟩,⟨(R u45 Z2339 45),Z6388,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4590 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5543 u36 36) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2522,Z6606,Z2522,Z2522⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1120,(R (R Z4973 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨(R u120 Z2773 120),Z7797,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z300,(R (R Z4056 u12 12) u76 76),Z300,Z300⟩,⟨Z1349,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1349,Z1349⟩,⟨Z2239,Z6184,Z2239,Z2239⟩,Z2992⟩,⟨⟨(R Z534 u12 12),(R (R Z4281 u20 20) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5377 u20 20) u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6434,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z924,(R (R Z4904 u12 12) u76 76),Z924,Z924⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1154 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2095 45),Z6052,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2810 u56 56)⟩,⟨⟨Z343,(R (R Z4088 u12 12) u76 76),Z343,Z343⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨(R Z2291 u76 76),Z6244,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3029⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4352,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5409 u20 20) u60 60),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6534 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4921 u12 12) u20 20) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,(R (R Z5762 u36 36) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1025,Z1025⟩,⟨Z1924,Z5931,Z1924,Z1924⟩,⟨(R u120 Z2665 120),Z7285,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3850,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R (R (R Z5013 u12 12) u36 36) u76 76) u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2178,Z6096,Z2178,Z2178⟩,(R u49 Z2901 49)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5219 u60 60),Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 Z757 80),(R Z4556 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z5988,Z1974,Z1974⟩,⟨Z2751,Z7605,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1321,Z1321⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,Z2975⟩,⟨⟨(R Z506 u76 76),Z4231,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1465 u76 76),(R Z5343 u20 20),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2361 109),(R Z6410 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6614,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R (R Z4978 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨Z2777,Z7810,Z2777,Z2777⟩⟩,⟨⟨Z318,(R (R Z4064 u12 12) u76 76),Z318,Z318⟩,⟨Z1354,(R (R (R Z5055 u12 12) u60 60) u76 76),Z1354,Z1354⟩,⟨Z2243,Z6204,Z2243,Z2243⟩,Z2996⟩,⟨⟨Z551,(R Z4296 u20 20),Z551,Z551⟩,⟨(R u93 Z1497 93),(R Z5383 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R Z6496 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3211⟩,⟨⟨Z928,(R (R Z4908 u12 12) u76 76),Z928,Z928⟩,⟨(R Z1786 u36 36),(R Z5670 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1167,(R (R Z4995 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z6064 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u72 Z383 72),(R (R Z4101 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1382,(R Z5148 u36 36),Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6260,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3035⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4384 u36 36),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2479 80),(R Z6542 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z969,(R (R Z4925 u12 12) u76 76),Z969,Z969⟩,⟨Z1854,(R Z5773 u36 36),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6951,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33314 ok33314)
