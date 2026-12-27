import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 9076861011850404134926) (lf 57349)) (node (lf 10773348923200854310916) (lf 1008900885470511148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516143) (lf 8264925065921484406828) (lf 516143) (lf 516143)) (node (lf 843877) (lf 138001863983142) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9076770951952484466724) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 954875276826345539) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 13154607232) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667176464518) (lf 3244397) (lf 1071986466840494188) (lf 95667176464518)) (node (lf 31339638579237) (lf 7822203192758487072784) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 738675560167014408) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9002641686692668473352) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 7822239228152575868956) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 1130517865209397262) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 8560036924712169029644) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3309861) (lf 1098959681529741332) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1144009971319988270) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96718788228421268288241712) (lf 954857684640268332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 13154607152) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3440973) (lf 972878680487821360) (lf 11476770955)) (node (lf 1062952877763674276) (lf 1008923970718318659) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 9298167919530025418806) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1130522267685158992) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3187075) (lf 1098987169320435782) (lf 5435957261)) (node (lf 134702322573477) (lf 8264961079325340647440) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 1062934733338279944) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 972852292208689160) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563860629) (lf 918820090991370268) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751533025017898) (lf 8265060165114212745244) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056415) (lf 891797948303196180) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 972885281047511052) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074084997) (lf 3440943) (lf 1107993270539960342) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 1008913531129298998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276964839618) (lf 9371756733043346669614) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 8590942256) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3359063) (lf 127551939608624) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 7084252365015470014480) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 9371900858127027437632) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590573) (lf 1130534362850115672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3178881) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8265060158517142978576) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 137998104920076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 8707754990291166740488) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 100066833752118) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 819750800967778350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 107762542624790) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 9076861010750892507148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 936856485639094308) (lf 2617434119)) (node (lf 1044936279962468488) (lf 1008911876090257472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 9371954891426951331886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 108864805494854) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 936857587298205766) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 963862688898400272) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 9298167931624653324364) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 1108015258960576620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645553156100) (lf 864780748316999696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 1008898685977493532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798329) (lf 8559928838321111941132) (lf 16577798329) (lf 16577798329))) (node (node (lf 794653) (lf 139651064332414) (lf 794653) (lf 794653)) (node (lf 16980123837) (lf 1008911880922333248) (lf 16980123837) (lf 16980123837)) (node (lf 139653010940118) (lf 90170355744804) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 9076626824669780443150) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 1062930883168043028) (lf 155655)) (node (lf 125905692598437) (lf 1144008871808360492) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130517866820010022) (lf 843843) (lf 843843))) (node (node (lf 1188989885118226436) (lf 3522881) (lf 891820489499525158) (lf 1188989885118226436)) (node (lf 33538393350157) (lf 1008918479804039244) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710733) (lf 864791188845625398) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257833) (lf 972886381565771846) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 3285391) (lf 1108019661906034804) (lf 1140973581)) (node (lf 64324987412517) (lf 9371729694952907980816) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429731860) (lf 828747552714588168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9224480056519836713138) (lf 7969633025762309292040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175943) (lf 107213659275292) (lf 3691175943) (lf 3691175943)) (node (lf 12416622761) (lf 9371765730346996776988) (lf 12416622761) (lf 12416622761)) (node (lf 761939) (lf 1062934733740933134) (lf 761939) (lf 761939)) (node (lf 70926889558125) (lf 891789696731316236) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3227943) (lf 9076536757075279380502) (lf 1335443)) (node (lf 96218610196615) (lf 918833285130903604) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953567420) (lf 9298077842039919706156) (lf 12953567420) (lf 12953567420)) (node (lf 8929278100447367282850) (lf 114359611818032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 118760409858096) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 1144031961552699459) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 963875879145504832) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 1071971070926241872) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398537) (lf 3416479) (lf 1062963869859545168) (lf 44533509398537)) (node (lf 134702322458773) (lf 7822284257551779889168) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1130537656016338952) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 891820487486259208) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416360585) (lf 1008895937198424092) (lf 12416360585) (lf 12416360585)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 7969885229540465754124) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 8707754997987748134934) (lf 13221601413)) (node (lf 128104447402149) (lf 105564055601216) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 864786790799114286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3490135) (lf 972885284000301112) (lf 95117487743109)) (node (lf 131403384971431) (lf 7895909104260166680592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504246260973486094) (lf 9298167925027583557696) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 8523735147) (lf 1062977065811017832) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 702640711203520528) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9371900831738748370960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 891797947766325260) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 936823497874341896) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038557708) (lf 107215269986368) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 1008901985317683246) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 7305586271203111387150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 7969885242734605287460) (lf 10134560903)) (node (lf 3020251147) (lf 1135014321366990912) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 864790089333997620) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 118760410407000) (lf 15638257831) (lf 15638257831))) (node (node (lf 139279) (lf 3514795) (lf 1107994373138595910) (lf 139279)) (node (lf 1369129474381430800) (lf 7084324422609508073488) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 9371954912317672259668) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040927441) (lf 1130538762373087342) (lf 16040927441) (lf 16040927441))) (node (node (lf 99516339626131) (lf 79169669586960) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937331252) (lf 774704902646890524) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 48934106603593) (lf 1130494775464869902) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443449529) (lf 882787999732121612) (lf 16443449529) (lf 16443449529))) (node (node (lf 4362313745) (lf 878297596391964716) (lf 4362313745) (lf 4362313745)) (node (lf 12684992669) (lf 117659019165768) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 1130512369127571492) (lf 6510288977) (lf 6510288977)) (node (lf 3490059) (lf 1044942875219787790) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 972885281584381972) (lf 1106053)) (node (lf 125906229502117) (lf 918829986595848227) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 864785691287486508) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1062940781927301158) (lf 1925349) (lf 1925349))) (node (node (lf 9731907717) (lf 3293511) (lf 891803994274971686) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 963886881576763476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 8265006136212335362102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908905) (lf 1062958374113345606) (lf 1908905) (lf 1908905))) (node (node (lf 44531361898505) (lf 3277173) (lf 936857582734803014) (lf 44531361898505)) (node (lf 64325255864341) (lf 7822230214356251344912) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262711230484) (lf 891797947497889800) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 1558312547454173258) (lf 1130485979774369812) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 114852565098911132447113276) (lf 1062926485121531916) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3375405) (lf 1107967979624464406) (lf 872488965)) (node (lf 127004935774343) (lf 1135014320561684532) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 9371954890327439704108) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 127553751547952) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3490127) (lf 13154385968) (lf 42333143965709)) (node (lf 26941189316623) (lf 1144037459110920259) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 7822338327135587500096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1107999867945271376) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 3539325) (lf 9076861052532334362712) (lf 114908697059465)) (node (lf 9002839869819446395028) (lf 9371810759746200797200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 137997837139976) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1062957273326649352) (lf 2023543) (lf 2023543))) (node (node (lf 101165137297544) (lf 1144000075715338268) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564827) (lf 783720904437121068) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1098963531162615828) (lf 1810525) (lf 1810525)) (node (lf 70927023841377) (lf 891789700623810572) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 972859991474765846) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528711) (lf 8265006131814288850990) (lf 4899528711) (lf 4899528711)) (node (lf 7986815079) (lf 1130531062167699512) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552868493) (lf 3277145) (lf 7674737348549831868472) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 774711504548495376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 1008922871206674504) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1130537662458789992) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 774698305241579536) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 9298167898639304491024) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1130522263121756172) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 8707908112678497615880) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282651873428) (lf 116561320149076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 864791195288076342) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130531059885998102) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 8781388847497343172622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3309881) (lf 7969930278730879074340) (lf 11208351879)) (node (lf 11611234443) (lf 116553870278723) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8265006135112823734324) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 138004280148072) (lf 16577781959) (lf 16577781959))) (node (node (lf 122887) (lf 3178857) (lf 114362363674704) (lf 122887)) (node (lf 12282405043) (lf 8264916043329066860560) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9372081014206750490710) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 6124949611188743929864) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295474325) (lf 954842291477438480) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719541) (lf 7084333436405832597532) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346977352) (lf 828747553117241358) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 135256306548920) (lf 882795696313630732) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1008923975550238806) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1044925283906158628) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 8560181040999756775438) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 891794098670321684) (lf 1597573)) (node (lf 8412526037914533249156) (lf 963865983540813870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351))) (node (node (lf 756683911430455428) (lf 3424585) (lf 9076861025044543668262) (lf 756683911430455428)) (node (lf 130303739125901) (lf 1135023667417153620) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3277175) (lf 8707908146763358076998) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 7084369458605781860368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 972862740790706184) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 828737101985349640) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429905047) (lf 864780749122306076) (lf 14429905047) (lf 14429905047)) (node (lf 516147) (lf 918820090991411228) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 85222083657748) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 8560117989505461846028) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 891820488425783318) (lf 2483134469)) (node (lf 127005875298439) (lf 864791188510081078) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 7527082325669036064814) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 138004682096688) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 108860241657904) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 756690508969115664) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436432455) (lf 9371864829330008408128) (lf 5436432455) (lf 5436432455)) (node (lf 16980484301) (lf 1130531064315183192) (lf 16980484301) (lf 16980484301))) (node (node (lf 936828446616682632) (lf 3441023) (lf 9076861061328427384936) (lf 936828446616682632)) (node (lf 31339772698647) (lf 1008885487811231760) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 698140415009931276) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 107761267376136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118759605059720) (lf 95668787241006) (lf 118759605059720) (lf 118759605059720)) (node (lf 2056371) (lf 918828893258481708) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 1729453183866994784) (lf 972854493916626956) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 936838887815643172) (lf 2617319431)) (node (lf 828755251310133384) (lf 963875879145463872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200121538) (lf 8265060175009817395246) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 9076861034940148318264) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 864783497096069136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 1144052852273938504) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 1071986464089030764) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836931262867980292) (lf 783705504496336912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 783718704608559132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1071941932861472780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896681) (lf 1098953084459974664) (lf 16577896681) (lf 16577896681))) (node (node (lf 516111) (lf 123158389915744) (lf 516111) (lf 516111)) (node (lf 95509714830349899516968988) (lf 105564391145536) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980353181) (lf 1130534358420930582) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 891790796242944014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 9002947946860493013028) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 123158389325896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532530700077023240) (lf 1008905279020531764) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 138004682801262) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 3309929) (lf 1098997069488488536) (lf 783705509597364358)) (node (lf 16308953267) (lf 6715398548333900709904) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 698134917183275016) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 7674476113383164837896) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 1008885487811190800) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 8264952078723155656732) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 138001863786510) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 747674507178983436) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 6641611587432091074604) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 90170356400164) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 8560262105793049591822) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 1107963582249615374) (lf 155653)) (node (lf 10773348927598900822020) (lf 1008900880973979692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 891803996086911014) (lf 942181) (lf 942181))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 972867688056160292) (lf 9740205138888510980100)) (node (lf 33538393350181) (lf 963882476215304259) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 197919140266056) (lf 16845930624) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 95667109314694) (lf 3260781) (lf 1108015263859523692) (lf 95667109314694)) (node (lf 31339638579221) (lf 7895990169053459496976) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 747682759421771784) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 630578723212591112) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 1144003925214478352) (lf 3691175955) (lf 3691175955)) (node (lf 106115288703145) (lf 7896026204447548293148) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272277) (lf 972862741193359374) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 8707610877302113878028) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1204363) (lf 3326245) (lf 7305649325995941199894) (lf 1204363)) (node (lf 10847144912192639614982) (lf 864790088998453300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 1008900880974020652) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 16845930544) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3457357) (lf 101163660148784) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1008923977362178134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 9371954895824997842998) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 1044949473161969744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398541) (lf 3219847) (lf 8560262142076933308496) (lf 44533509398541)) (node (lf 134702322573461) (lf 9297978747454954586128) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 1071941932593037320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549813) (lf 74775381016584) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416376969) (lf 954848888547205148) (lf 12416376969) (lf 12416376969)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130512368053829652) (lf 1826971) (lf 1826971)) (node (lf 14093889002893577470014) (lf 1044942875085570060) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 107762206900246) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 7084369475098456277038) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 107764488822840) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3408215) (lf 1108015258624950320) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 702640711539064848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 8265105220901695832128) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 1130538760896692312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 3211649) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 9371864802941729341456) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713690646) (lf 828747552983023628) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783959) (lf 891787501600555016) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286173) (lf 100066832965686) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 864786797241565230) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 107762206859286) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1062926486464200716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3473719) (lf 972885282658123812) (lf 4764917767)) (node (lf 1044936279962452104) (lf 1008913531800387648) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852103) (lf 7084369478396991160372) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 138001998446662) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980976582788) (lf 3375457) (lf 972886384317235270) (lf 7527046286980976582788)) (node (lf 11215908654132681342992) (lf 1008898685172187152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 9371954907919625748556) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 1130538762238869612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312403) (lf 864770297789153296) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 6420241642551826022428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577667257) (lf 8707502790911056789516) (lf 16577667257) (lf 16577667257))) (node (node (lf 532497) (lf 783720896249823267) (lf 532497) (lf 532497)) (node (lf 12685058221) (lf 1135012670488936512) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 828740405352136718) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 8707691946493453205524) (lf 548871)) (node (lf 99517145063557) (lf 864786796906020910) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1130522264866586662) (lf 942147) (lf 942147))) (node (node (lf 9731907719) (lf 3547567) (lf 972885282792341542) (lf 9731907719)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 7527136373262611120182) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1130522267014070342) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175854093) (lf 3482023) (lf 134153572974708) (lf 26939175854093)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1130504670667014152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 639585922467348488) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 774708756574732316) (lf 5838659591) (lf 5838659591)) (node (lf 12416622761) (lf 864776895194464284) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 1071941932995690510) (lf 761931) (lf 761931)) (node (lf 70926889558077) (lf 936825693676109836) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597587) (lf 3260711) (lf 828744798566744086) (lf 1597587)) (node (lf 127005338443943) (lf 963869282075697204) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953567416) (lf 8265096202707324796972) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 138002668585008) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3408207) (lf 127556503011376) (lf 1155085)) (node (lf 1433647) (lf 1144031966183538774) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1008911876090298432) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 1130534362313244752) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 3441021) (lf 1071971069114302544) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 7896071233846752313360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 936856483760046088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563844233) (lf 1008892084880957468) (lf 14563844233) (lf 14563844233)) (node (lf 2056381) (lf 9298167905236374257692) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130531059751780372) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678910) (lf 8560181039900245147660) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 891795198181949462) (lf 11074183301)) (node (lf 101716168335497) (lf 105557948653632) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 936849887965347896) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3539287) (lf 1044942878038360120) (lf 112709673787525)) (node (lf 131404458746023) (lf 8264843985735028801552) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754050588686) (lf 9371954901322555981888) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8523735143) (lf 1071984265065775208) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8265105194513416765456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8560262102494514708488) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 13087604808) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 864790095776448564) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 936833944711200790) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 675618018021261326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 8560181053094384680996) (lf 11208302727)) (node (lf 7181017131) (lf 1144019866924638272) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 7527136372163099492404) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 118760410144856) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154255887) (lf 3162467) (lf 108864805535814) (lf 3154255887)) (node (lf 1369129474381414416) (lf 774698305577123856) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432081) (lf 9372081013107238862932) (lf 14027432081) (lf 14027432081)) (node (lf 15906709713) (lf 1130538762775740532) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108525670547) (lf 107212047974416) (lf 117108525670547) (lf 117108525670547)) (node (lf 171527639580724) (lf 7527046286976412385308) (lf 171527639580724) (lf 171527639580724)) (node (lf 53332287348809) (lf 85221681004558) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 7305586270103599759372) (lf 15638143161) (lf 15638143161))) (node (node (lf 6510092305) (lf 810742501865848876) (lf 6510092305) (lf 6510092305)) (node (lf 16980091053) (lf 123156577386568) (lf 16980091053) (lf 16980091053)) (node (lf 8657838169) (lf 936838892849070116) (lf 8657838169) (lf 8657838169)) (node (lf 3195149) (lf 1107993270003089422) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1044942875622440980) (lf 1138821)) (node (lf 6641602578041397330052) (lf 918829986596020270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019871287656622) (lf 7527136367765052981292) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3342663) (lf 936839990548758566) (lf 92918464454789)) (node (lf 90673421238059478307651596) (lf 1008922871206674499) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 9298023804341949300790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473615) (lf 3342709) (lf 8560262136579375169606) (lf 3288473615)) (node (lf 64325524299797) (lf 8264952072126085890064) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798452) (lf 7674584199774221926408) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642899) (lf 810737553593761820) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 8265006121918684200988) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 738675560972320788) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 76974404272140) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 882806692101160982) (lf 1409359877)) (node (lf 100617059360903) (lf 1144013269854871604) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 9372080991117006307372) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 138004279394352) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3539279) (lf 936857579513495600) (lf 42334217707533)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 7896125303430559924288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 114359612211280) (lf 16980484325) (lf 16980484325))) (node (node (lf 114908697043081) (lf 3359103) (lf 1062968267906056280) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 918813493921644560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 1071964472581406728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118757323341960) (lf 1144021518205829148) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056383) (lf 810742502201393196) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130537656821645332) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841345) (lf 936825696897597452) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3391797) (lf 9076861016248450646038) (lf 1105927)) (node (lf 128105521160357) (lf 954868679756505152) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839052807) (lf 9298023799943902789678) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1062950677531951160) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3342681) (lf 891813889879621688) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 783718703803252752) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 1008923970718318664) (lf 5436448841) (lf 5436448841)) (node (lf 13503584176538450182190) (lf 1108013062084804712) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29139004465171) (lf 878296495001272336) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 9371954874934276915216) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1044920335097200652) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 9076861008551869251592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990895282651873420) (lf 117659019796566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 100066833006646) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1062934734277804054) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 7305658328797149446158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 8560226089090658467876) (lf 13355835527)) (node (lf 15772000427) (lf 117660831105096) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 129755526684780) (lf 16577781927) (lf 16577781927))) (node (node (lf 385039) (lf 3211625) (lf 1044953873959944280) (lf 385039)) (node (lf 12148170899) (lf 9297933711458680799248) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 15973843152) (lf 630578717843881992) (lf 15973843152) (lf 15973843152))) (node (node (lf 12147925125) (lf 963859940119330832) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 8264925057125391384604) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346960968) (lf 1130504671069667342) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1108019664322756792) (lf 7305649320498383061004) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1351843) (lf 94568939323436) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1135030262674980960) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 1062939682415673380) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 891790800135438350) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 936830094944108564) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1008901980485607470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 9298023798844391161900) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3457353) (lf 1071947979370119206) (lf 1006739467)) (node (lf 103915460010125) (lf 1144030862041055299) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 8265096208204882935862) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1107994370387132486) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 3309943) (lf 9076861042636729712710) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 819734301850910736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 1130522262853320712) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662517) (lf 107761266720776) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870385950048390) (lf 864776894858919964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 963856087936204828) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1130504671472320532) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 828739305840508940) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 972885281718599702) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 878307492667850806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 7822230230848925761582) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 134150821412912) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098436) (lf 3424597) (lf 114357799878704) (lf 81000834017453136398098436)) (node (lf 61026049810447) (lf 6346382602065745772560) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436432399) (lf 7896161332227578953792) (lf 5436432399) (lf 5436432399)) (node (lf 16980484269) (lf 1062968269717995608) (lf 16980484269) (lf 16980484269))) (node (node (lf 114358941237388) (lf 3473791) (lf 9076870070726705397868) (lf 114358941237388)) (node (lf 65424767508519) (lf 1134986279256653840) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783987) (lf 7674737322161552801800) (lf 17114783987) (lf 17114783987))) (node (node (lf 118759605043336) (lf 107214062026798) (lf 118759605043336) (lf 118759605043336)) (node (lf 1400987) (lf 963864889532268588) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 85222217875478) (lf 6241820749) (lf 6241820749)) (node (lf 1729453183866994752) (lf 8707908114877520871436) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 7674674287159932289060) (lf 4764803079)) (node (lf 1044936279962468516) (lf 963877535526600768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117661100425350) (lf 8265096203806836424750) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927719) (lf 101165472677944) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 1062950675720011832) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 92368640999440) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436416017) (lf 8265096220299510841420) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 1099008061853302892) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 810740302372831260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1098963530625744908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896665) (lf 882783601685544972) (lf 16577896665) (lf 16577896665))) (node (node (lf 157234323701774) (lf 138549740724348) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953559221) (lf 918839888374759488) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 972855590743572494) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 9076734923155465437220) (lf 7305658333200028598407)) (node (lf 1417261) (lf 138546787188803) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 138005085454452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79174434898054) (lf 3342697) (lf 1108004268743245912) (lf 79174434898054)) (node (lf 16308920467) (lf 7084333429808762830864) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 7969624018563054534664) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 1008913528579162128) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 7084369465202851627036) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 891797947900542990) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 882796795825274892) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 91269867372582) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326231) (lf 8781623034677966864398) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 882788000268992532) (lf 548869)) (node (lf 99517413531813) (lf 1008913530458210348) (lf 99517413531813) (lf 99517413531813)) (node (lf 1040447) (lf 7527082324569524437036) (lf 1040447) (lf 1040447)) (node (lf 827427) (lf 1130512369261789222) (lf 827427) (lf 827427))) (node (node (lf 1188989884648439812) (lf 3408193) (lf 9076861023945032040484) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 1008918477656555596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 9371954894725486215220) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 197919140249672) (lf 936857584546742342) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1187857) (lf 3342701) (lf 129755526463596) (lf 1187857)) (node (lf 64325255864371) (lf 8264925050528321617936) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 85221278351368) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 882783601417109512) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 1143993478645571600) (lf 5838659603) (lf 5838659603)) (node (lf 12953526453) (lf 8264961085922410414108) (lf 12953526453) (lf 12953526453)) (node (lf 1777877) (lf 1044920335231418382) (lf 1777877) (lf 1777877)) (node (lf 2056427) (lf 828739301008605196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7674584207470803320854) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 878307492533633076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 7822338316140471222316) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 108862053597232) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3490125) (lf 108864805060656) (lf 11476787339)) (node (lf 1062952877763674252) (lf 1135024762163740739) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 918839882200711232) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590572) (lf 1130531063778312272) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3288473609) (lf 3375485) (lf 972891877311971408) (lf 3288473609)) (node (lf 101716973625493) (lf 864770298124697616) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 1130534357481406472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 882806691161636872) (lf 16443547861) (lf 16443547861))) (node (node (lf 14563860617) (lf 963859940924637212) (lf 14563860617) (lf 14563860617)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 936833944576983060) (lf 1728715) (lf 1728715)) (node (lf 14093889002893577404478) (lf 1062957273595084812) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 101716168335525) (lf 1135014320695902262) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878448541828) (lf 7896026214343152943150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 107764488560696) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3424599) (lf 891820490707484728) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 7526974222785304559632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 9298122889031309770816) (lf 7449665551) (lf 7449665551)) (node (lf 9298226494919463764140) (lf 118757658722392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570207763) (lf 3342721) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 8265096187314162008080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419007622332438) (lf 107762542542860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783927) (lf 7969930263337716285448) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946329101) (lf 105564391891008) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 95668786495534) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 138001863852054) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 666610813397794830) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 107763146424356) (lf 4765048839)) (node (lf 1400875) (lf 1135012667535654947) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 114362363895888) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3408225) (lf 1044943978355294278) (lf 1171471)) (node (lf 1369129474381430828) (lf 6420241635954756255760) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396644407632368042000) (lf 8265105231896812109908) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960233) (lf 1130537662861443182) (lf 16040960233) (lf 16040960233))) (node (node (lf 12147925139) (lf 878307490117713936) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 7305577262904345001996) (lf 16443580633) (lf 16443580633))) (node (node (lf 794641) (lf 783720904101576748) (lf 794641) (lf 794641)) (node (lf 12685058205) (lf 1144019869743693888) (lf 12685058205) (lf 12685058205)) (node (lf 8657838173) (lf 107763146645540) (lf 8657838173) (lf 8657838173)) (node (lf 3326217) (lf 891820487888912398) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 828743703887020052) (lf 548883)) (node (lf 125906229469349) (lf 864786790463569966) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1044926383417786406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454791) (lf 3162439) (lf 107763280642086) (lf 92918464454791)) (node (lf 59926403915789) (lf 1144026463994478659) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802504266) (lf 7822284278442500816950) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1908965) (lf 1044943975603830854) (lf 1908965) (lf 1908965))) (node (node (lf 1140973577) (lf 3178869) (lf 7969930297422576746566) (lf 1140973577)) (node (lf 31339638464533) (lf 810727102596153360) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 107762542510088) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 68727329415221) (lf 675614719486377992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 774704902311346204) (lf 5838921751) (lf 5838921751)) (node (lf 1515701) (lf 7527136358968959959068) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 1130534357884059662) (lf 680011) (lf 680011)) (node (lf 114852675792889672658288700) (lf 972854491231944716) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 891795194289455126) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1008905279020490804) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953551032) (lf 8265105209906579554348) (lf 12953551032) (lf 12953551032)) (node (lf 7315726437) (lf 118757658394672) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674763) (lf 3440975) (lf 130855037943856) (lf 42334217674763)) (node (lf 26941189349415) (lf 1135030259721961539) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 1135012667535720512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 1098992668690514000) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724190736521) (lf 3473789) (lf 1098992666878574672) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 8265006115321614434320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1130538755527983112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664330421) (lf 972885280779075592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139157) (lf 1008913529384468508) (lf 14564139157) (lf 14564139157)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1062934734143586324) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 8707754992490189996044) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 936831194455736342) (lf 13221666949)) (node (lf 128105521160359) (lf 107215269199936) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839069255) (lf 7822284274044454305838) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 1130522266074546232) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3178841) (lf 1098986073566904376) (lf 95118293082253)) (node (lf 131403384938639) (lf 9297861653864642740240) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754050555918) (lf 9372081002112122585152) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 69826438291503) (lf 1130534363923857512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 92369916657680) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9298122862643030704144) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 936833944040112140) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 8707836055084459556872) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 846763051944411276) (lf 112163273637964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 98967321378868) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130522263792844822) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 7305649321597894688782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3227961) (lf 9076689887159191650340) (lf 13355786375)) (node (lf 7181033515) (lf 1144021520621748288) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 138003206406232) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3195235) (lf 972891881875374160) (lf 3154239499)) (node (lf 1466419) (lf 7527046280379342618640) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 9298167937122211463254) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 5239505895649074839560) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10537312389) (lf 918813493921603600) (lf 10537312389) (lf 10537312389)) (node (lf 171528109367350) (lf 8264916049926136627228) (lf 171528109367350) (lf 171528109367350)) (node (lf 53332287332425) (lf 78073580355598) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306680024) (lf 6125057699778824273932) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1297089473536032784) (lf 810742495423397932) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 16980091037) (lf 1008918477992099916) (lf 16980091037) (lf 16980091037)) (node (lf 8657838161) (lf 1130517866685792292) (lf 8657838161) (lf 8657838161)) (node (lf 3244301) (lf 107761670029326) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1098986071150985236) (lf 1204357)) (node (lf 8412526040113757855906) (lf 918841538044854318) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1071947981182058534) (lf 1876163) (lf 1876163))) (node (node (lf 11342520453) (lf 3375433) (lf 8781623047872106397734) (lf 11342520453)) (node (lf 90673421238057828838834188) (lf 1008922877850550356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 9371810780636921724982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 109412288176133265261412394) (lf 1071965573368102982) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957263) (lf 3162487) (lf 8707836089169320017990) (lf 5435957263)) (node (lf 64324987297813) (lf 9297969740255699828752) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 936833943771676680) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 738665114269679624) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 12282159239) (lf 12282159239)) (node (lf 1515689) (lf 9298023790048298139676) (lf 1515689) (lf 1515689)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 882806691430072332) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 7305739397988488773654) (lf 2483101701)) (node (lf 127005875364007) (lf 1144021519816441908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 6715425586424339398702) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 129752774836272) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3244369) (lf 972886377069330480) (lf 42334217805837)) (node (lf 61026184060943) (lf 1144052852273938499) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 138002668978256) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724123619464) (lf 3383707) (lf 1071975467160813656) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 954842291477479440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 698139315498287116) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390102) (lf 1098986070345678856) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118759605059732) (lf 94569275613228) (lf 118759605059732) (lf 118759605059732)) (node (lf 1466539) (lf 864785697729937452) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1130538756333289492) (lf 6510321741) (lf 6510321741)) (node (lf 70927023611969) (lf 8560262104693537964044) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1071939183277096982) (lf 1006706695)) (node (lf 128104447385737) (lf 954870336271843392) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 9371810776238875213870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3359067) (lf 936849886153408568) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 810740301567524880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 1135030259721961544) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 1130538761970434152) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465157) (lf 783705503086960656) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 9372080975723843518480) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 1130531059214909452) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 1062924287440945160) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414155484147122316) (lf 117660831776854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 963870387090407478) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130533258909286422) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 747675612059320334) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 8707800041680603316260) (lf 11208417415)) (node (lf 11745452171) (lf 123156241842248) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 9371810779537410097204) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 138004548583532) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 3228009) (lf 1062968272469459032) (lf 96216999387275)) (node (lf 16308936883) (lf 9371720687753653223440) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 85221278965768) (lf 14430150867) (lf 14430150867)) (node (lf 15973810384) (lf 882782501905465352) (lf 15973810384) (lf 15973810384))) (node (node (lf 14295408773) (lf 963849490866397200) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 7084360458003596869660) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 107762542559246) (lf 123709622509781) (lf 123709622509781)) (node (lf 135255501242552) (lf 7674584201973245181964) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1368227) (lf 94562832375852) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 1144037461929738336) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 1071946881670430756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 7969930266636251168782) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 972858891963138068) (lf 1204359)) (node (lf 1368103) (lf 1135002771931029550) (lf 1368103) (lf 1368103)) (node (lf 8657575993) (lf 9371810775139363586092) (lf 8657575993) (lf 8657575993)) (node (lf 1892547) (lf 101165472088112) (lf 1892547) (lf 1892547))) (node (node (lf 9814001136676590682123) (lf 3375437) (lf 107764488011824) (lf 9814001136676590682123)) (node (lf 130303739076749) (lf 1144030866671910996) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1130538759688732742) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3342711) (lf 1062958372301406278) (lf 44531361882121)) (node (lf 93091568025196665124454420) (lf 7527091316375616405520) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 1044920334828765192) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 891787497708060680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 878307490923020316) (lf 10134659209) (lf 10134659209)) (node (lf 417835) (lf 1008892084880998428) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 107762542608404) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 891820487754694668) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 1044942875756658710) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 954863182198366262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 8264952088618760306734) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 135250333057072) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 3473749) (lf 1108004263508508720) (lf 86321394720907)) (node (lf 34637770711055) (lf 6420169578360718196752) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747527) (lf 8265096213702441074752) (lf 7449747527) (lf 7449747527)) (node (lf 15906480301) (lf 1130533263338471512) (lf 15906480301) (lf 15906480301))) (node (node (lf 114358941237384) (lf 3506559) (lf 9076897092324469669996) (lf 114358941237384)) (node (lf 65424767508503) (lf 1143993478645612560) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419557713788998) (lf 747682759690207244) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880279) (lf 7969885227341442498568) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286299) (lf 98967322124340) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1008900885806055468) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 137998776008726) (lf 8389369941) (lf 8389369941)) (node (lf 1729453183866765376) (lf 9003056020057410568204) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 828752499980042276) (lf 2617368583)) (node (lf 1044928033423917192) (lf 1008911876090232867) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 126457193447558) (lf 8265105211006091182126) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798663) (lf 138001058365496) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 1071957874974769208) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 918826692624613392) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223377) (lf 8265105227498765598796) (lf 6510223377) (lf 6510223377)) (node (lf 17114718383) (lf 1130537662727225452) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645553156114) (lf 810727102260609040) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 864783497901375516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1107970729880502284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896633) (lf 7305550241306580729868) (lf 16577896633) (lf 16577896633))) (node (node (lf 237585) (lf 138551552704636) (lf 237585) (lf 237585)) (node (lf 12953559213) (lf 954868685393788992) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1130538756467507222) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 78073915899918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3522875) (lf 936838891037130788) (lf 1122313)) (node (lf 26941055131685) (lf 139646433034307) (lf 26941055131685) (lf 26941055131685)) (node (lf 630859) (lf 8265096207105371308084) (lf 630859) (lf 630859)) (node (lf 197919140266084) (lf 135253084823670) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 783705509597364358) (lf 3539307) (lf 118760410185816) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 783705504831881232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 698139315229851656) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 8559919828922833928200) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 1134996725959720976) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 819740898920677404) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 1130512367651176462) (lf 15101272279) (lf 15101272279)) (node (lf 1007731) (lf 7305658327697637818380) (lf 1007731) (lf 1007731))) (node (node (lf 10773132750418740527108) (lf 954857684640227372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516151) (lf 783720897994670124) (lf 516151) (lf 516151)) (node (lf 123709958062288) (lf 1130504672680280102) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375389) (lf 9002983963562884136974) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 7674584206371291693076) (lf 90119)) (node (lf 95119098552453) (lf 1135001672419401772) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 936839992360697894) (lf 876647) (lf 876647))) (node (node (lf 1188989885118226438) (lf 3473729) (lf 828753599491670054) (lf 1188989885118226438)) (node (lf 59926672416805) (lf 1008918473160097859) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 1130517868967493702) (lf 1908967) (lf 1908967))) (node (node (lf 9346855575561) (lf 3162479) (lf 130855038091374) (lf 9346855575561)) (node (lf 29140480991253) (lf 9297942718657935556624) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262711230546) (lf 137997836484616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16309182643) (lf 7305550239107557474312) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832446984211) (lf 92369916755996) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 9297978754052024352796) (lf 12953526453) (lf 12953526453)) (node (lf 1843417) (lf 1130531059349127182) (lf 1843417) (lf 1843417)) (node (lf 2072701) (lf 107761535156236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3211559) (lf 7969732112650693017622) (lf 1597579)) (node (lf 100617059377319) (lf 98960878886964) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 8265060173910305767468) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 138001997414448) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3539277) (lf 114362363281456) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1135024766928781398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 954868679756546112) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 1062963871671484496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5435957257) (lf 3391869) (lf 9076861048134287851600) (lf 5435957257)) (node (lf 134702591025317) (lf 7527136352371890192400) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1098963530357309448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 828737106817253384) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139159) (lf 963856087936163868) (lf 14564139159) (lf 14564139159)) (node (lf 1548459) (lf 9298113862040845713436) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 936830094608564244) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 107761535811596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 92919941079177) (lf 1144014369366499382) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 8264961095818015064110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 138001864130616) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 3473751) (lf 936856486981271608) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 7822122127965194256400) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1504262754050588742) (lf 9371909865326282195008) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1957999) (lf 138003205849176) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298113855443775946768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 138001863770124) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 8560226073697495678984) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 105564391104576) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 918829992770109486) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 891797948437413910) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 6789068429939049660430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 7674737337554715590692) (lf 9597689991)) (node (lf 3154485291) (lf 1135012667535679552) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 138002669535312) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 3490145) (lf 1098987173883838534) (lf 3154255887)) (node (lf 1369121227842879504) (lf 6641602564839673528336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206733) (lf 9298167936022699835476) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 1108016360619688046) (lf 16040960209) (lf 16040960209))) (node (node (lf 14295408787) (lf 89619861930000) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 8559955859918876213260) (lf 16443580601) (lf 16443580601))) (node (node (lf 794689) (lf 783720897659125804) (lf 794689) (lf 794689)) (node (lf 16980091061) (lf 112161460944968) (lf 16980091061) (lf 16980091061)) (node (lf 70925010280529) (lf 891802896575283236) (lf 70925010280529) (lf 70925010280529)) (node (lf 3457291) (lf 972885281181728782) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 891820488291565588) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 878307492130979886) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130531060959739942) (lf 1892581) (lf 1892581))) (node (node (lf 11342520455) (lf 3260743) (lf 8707755006783841157158) (lf 11342520455)) (node (lf 90671650296583557193433100) (lf 963886874261880899) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249052440094493458444) (lf 7896071254737473241142) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638241449) (lf 1130531063107223622) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854089) (lf 3195253) (lf 8560226107782356140102) (lf 26939175854089)) (node (lf 64325255864357) (lf 7527082309176361648144) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 138001863737352) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329300533) (lf 882795696045195272) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044238822162438) (lf 878296495806578716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526441) (lf 7822284264148849655836) (lf 12953526441) (lf 12953526441)) (node (lf 1007699) (lf 1130538755930636302) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672121417788) (lf 1044912086343614476) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3326247) (lf 972859988790083606) (lf 1089541)) (node (lf 127005875314855) (lf 1008913530995081268) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 138003205521456) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3457359) (lf 134153572876336) (lf 24740957921293)) (node (lf 34637904994343) (lf 1135030264486920288) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 1144019866924679232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 1130537660848177232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 3506557) (lf 8707908156658962727000) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 9298023783451228373008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 85221279006728) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 1044942874817134600) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14564139145) (lf 1134992876326379548) (lf 14564139145) (lf 14564139145)) (node (lf 1564843) (lf 9372080982320913285148) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1071941933398343700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 9002902897670079692812) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8560262110191096102934) (lf 13221798021)) (node (lf 128104447402121) (lf 918839882200670272) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912811079) (lf 7896071250339426730030) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 1044936279022436408) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479126669) (lf 3227993) (lf 107764488601656) (lf 112710479126669)) (node (lf 855780147877691534) (lf 9371648630159615164432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262753647902734) (lf 1008918473160097864) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7449927727) (lf 1099005862830047336) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 774708755769425936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9371909838938003128336) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 972862741059141644) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 972852294893371400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990878240020267148) (lf 116559508168788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 1008905283852566580) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1044920335768289302) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 7674584203072756809742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 891802894763343908) (lf 10134610055)) (node (lf 11745468587) (lf 112155286896707) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 7896071253637961613364) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 127556503429224) (lf 16040911015) (lf 16040911015))) (node (node (lf 122891) (lf 3342691) (lf 1044949475913433168) (lf 122891)) (node (lf 3691421747) (lf 7822194185559232315408) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 9371954913417183887446) (lf 123159329734800) (lf 123159329734800)) (node (lf 15973843176) (lf 6051162634893771505672) (lf 15973843176) (lf 15973843176))) (node (node (lf 12147990677) (lf 918841536031588368) (lf 12147990677) (lf 12147990677)) (node (lf 171528109367348) (lf 6715398554930970476572) (lf 171528109367348) (lf 171528109367348)) (node (lf 1549287205854937160) (lf 137998239137806) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135256306679992) (lf 738667307924226060) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 303139) (lf 864785690951942188) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 1008922876038611028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976316444752) (lf 972867689868099620) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3260685) (lf 7674737325460087685134) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 7969885233938512265236) (lf 1335429)) (node (lf 8412490009117514285188) (lf 954858784151855150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 7896071249239915102252) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131))) (node (node (lf 11342585993) (lf 3408201) (lf 972868787567788070) (lf 11342585993)) (node (lf 95119232770189) (lf 1135023662652096579) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285802504204) (lf 1008906378532159542) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 3252619) (lf 972886379753832518) (lf 44533509398543)) (node (lf 93089501971846011145191444) (lf 9371756716550672252944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237829) (lf 1130517864806744072) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549875) (lf 747672313524437000) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 819740898585133084) (lf 14429642887) (lf 14429642887)) (node (lf 499763) (lf 9371810766343270563868) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 7305739392490930634764) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 828744803398647830) (lf 1409392645)) (node (lf 127005338427527) (lf 864791194952532022) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 130852286480432) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 1107994367903711280) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 1144052856904466556) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 1044953871208480856) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 3408255) (lf 1098997064925085784) (lf 936828446616682632)) (node (lf 1499191) (lf 963849490866438160) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1130484879725854732) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386390070) (lf 1107993269600436232) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 972878684649324680) (lf 107213927809068) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1466523) (lf 94569274867756) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 738675561106538518) (lf 8389402717) (lf 8389402717)) (node (lf 70926889394241) (lf 8707836057283482812428) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543577607) (lf 3473717) (lf 7674593222366639472676) (lf 1543577607)) (node (lf 128105521160329) (lf 963875884313002048) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 1008901980485648430) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 3391835) (lf 972878683172438072) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 819747500822282256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448785) (lf 1144037459110920264) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 138004279591016) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 783715955024183312) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 774711505353801756) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 1071931486695702536) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 188431) (lf 123156577935456) (lf 188431) (lf 188431)) (node (lf 8389107741) (lf 1008906383364194358) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1071941933532561430) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 107761669373966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 8781587017975575740452) (lf 13355901063)) (node (lf 15772016811) (lf 123151745351747) (lf 15772016811) (lf 15772016811)) (node (lf 12101460473106039095304) (lf 963869282075738164) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076870068535266164902) (lf 130855038312558) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 3260777) (lf 1071975471724216408) (lf 96216999387271)) (node (lf 12282388627) (lf 6641611572038928285712) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 129752774959212) (lf 16309199059) (lf 16309199059)) (node (lf 15839592656) (lf 7305541231908302716936) (lf 15839592656) (lf 15839592656))) (node (node (lf 14295670933) (lf 963877532305375248) (lf 14295670933) (lf 14295670933)) (node (lf 106115288719529) (lf 810733699665920028) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384981) (lf 107761669988366) (lf 14564384981) (lf 14564384981)) (node (lf 134155989614776) (lf 8560027917512914272268) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1400995) (lf 107213927022636) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 1144052855092527228) (lf 532543) (lf 532543)) (node (lf 1013431976714764496) (lf 1098968479434702884) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 936826796409225230) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 9076861015148939018260) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1144009971319816227) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8657575985) (lf 918828887084433452) (lf 8657575985) (lf 8657575985)) (node (lf 1892515) (lf 101163324604464) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3391821) (lf 891813885987192880) (lf 9597722763)) (node (lf 846771849111306380) (lf 1008923975214694486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 9298122883533751631926) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 972891879123910736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 3449251) (lf 1071965571556163654) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 7822239221555506102288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 1130531058946473992) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 936823494652854280) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416376981) (lf 85766739353628) (lf 12416376981) (lf 12416376981)) (node (lf 1007667) (lf 7822338307344378200092) (lf 1007667) (lf 1007667)) (node (lf 1827019) (lf 138001863835668) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 936856484028481548) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 1098986071285202966) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1008906378532118582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 9297969756748374245422) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 10402922544) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3539285) (lf 118755846455344) (lf 95117487743115)) (node (lf 61026049777679) (lf 6715317483540607893520) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 9298113881832055013440) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590605) (lf 1071975468972752984) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358941221000) (lf 3539327) (lf 1108015259296120940) (lf 114358941221000)) (node (lf 30239992635415) (lf 7822338300747308433424) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617969311018801217558) (lf 85221546786828) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577880247) (lf 8560181037701221892104) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 100066832859171) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 1135001675372658732) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130504671606538262) (lf 6241820701) (lf 6241820701)) (node (lf 1729453183732547648) (lf 1044912087954685964) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 891820489365307428) (lf 4764852231)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 108864805756998) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582794) (lf 3539291) (lf 1098979472739041336) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 954855489643642896) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 9298122895628379537484) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1108015261108060268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 864770297587589136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 92369446305820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 698139315632504846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798361) (lf 7969633027961332547596) (lf 16577798361) (lf 16577798361))) (node (node (lf 532509) (lf 139649252352126) (lf 532509) (lf 532509)) (node (lf 12953559197) (lf 963875884648546368) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 7305739393590442262542) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188959098322862084) (lf 3244349) (lf 8560262117887677497380) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 139651063988296) (lf 26941055131661) (lf 26941055131661)) (node (lf 614411) (lf 8265105214304626065460) (lf 614411) (lf 614411)) (node (lf 1621353597059760200) (lf 138005219672182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667176464522) (lf 3195245) (lf 127556503208040) (lf 95667176464522)) (node (lf 1482805) (lf 7527055287578597376016) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 8707493781512778776584) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 1134986279256612880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639145) (lf 7527091322972686172188) (lf 12416639145) (lf 12416639145)) (node (lf 1777879) (lf 936833944174329870) (lf 1777879) (lf 1777879)) (node (lf 2072827) (lf 7969741114352389636108) (lf 2072827) (lf 2072827))) (node (node (lf 10773348927599370608674) (lf 963864884029186092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 123709823844560) (lf 107763280863270) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391773) (lf 972855593428254734) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p37828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a461558102a503419c838805b20f64a4c44689210fb6021a3ded0672522415c33081f120e2016c217905b010e1f943f1888111c2224c4a2882d25261154111822120f614bc19b82ab20b20acc83b92810f3e41f420d85eb0f794a66126838104814a46838906700b6021c3f288811126234c949907b25324a448125299a0ce41c429992978ae24a562f5907ca52710bc32e853108a94a4633481f506ae4a3e3488240a51b0bfc1b55275a4ea20ba945c339062247e49335289802200843238519088d4a1e470882ca50b167c25652838c5a1a02940c66b0eae1884371520b856608822b0c4372415157e2af859d0ac149fe03c91a6a4fb13d42ae527b8dfa191c31452798c8e14649065159886a45628cbc43700f2465a93bc34324cd49d644088fb0cf949ce01a80311ee949c632e853b08a949be92b805b11f20214936c8e10fc50d86338806d08bd0d7e1af83ad06c149ae01e812d248947f60f791fca4cf07c4933526983e2088490f8084a4cf19540308222a4cb10dc22c526383e2050c19c8223031e20ac48487f8866b01cc22e4331866a0e94198519180f24642930c1710ba6149a92fc54b08b12fde92f87b70f6a2fda92fcbf30f662fd292ec5990b26103c3d651db8e8a476a92dc1f3008e084a92cc92d106f242c41b483b911620ea92bc6530d01495613382c4a4a7192c10d52518a2a16ba927c40d06b1493644f892911554546162877b22a1492e8e6836ea493220447d420183de00e41468200a48f027c07c5245813e0372921c1f5048719cc12145ff872210aa2fec5ff0b2617f249fc93f10fb0e84445887ca4830d2449c8861923e218291fc4350c8e11242e985212285074e0de81d2a47b027c06d523b838206f406d523989ee1c2291bc923121d48d604f80faa46707dc138802ca4630cec111522f8812108a916c01f0c5148ae21a84450026121290dc035243548a6217806508a924464848910a44f0ea41dd829ea44b07d43378628a44707c41a1807f2443088c90fc1010fb54876033813aa43707bc233805904024866041881b9036248c3ee484d922e213290bc67f0442040447848499242212290ac88d12421f6a909c47308ca344a908c507241f24ac45dc91f1175483621a920b8086111a904c6290f061c0c2d75207809a111a902c3f50841480e490888ca40307bc1004f8b8232049c0928f8a8dff1e0c37f51ff8fda207237fc6ff0b5d47f618686310076080a8fdc1f100c20ce411091f986d647de412892110d11cb6396879881c711f42da848e81bf037c00980e28eab1e042ef87550f591cae395871d0c51162e1ea86a30f1d125e2ee91f0892312442c58496a3eb16cc2b685eea3e71dfc2e887210f3947c63c0840b0f5d47be3e9880c8f3717543cd51ed8efe1e643cd86fd0c8218a2216c1f3008219241938251043110ae21683a3085547ae02684428f8f1f743e2c00f0f8e1f128f4c69d0909118603b8460a3cf1e0439d87ad0b3a1c228f2c93311c5118621b85570ce211828f1c63d088147860fa834d049a09028efc6310401208e21b8822a3bb0e043ba51db881e1eaa28ec54b08bd144e289851d0b5d47663348240a3af193c34151d585f20f028e9c5cf096547463948772a39f46fc43551c7862241e23e5c7cb11a215ba004c0090002471c1b551cd91ee472e484886ea37b10dc8de51c9886a07cc027802ca38f057c6c6886aa387470c34051c584de0a7a6c6c9230fe5241e49089069b1736346c585aea38746fc47951c18c96013c22251bf9246206a8dec54d08b546ee33391b49047153422f47d18fa2208a054c1c1015146e648488d0a36f10dc22d51b5886e11728d9c67505a1469e21b91a6a3630c8432487010e5d46be1d382d4a35b008c0cd51ab899245563ea880e915f455445751a9915224928d3c67508b946963398240a34707d412151458b9a45128d0c3e903a105ee24180a882d705ec0b5802c82eb059c0ba802ca33f09bc16a41d18ba607428cec16d0059466e21b8460a33310dc8cbc67508c1463e0de918ea32b07d433a8242a31b0f7c21447ed922e1fb2480c1bd231922a649a88a88feb24243fa485b922e24023ecc7d910b5464e3bf879aa32319d412048c1926a23023eac7d5115d20ce4948832919323a446447d38fa623128c3c1bd230d463e2eb918d87be074a8c5c3dd22ed451e2eb9146a30f17648c347ab8f021eaa8c4c1c101f5461e1f681d2a30b215448f892aa30709bc1685181926624928bfc3dd084545f61c78422a2f70e148a442d9876a0b628bcc1f703f20f028bbc26f054945d60338099002603ea8afc3f322bd1ffe49487fea2e7458c2105171840a0f8c14f48539252214a8b7c439087616ba8b6c4f30a8145ae21b866d22d301dc22e516785e2459613783e30781458e4938884a2c30f940b79142a2bf0bbc1a4515d86fa06e28adc177037545663238446a2af2064080c921104903fe07f801b020123ae49f842111131f6444448478fb2211a3e1c7c311d618328a8d1510f494556485893aa2a7023c0ca81b8a2a324ec421c90b108520f649a883ca29f051c016514d89ea149a493c929124d202649a8808a29724f4408c8e9102124ce49a893287070e0c8a4c3db0845451e0de80d7228b0fa40e947d78fae20120e8c1bd02e207428a1c1bd03a1450634f83bb0b5d) (ReplayFast.packedGroup 6 0x41c4830907308d63c4c82d8deb02f6415c032824120f60cec9548825124221a483e841b06d9090682d9073010e41c4830863d086a11ac7898043088a111c82c8deb02f6415c95090250b9e1d640ce905920b641f420d907920e2401c2938331062216742fa842b0bd631c20bdc4350c7a010c223844503ea093c11f8241013205ec94f87710e3218a436b86ab0de54a7e1ab81b48fe7419c839875f0eca1fcc94f8f12a5a32094490886906d94a7e8399061238f18f42c2920c8fe741e483e907b20b641cc02d929f20c218f443990070622416420d836f10d621bc49189090fe620ac3f092a900fe415c087811b03ea3f3c8e38f74a59f1fdc17352bb82060aac17352b58046040a424c1f110914a86032833914e64a4e412892110d24aba439c63d10e5471e21a8049013e111c01685010a3205048e3815e922720bc38a8881122531de2ee85fa90e7146c90347f9926a21cc1d046058ff224243f04087a0e6021c029860500f201dc036807320ae40947898fcf03e231dc3b587610ece41c483d90790686197c29a86fb0e72246448e8909110220ac3f087fb044a063c00180e7010131de03b806d00f2415c789905b00a601cc7e79025067231dc82c44598cce116263bc1f1021e0ac4044921f043d1816043805320e6419c63b860500d201ac81290570cc21dac3b0876720e241ec83c853325261bec1a192ba919b102c2144605a0e6021c63b90671e261dac3b0907120fa41ec1aa8531111a24844668604a53707c494d5215824a022263bcc7700d240940339214a44314cc9104c779e26419c0298c7700ea01bc82b8fcf03e2198408680890fc6238441680f3044148862179220a52f409490ac1d71f9d31de8128f1320b6419c63b81b920b6014c94f921520ae021490f8a72a42b01c490a4c77a04a008463b9071252e4a8483c875920f60cf495a52a18a664a842b792cd91a224243f08088a52f18f48304c7780a64094217929f18ee0202910c661244229ca63bc7e51102224c938875f20f529ce19c91e0810f021c08290590226047c7e792351ee9021e83991bb010d246e0fa91908a5b1d2c1af4087810e3c4c839906714e6095c3b587610ece41c483d90790a621bec29681a3204914b632e842f00c649c444888e112361ce419b834320ae07d48ec45298a5216542964a73a0ce31dc0d2819d20e229cc82b92cd252e41ea966c065259714c49189292a52f401c838905b0eb241f42fe9079066217ac1888c7894e70694838842f03ea093c3348241047e0d5c0c8819920f61974298923108aa017c7e78b3714e6024407a802ca463223449088cd252d31de81290672596415c82d83390cc2018c2178c7720e214cc9188454a59719a412781f5048240948338c772592409463b90710a66416c82c8419085632a2964c74b0abd05ee21a863d088a111c0b3802d04ea030407a817a98ef416c3af87650afe06ac83d90790662401c29d831118ed4b1e21a8446a443488422a52c58ba6073a961cac3164a0f7c0e6484984420ba43fbc84910491c4e49087f6810f1c4c04352c18672088a39bc4350e6d4aee44892bb0e714aa60f892a8a54b0cec19c92a520f54afe34986a6a567050c0c752b18cce208a947c61d0c3e00b2943c2ab01f94a06217834324e248c68f09221a50e224290ac10d1f9d21c621b86390e6f012425584448a3b10dc332851c8e27049482c4087a0e6021c38946058bd615c2043c6050c061804918907510e241ec39b905700b2485482d876b250241f421b8667010e1f94440891d08be14bc9598734a42b016419d92208e6f19a495f887120f61cdc8388355242a022239bc05b0cd207d4438907b246241d43018601253e020c83e87370fc921c6044923120ea21c482b805925624162438c76120b602243f188e110e241f433281f5251d4a8e39d8628a463181430186010c6641e483087650eb21d9c21a907120f6416c83e80890fca1f8c44088e111262474416884f06aa419c951905700b248c2951c66908be14bc39c8337254646521aac05b25250d461a8835507814ac630286010fc62384416822105664ac295fd1b520cd4ad632e92b4a57b220448e48ed924623b430652bb91c2246a95cc1f504814ade4908914a56b016c217853308aa2234447892112121f6c3fc80810006063a389d07323761c4a950c50125414a8e15592a320b14aae0f880592553197c9184089810e00040445299869e0902389c71320e6419c02d929920ae07c433080870fc6238441682210dca4aa483b5299a0e607d433492ab2532416a955c66903ea419c02d80870fc62384438907d251f4a3c19b92ab06d91cde440891d25661cdc19b928ea5671e84958c6e520ed4abe20c836ca55b41f4955c41b20b1481e21a92068e2741cc8dd8712a5530acc82c52a78aaa16ba952c55720494a862829061240e401a3dec27707811c4e83a907320ce1c4c3de51e183e21984111490f8cd24782389c05b253e020c3f2888111261f74491890f085e4a8482b86690ebe41ec938902523c2416c3b2907d20f21bec3c487130622068480352a388360ba2950c05b253e020c3f188e1105a1f944408893085e07c4330875f20f649c411190250676069c82d529f805e00cc80390610a3610d431e8446a53b07c419c9221a442021a94dc2b104411ef63de87612501)) (q (ReplayFast.packedGroup 6 0x86e0f9821a843307cc10c421583e6085210bc1f3042d08ee0fa823a888710d42214449886a112234fc7850d3d1e663bf87988f2f1dfc3cb47958efe1e5217ec1f905f913fe21d84fe842707cc10947558efe1e72222c4350889110621a84408dff01d48d2460380ea243a2aac40f0ea9117603c919488b710d48e04453894a1112223c3b5075e0d6a1b0c22701fd021e27a8558801305ec043800920ce111c032905706c20694838846920c2010c21a81f500be3f3c034845b012e114c0c98199005a03d411d445b88b64162229c45317d1116e0bd83610346416c20c80870012419c0d2907108d20674223805f1f9e01a491a9222801305ec1b08069234e05ec1b080090346416a004c60320ae10dc0bd836100d2116c952906106c205ec0ce9007086e01a422d819308ba183c30f855500861584222802d09060022301d057086e05ec1b0806908b64a94043852f08c241ec32a92a9105e220447d86fe8553092c41242a385460e9c1544361a04a180c1b0817b00d6018c8d390668c0741f41b0d02520ae05ec030844700da0d841a1907b0ce246d21b0c061088e3dd4838836102f601b4043865524ce20bc44088fb123a46d404386710c0641ea7bac17b00c2111c043865520f241ec1a18f7486c310dc1b0817a9eeb3dd493a926686c314bc29a836120f541f60bd907d088d473620d836d239a1a1290bc06d22cf19b48da507d80da469a83cc4370a960d8239bc6430e6d41d62069166900b20141d088e910f53dd60bd80870c5e41e493c90609bd701ac125919090df2204417444782f6111c437907120ce06748128533010e11a4329842f24621152468c5950ab121be22381ab02f5111e833886f088e401c6f5907b0eba41f483c8505010e11a4329868311ee242446885eb0ae537ae043846925951fee37d853b06861fea437c86f20e12f360f882b3242d21be0bd81af088d19ee317867a888f419c925808720b641c4234900710de111c83c833106222f32437c17b010e416c8388469200e025c223907906624ac4188850511ee2c34484886f11a20dbc0f58572888f05ec043865320e211a48308043086a191c22385011bd61cdc83a9295250537ae83890071bd63dd496281c520fa17f42f58b9ca52b021c23488f71212234494a8572a497416c803924b02f51fee0c78739257a1fea925d06124f241e4188808720b605ec833906124f241e4317865320b241f420d924b0cf9497e00980fca34b07d41ab91a4a4a310ac5ec5223a00e37ac7ba81c5023e4b0a8c8c1f5253137b637d87391232242447b867c917319c492f46ff923a180e39c86030cf9144e49488b888bf10bc22f40099bda37ac28080090622144c83c414d8dfe16bc0a684fea2d3147c928422383e2088a83bc1f10caa4b02789c1070105090e03a81f506ae090a0bdd0591e2605ec0438475242a021c23a87e5110223ec83b86010d0941de3418086922b015c8398605256520960fa91908fc7242443792ae88bf14cc22a417b9e26021c838916902f610dc3f187630ed24b5483d90790ca218bc37d867d11e22484412891525b641dc22f852f0a9a1ce481283370686246c82b50778cea19b482b9077241707c490547e3a0e215fc0bd90710fc6401c9118437252e01dc22f5223810e19e49115297a0b610dc0438679204a418496c845f244719b437a47e382f610dc8388f130b0a068481280570fc64a5c017807320c2117c30784468fc710dc092807f0fc6238441692db08be1934338867520f6488c82b52db810e01e4039905724923f3a96cc08700f24a2482b928b20f14b5602c92d503ea415a96bc53d118b1644462891f11b14b5602c805720ae40948c8c34d2321492632a929a82f741c4789906702f640940438f1320ce11b43299169249206843f29007110200cc09288fb24de2b6c941862b027e41d439b906082f7016c043846d085e05ec938907b0eb641e4317925725a723e447087e324294ac63179256a53319cc94c5249810e11b490a5169810e19e41ca8262a0e700cc042488d8fca492433f4459a4921f920bdc08708da223449087db2429021e04390730cce10dc8b4817b00c21164839876120f6197c0f883430ece41e437d876b20e214d439c8919121220ac11152ada43e01fa950c7e305ce2384427529f80ee4ac28b4d169204905ee83980870cce10dc0bd9056a4c7018493151d98b9e149a54fc66711ff10dc47f4459810e41cc333843708b223fe036845c88b323fc82b905b010e3c4c54f8077204a0ce422c907b00b24aa4412892110d24ab41b64459953e007c0089073010e199c21b8ded1bd6418431e8447088a173c22c854f0aa61cf42d784810c511166043843708b241ca54fc087237641ca47fd073010e1fce3338225886e05ee03c845c810f41cc833817b00a6021c789806900d6019c81290571f9e07c433087f320b61dac3b0876720e241ec83c853306861bec39c8919121220ac11282b120b11fce0438f130fe64162043c17b00220084833808720e611ac83890610c7a161422347f382f601ac82b8069204a4a848334241924623fa0bdd067010e41cc0bd876b0ec241c483e907b08d614c4789825703460e04812855f0bfa17ac64e8a9f0686476482b417ba0ce1fcc839905b20b205ec334866520ae41ec032833b25264aa20bdd059010e) (q (ReplayFast.packedGroup 6 0x19c8b391bb0de10aa62a881052186400497d905300d24a1c89381331f8200e41429293223646ec89c88d910322074080884d228a0bac84c841905514a4e8008551250e449c0998fc10136430c142803922064bec829810522624a4c89c9223090e02e43f88821260e07f2949c63111b211a48df88f324ad4a1e97d9053200201a425f84c125ca446a154c2a921b1416e2ce85f68aa34bd489892930aa2446c82d930322724214861928708c6449c881819d0c7a4b1c80f84531f820a8c82c8285023e4b9e0e28abaa50f44c494985512236416c9819139210a01a486192e70c0218ac31b9103227a4c248ef91e9258e407c84c85010076019497f81fd1032207c08087f52536058480081c5250e027c7e052ff850a3f042299127097e48d480052e7a60644e484292e7210a430c17f819d0346407c86c803b08324bfc10152e7a5ce440a983c19d03464c1a973d0c30c7a4c24586812b023e4b9c893530980d24b1412b819d260f4364186901ea607421432984690c62068c86c868111e646fc8fe9306a0b7154488d929322624c0c89c905b0346436282dd05b260f067480f505b80820d9423490c302a2440c32592c70832416c89384531f8241640e2811f15854c160348098a6070104949806904aa02622a8d2f5252644c40348551254f46ec89c4551a18601a40d190d9083202649818ee31dbe19e412d91030c96116c96385cf20b6449c24c91c10aa24a9a82dc46f0256416a981c069234d4c0618691fd25ff473c1b752fd80ba0ac432a8848a527414c94992fb83ae400297cc4a5224d4bae89391030c7a114a949d29325d63f0297bd1b522354bae0339234a527414c86192eb20024bdc97c8251048e095486c9099227241de030907706724a4a97cd2f325ee02ac8619085054600e4142910325f20e5486c52f98086421486192f923be44f420c830f06de473c0fe52f986ca421480f8143061a2b9c0fe8331103e191c3fa92c70a02057a97bc06701324bd60219102a5e7047c86152f18cd218fc977d2b9047e086483a8216a5db192c10c52eb83ae414a974c3af0549223e32582168f97117c29987cb111d470e31891c2a5cf114c7e052e5a2ce44ea971ca9f22354b864399102a5bf12fc89352dd80da026296dc4bf22354b668df92d591e619f2961d2790356069496152cb8fea207a962c04301312f561b2835f06722f52961d053203e4a2c89e52c182de0f942eb9142a57b18c434052b18fba1f6c8df8101040648041108223079a0c1c13383fb0fce12de42f8348896312c42cb84b6a50f19840328101250e0882952c6bd0de140a616690278cde468a49ac2cd1269408e81385332051117e031845e86f30de4211429985321a6c8115299852a4a5e41b87e8a52b0bc419552818ce608fa93dc2770c5149c62908448a047028413c46858d0a408a937c59d0a4949a620783c0a4cf172c3ca525380c241da925c5c70a49492634b88e0a47323e434152318a364b1a911c043244318f4222506b8caa198483551eb8202087a840c3df228540a629d9080a04f409c2989028a3d3093c0358098a3c71614963506d8bae073a342c5330a6a41b2341c6850c021a0a8f0c143006e026c3e251df8a4245628e0c06d236d46f60368920a34b13645715195890602a26f4cde71bd216ba8bfc1d720451f363e6882ca2bf0e9c8a1514580ba49228a0c655044141f6336919aa0f71ddc37e8774a0e3190c22250678e1218a2830c0bd0059416e2158b249fa317340e74bcd897e12f47e84a738b3a149a49ac66f047d24a6831846320bd248e316867c801f1fd400749218cce466a076c0ed0f8905368b7814c923f0164934491988da49ba48bc6551799242e32a86829213019491048fd8f0a4502229c43508a523be23492b091d3015492448e780b24a6a470c43524f5237e032928091bb10bc93848db80ca29ca46cc1ef23bd162e3bc858a8e5b1dfc39640e389aa038a3c8c7790f2107fe0f781fe83fb07bc0fe420383de080a445c36722bd087e0f8821e88ab10bc22a422183e208823d3c77b0f4d1e8e3bd87a28f1b1de43c6478f8ef21e3a3d2c77b0f49219e44588669027222c40948079116201a43cc8e910f10276474809c916323a447348a591d222c2440c8e911491f3e44087ce8fcb22043f247cd91c21f32448c8e111211fc647087f08f93242c3e448a39216228a44dc90b1135226648f889890ab247c42a4877925221da3f3c9290fcd227e494889e90f724d443d485d926a217246bc90912310f6648b83d8916b245c45a4817922e205a3f5c9230fd51f0649087c08d2b23f434a460d91de18322c8c8df0b21235646c859090ff236c2c8487b91aa164243cc8dd0b2121de46b859087b321fc1ec43a190f60e8243ac87707411fa643c83a08fcf21d41d0409d8fd202723e4c7e70139003e3e4800e8f831f0400747cd8f9a003a3e7c7cf001d41660de92c4a0af19b4932502580ca47821aac46b06a90cd621b8334a00f07cc9294fcf8f0648e2100c63504013dd621c91e88f371dfc3cd4be9886a47aa487c40922fd23ee03b91bc905f10d48f1482380ee208a3d7c1bd2289053e0df814e8e131e0c384427983ee09e23d4c7810f511eb63c087ac8f3b1e043d7423f83ea08fa11ec1f50479121621c8484839b06f40e641cf837a073a0eac1bd03a9) (ReplayFast.packedGroup 6 0x146c411913d006a407c829831502864b0e96582029737049c89340018002056c7a98b9b20020154961810d01054b0e5cd900122764ca489c864f24da23e433f91030c56114c9614b9b9736446c039923522764ca489c815b1ea6041404491d7a4da23e48eb5321824a430a98bc2bf2281000698b8b9b2236056c7a99103006a42143258453224e44ec2609001013e01cc07e82ab000244ec99491d7227100060009329227223c40809141234e426298bd13b265244e40ad8f53220600d48428033203e00bc3278105262e44f4317867f11f249b404453178c961484194844901a2086a5cdd13b1736131425e9001025e449a5cdd32122762e6c0ad8f53262e449c9a1815b1ea6016c9949139262e449c9a680850fba46fc88184a5247a491413d83e911b2450c84285d30c9611229a6d34d23be440a9a6c15b1ea64ca489c934ba27a18bc48c5343806a421488193398c96114a477c521226223bc89e532982b63d4c861812526514cbe31e8452a6534cbc861913b02b63d4c7718edf2672446c02d934325c611ac7e09131220600c4439901f26921f743ed91bf0202482c84c8071268a4214142930d03fa18dc1869328a693056c7a98fc1268f00c403f5343a2764ce488d865902b63d4c02d90c3220618f49a19099056612f41109127105a49b4229808300623f029a1d10322764ce488d815b1ea6016c9978ee31dbe01c49a29343097a449a9a2c04f25e14d0e31e84531f82430c0ad8f53210a00d404187dd237e0a8c142930d03fa2edc31b824d227a4364186901f268301348ef44538092114a99fc5bb09e64cf6249933b914621fa970c15b1ea611c49709130a6734c8c9975337a10a4bc612492f0a417196c905532fa65e400299ac15b1ea600bc01a8033210a407c999c2530c7e0c9410c532f82b63d4c861810f22764ccc7e0932f005e00d401990852206407c31f887322624cd43ed808908e2114c893533582b63d4c0809335098a42643f9911aa66b196c473532b861e4caa999c15b1ea600c4997533182b601fc7a9532f82b63d4c861810f00aa44ec262911b237601e403f90990fb6196c08088e6a65b01dc8dd532b8c6e080a994d13d0ece4362993c4810d3d4c96178835ca647199c19a51cfa39e0daa965d2cb02bd4b8e97193218092440a98fc15b1ea6119c2389103223644c4024863d258e01e498f4bd3843a4364829835f06722f4a98fc57712414c7631b9314a637196c02c8111057e4c66041921f04414c5e25e913aa62b1d9c89e531380ea4bc2983c76b22614bae33a823ea5c7056c7a9846725d54b0e260912697371314800436988ca19fa0adc15b06d206bc86c436997364264961913906d219849714369a60e0da2986c039050a4802983c15b0c564c1c842863726194c1e961913921862e6c84c815b008209540d2821920a60bfc19c9311260e20aa1b4d2c32272430c5cd90992626414c19c9311104e20ac8df91cb262a421402082550c7e086417f8369227d4c56961913902b6440c93c8873227a407c188803b04054c4e0d2815aa623018419c8222a61f15348e0530da20649e489e52c3973642640ad92c322054a9e28591c7917623525cdcb9b254e407a5cdcb9b048e42148e391390c6201ac8fe91bf11e64c2433e865325ed4c26326867c97372e6c0ad81ab203e4c34984860f0b0a4834881530d86220c3489e908500824c2e3248218a61301ac95c823f081a430c5cd836502b606941ae83a50832108c5e551c782b6471c8815307a27e472c1b4c41b06d12e6e0ad8b9b24f2440a97fd1cb218610641b74b9b86ca2e6c19892a78356056a5cdc15b0b0a440c325920c8aa30bc4206835c8553164c2ae415b9736056c03682a9210a01042a882190c1e46d22a8d0c302b601b497f8b9b0552421402092a70aa246d433a866d213244ec37882b302662f14981860f042d4c0e1f19176a5ff2a7c0ad52fb81a212c2953c15b00da4a9c0ad806d17360aa48428041086e1544898846f2206449c32592c70266086410b817707c6470415284f5076a48cc97ac193029d2e6e15490850aa2041489890c3048e094412a909921b244e45cd846f224e04c4800928788324bf25cdd0c302b601b42a882a9210a095489c824721321a0c4788101228a400409891670de1056e2a88b9b012e056a5cdd11b0aa204b409992df2001056e94382a9210a01045cd821907c6056a5cdc2a9210a272e325910282b74a1c8bb82a51f8244c488d8b9b227211a432982a9210a01042a881052186084497d909925ea272c8008067026248cc893815b22054bee1d783b500d608ec11f837306ba18740c89232a5eb0ac45e24b9ba2360aa4842855122622e6c2319103224e13ac22d4b9b855242149438255008218fc10c83e30aa2430c97a9001025a0a941d7917b1736436420c8bd897373f0494383e322360aa48429131064a068c80f81cd20a6157c0e2853317354bd676f8ee3055242149729099250e0954020863f04320f8c2a890c305624b6c893813322ee2f12972c255008201ac97852938c7e085a943c551012e0aa484280410426085c31f8649071a1dca0adc683028217a447988f111ea363490188b508be13948298487028e112480f8501038a00dc0ad42a9a26215441548131224e04b40fd82a321863f0414292872236118c04b8bb6a50f)))) (q (q (ReplayFast.packedGroup 6 0x446c2368919227124d60399166923300040ad8f5308ce4d4a193c00102b63d4c49a832722ce446c236846726a644e2193c93500020c9c8b3911a864f24641c68327227218fc97049cb810a1f6c901845f260d24660ad8919064e44e40dd91030c7e013c8f14919864e44e4000893502b63d4c15b851f21320164025933317a6051c48c87db23be021248cc14700020adc28f90990cc2056c7a980590202480c8128455066e14bc0cd432792320c9c80f804b064a4be2193c91902b63d4c01989cb064e4d2a4e5c9cb25c34ca410c491980020adc28f90990cc224d40ad8f5300b22f4c48c901f0066021448f87db05560404901902508aa0cdc29791ad02060ada48cc935056e056c7a99337028e44f4317891923bf00c48818fc1013e472249ac2b700de01cc88d815b1ea624d489c846d17a6000428f909923be449c970801125f3272c10c52e182b63d4c236866100b20c94193901f227a00cc317808524da23e41b451df82b63d4c15b8073223624d489c846d0002147c84c866100de414c02c9001105a40948ef80890fb6480c0c68454a4631f5443f51df80020adc28f909900e6446c330815b1ea6016449a913908da400441682210556041407f500182b63d4c93680850062440c99c8fc097a7000415b851f17a6426249ac001056e147c84c8073223601bc82980110c7e086417f893521b23b8e46d833923f124d6008863f071a086228fc07112690ba61ef8422856f0adc88142bd83061f1215bc2e91dc642640ad8f5320020154770851f1f82477c89888730a3644e49189085006a0adc9aa808308e64be45f442b78c6200d432a80550fba1f6c8df810111b2080c474914104460bbc1e682b7057a4b7e3fc8831052548c6174804d23be44c43259230a3bf147c7e082e92002056c7a992df22724cbc893811125c2477a96fc15b1ea6400423a810d23bf4cc4771909902b63d4c80087db0202477c89c88e92185477e3f091b90a3e3f04174804d20020004331863d265e449c97084bf22364b1c28092650a5e15ba28fc2e9009a3b8c84c900102b63d4c28f91390caa477c89e862f25be44c423a888ca5bf147c89c82e9009a477c89e8ee3213219540ad8f532002146c963864b210a4d6c41392dea6b7056c7a98031237e4cac0d690d8a5bf239c861451f85d218f400080ab009a4b1c222851f26b618f4174804d088a4d7488d900109324b7a9aec63d05d221cc0008663009a4b1c28a935d0b3e46ec93280770ab94d76174863d009a4b1c28f8445000202ac9adc6e909654d66023821681db1f6c08087dd03e24c4419c81430c1203b410f5315861a07f2174c2e9224e407c00086e926b10ba680f815b1ea64c5486c803320020154088807f0fbe21348618ee32132400415882e9083644fa98ad01f262a4d6689c9359218548ae325922aa6b33b8c84c815b1ea600cc8008055021e4ab48a25357a4da01fa9a9c6e9224d4c560ad8f5326a64214019900100aa430c087935126294d4e9a990c2a6ab056c0868f52a6a74004771909902b63d4c08782530c7e00cc02a807f0fba1f6c080929b0c12198488d876b22624d4c0a1932d20a54d4e6c6815b1ea600cc771909903e2400402a87c501363f04023821905fe0c9c0af850522794d4631b831500fe206c101534f802208629a6c3c10e031c0417e47e38fc61f829a1c64b009e4bba112c0010cde056c1128f52a66f012c324832904314b5e27992d6a5ef230c29e52db8092110a771c15b1ea64004861810f1dc64b6c97b934ca663056c0448f52a63f18c498653178c96013c22452f780f2000433791b4a5b71a4489c4ee382b63d4c80090c3021e000497b91390dd2449c89f92db1dc6421498b8fc1054604e41428ad0a62f000498b90d90cde4b6c11f82ab266a056c7a9810f00aa4c7c04187df109a107c1744ee39dc63b7c9a29102a62f056c7a9810f00aa106c98b92db80f24b6a98bc15b1ea600043378ee31dbe08fc15582e9109e49b4998802f006a4cda97bc15b1ea6043c000866f00aa4d3c97b931721094bde99480010cde08fc155815b1ea64d0c97b534f82b63d4c03c934da23611b47898088a68711b432980890fbe49b442688f905ce19fc13d862b042d4ca60279102a62f44ec97b52f39e26020a91cc84d05cd44ee329846d006a18c428b422588da089488d4f13a4da48e2446c88d104b00c402a8f12800344ec00044a1848a2092000c4a100023f040ad8f5325970464044454d8a9a46628ebc0310232020a89dc4a122764ca48eb9138a457013c96345498062193c08e8517911a020a250d329227248ac82984a1210a18c428b44a182b63d4c915905300ae00047e09329227211cc893846d223611d4898910325e600c47718edf08b61264250854700fe46dc3ed81010a9148ae994913902b63d4c236911b08ea23ec898451780023f040ad8f5325e600c402b807f02b63d4c9949139220611d4898846d223611cc89380011f8200c47718edf0fba1f6c8df81010406152496585170a8e12648da860f0c3248aa28bc4a10a2e11045f48647203e0c5489e4549a65244e489d807900e61522965c15b1ea64ca489c846d236e446a2a4d099262e40022a3c5490a8e16ba000d3292272056c7a9800108e611b423a9127223644c48818049094a114c22d84430c56183c32390850a02) (ReplayFast.packedGroup 6 0x4dfe49288a909954dee36e841105a201c416a5379a6924de49bd81e307022c6a9bec3e926f94dee9a4937b26f20fa49bf537ba6924dec9c09378a70b13e40a75383900e22fa9c0d37d26ff077c1c08b7ca6fb173448c52ffa5fe2e2c0f38b9ca6f74dec1c08c96a6f7079c9bcc38119114dde52681e714f14dd61c98422a6e303349b85373868a075c1605371839a0a9414f816d26d94dbe14f936d8c8a08629b5c40b0bba109c3ae87aca6d30f74466536782de0cba9b2c3dd21854d8e27a855aa6c303348c3535f973a033459c535d89da17f29adc5cb22054d5623e84caa6a705dc197534b811e098a9a4c39308554cd62e593338d76464a998c92f116217ba98ec6bd01a20a92983c0f303b545568aa84caa5ff07840ef8caa927f1dec39982ef127d4be61f090c2a5c719c493252bd81e61dec36884cb115622cc3ea8877102624ec0ed85390f4d4ac623e88ae90b307ec14f47d787a21c440ab831b10b221543eb892b03921e4405592518d420a9290cc6d10f4946ae0c6844d2356076a89fd13f098d48568c2831a915f1e9445784caa29f0ed4150514988b6123c05582a2a27f22bc3d3513d8bba3fe284cc3870855231623e84f3118a4262898c7230f31446e45d8506a207176c2bd85f8a1b31c843cc493f927e1e9a861c4090851426622687330ad213cc29e50858b9a4202829c7330f45413e279933b0919407e1e685bb016a40060ab81c89ff316042e385f8908f211c4594fc1919224f27a9c67111fd3b86440892e93973fe40eb904e923f24b44518492923303340e949098a4e148c477c04d20e11f260e2901088ff101c1b8914886f7012c109437986f610aa1b0c227059d0d062e68900856f01dc8db4283880e0de2112c63f030f010410b415ba6560c3c8e7409d80aa043c03f400180020adc04e8225126a446c0ad8661213209344e5415b923e2464484914f00020adc49a911b06c2089404e80e502b63d4c77088ef20a6430c25089cb049a426404281ef085e1f743ed91bf0202480c900902508aa0a0c13e8341067e061c3f487c508fe1f224e5c2b702b63d4c1b08919229e247c48490c309423f0404f81fb013a000412c807124ad23be8618001056e24d488d89cb0fb60404477806f123e2464484914f06c2056c7a984a1064e3f0248fc91f203e242431b9103268244f24e5c9192001247e484914f00020adc49a911b06c2089404e815b1ea63b8448f908521b2093484c8661139644c49588084a263421486c8909263a08924e5c001056e24d488d809d044a421486c824d2132198448f914f06c2056c4e58f52a10b247c484914f06c2056c7a9830d010a4bfc3f0491f9212453c00082b7126a446c112815b1ea611ac898876b0eca44fc86c913d061a4cac40f91cb083a0dba484c001056e24d488d8361044a02740ad8f53210a094c86c90c31212407c48f92e308d63f04898811b26921f843b291cb227e44f420d831106dd247e112809d210a094c86c815b1ea6000415b89352236092484c8661229e0d8497c891f0fb60aac0809203242924264849102a42b409446d8455066e4854829490980020adc49a911b044a027412490990cc2094c86c914f06c2056c7a98873226211ac97c8909123e1f6c82982ab0202480c8128455066e485629792b4a29f000415b89352236089404e815b1ea600bc01a803300624cd48429103203e3f0486c81f3049210d4439809f25c64264898890920a644e6037914e91df0d8415b800105560b3484c87e38cc20882250d30d023648621b0c001056e056c7a9805b126a446a112c09d056e00040ad8f5322724af484288ef00ae016402d90532132446c25082cd044a117486c90c3066e0d8408287e3011123be477925122352e6e0a482fc91df4af4842913902b63d4c983802f0066440c80f864b173623bc9634b9ba272056c7a9846d257a421447c926d1735400680090c291df146c477500182b648547a94b9ba0022e6c044532984f60b8a990c07120514c1e89c815b1ea611b497c926d11f2056c9838f52a56b01bc95a819aa60f11b434152f982b63d4c9908082a57b027415b815b03f64af4038825ca43718c401a87dd0fb646fc08088d9040645041e6826724354af689c925122364af47e0815b1ea6016c23690c325c300d408d9219263d4af60ad8f5324a2446c02d81fb2272027415b8001013e097416680fd020a44ea92bc2cd02054946000866d066a0ada90dc65500b2450411182ef07f6478e16288430fd1449e32a92bc813b000415b8935013a446a5e9c08324da23e492b4327813e040a04ec919064e42145e99139218644fc04e8637227a1d9c86c841b24a102760008bd32272430c15b851f213219840ad8f5300b224641939085006a478c893812901061f6c0808221055a0abc9018455204a1f748df84b9085e07c40728ee12436080c986828305b60bbc43a83a117b2218404e842b0f820d940c38348a3c71ba400051df8bba1eb25e9c001056e147c84c8661064e421431891df224e2f4c19390850c6224640ad8f53006a000415b851f2132016433f90c311e623c48df810124020b748a051df856e0c9c84280010a3e42640ad8f5300b2049c89d4bd39232056c7a98327210a00d400082b70a3e426402c8adb010604bc3ee90c31f8246fc9864919856e00040ad8f53126a)) (q (ReplayFast.packedGroup 6 0x99c14953f988fa12529d5c6b9095931de9a487d727f231dc9d093aaa83711f464b541989e621ea9d5c5cd164a161ca0c83ed230e500c0e891930f3205442fe8ca7094e1c2c9d554198b0e17f465685cd0b0e4e3465784050ef6304426891031952139ca0c8ca5113a228c074847d0b82202445484c910fe14dc0ed541989a2139c65280b30d4617049da533f8dba503263bd34927f217340f1933f28324e8463b8b3ca8334cfc0f185cd0b0e4e342768b3ca82f1cc43d6533f83c61f5c9d08aeb276213443bd81e30b9a139c599910308fa2cdc99f8b3b0f661a8ca0ac5c128274e6c2c5541182e2149299fc3ed230e07448c980ab166a1a8499f540f844e111c168540d88221e72a05c5cd22c150260b79402a80f033c8c354058b9631daa01c3ed228550061f69401230d4eae2e5938d195e1dec27685f92756176c6545401894e1e6a9ffc6d105894ff606781cea7f34e849fc53fb9146203a9fcd3f91716078c56153f983ba077c59253f7881645ea9fac5cb23254fce339823ca7e302ac0e653ef89fa053a9b5c3e10b964dac3cc53ed807e02629f5c3e105054fa6204918ca7cf0f848c953d5880a1ccc9ea53e580e208ea9d3d3a712554f8e20287a4a7c3102c21353df82de07329eec645042d211e162884709954f6e204917aa7b30f0417693d784ce4b7a9eac18d0f4e452c0ed53d38ff220c41485373870e109a10ac645042921d63a287ac8fd30ff443a87e910c2210c9b9518587be0a0a18cd18506314f4627385c918ed4f3e0a881cca79b089c16853cb8c9219143aa518f819e463a9e4c6b90f354f1e2e883e121b14f1635185c10f214f0e1f69192a75f17042c5439b87da07421ccc3c7275e2214210839b07320a4c18d885510694ebe4198853275d4f061ce827d063148563889214a77f19243b9519d812e0e540dc81350376051c03780f523394ef636e91daa777025c1ca869104c54ee60a88508a76f142c45e88a3276b11f424953b38b0e17e29d8c5870bf94ebe149839d06354ea627685faa74f22ec28553918466493a9c5c6b70d5a18a29c4c091027d4e1e1fc87a2a6fb0f44388878c90b30814179832a8faf4d243eb8859149a4e2c1f491472342329465385bb26fa32ac9c3939103ca32b46348b250ef21c449c48919019a165c0e6816d02c62fa49d693a70aca15fc65484f327514e9e38883d10ef216ec0dc93a71952159c279850b116e22ec43d892b0f2212247d053ad87d203340e6816302da022c04b923326e14e9e1e88a4d149206040cb8199005a48cc64480a907fa0bbc07281db1016214c493831d0f2207ec35082a6a6fb4e2c8d08ca7228e0fa45268a4926fa17349c7914302a205bc63493a7195a4eb4654857d032e06e40478bd8a75b1c443bc8587275713cc5928ca50b7617f42fc84d10bba32bc074847d080a21ec2c8887f116e204c3ea850b03b614cc26453a98a164ea445b538ba5fe161c9c553a988fa21ea9c5cb8b03ba4e2c59253a580ee06e29cbc0c9272d4cd61f59334a743161c9ae539d840a0caa9cbc0bf00594e562cf84b290b321649a492ff0b0e078c0ef885915864d249c5d35d25fd4d7e32192c6992f21e4497485983c6077c3eb934907d221649be85cd22864ea40b7935f27162c6c17783670b0e325a9c5c1e326921f5c42c937d07d217344b3896b271606542c381b926f3023c56d535f8e164e5c9d08b3a992f4e9499a8b3a90b3451c1f481e303ce0fdc0ef937726be2ce40e99187039a46842cc85b119aa05440b7816d02c62fa46688779079631e43888b770f1a24944958809126620f442a937908320d9c5f58c97012e04d407293950ff20c741328858a72b0fa40de839d05da4e541e0840d081e315c66b82c10f4608740ed873103020d7a9cac3af246606541168358a6f30f2c3c6892b10aa485418f82ed05de07ec64b829f075e48cc0ca8359045a2faa5bbc41d10a3107c84e47d7a6920d949bc83fd0fae077c0f381e316ee4bfc9af8b3907d246848c381cd19a233540a8816f0ef20f2c63c82ef0e220c6c42887f9072a4e525bbc7d703c6077c9bc939d05de4ea41c68b76a7530fa49be85cd228605bc586539d871a4e728b1c42122c61e3a9cec7d703c6077c2c3939d26ba2b0c59d93a787d24cd29cec58706ca4e749ae93a595862c341f49147234217348a18b33166a05442dd92150f6617e42ee8b3ca7471694259539d8b0e4d749cbcac3161a46843888b348faf4de41fe836526920e541c68c6905de4e5c2c387d70e164e84656871127394e861f585cb0f314e7e23e878f27373b8424647d786ca0ff41ca838d18d20bbc9cb85870fae0fa49cd47d786ca0ff41ca838d18d20bbc9cb87d7266a32b23ebc36507fa0e541c68c6905de4e5c2c387d7273b329c8d0939b971607749ae8b24a73311f424647d787a21de417783fd271216f418d885110121fe413293990fae2e2a9ccc3fd26fa173459291031952063407481daa72f31a497f8cab270e0fa48d081e5195a329c592877907a24e24388831b10a21fe49cac26526e14e4e0bb8526a7230f8c97f8cab02de07940e680cd16494e3e2e6938aa71b17742fc538787d64bfc65585d912324e1a9c5c7af22860114061816300594e260a8815717160fa48a181cd0b9a0334655938783ca2c9290ac3d1242a1e329c0c6470889) (q (ReplayFast.packedGroup 6 0x185410d898b037a0ec4a2c898e83ef07dc1d483bb054a06fc1d881c128b64c64a2189f90c0e0b440fa802d086a512ca2b9445037a263c058895309da07845024607a88627a40e08103037e0704a3081f5005a10d43035463856a040c6995443a8c6510c6ab5319a8b607dc1d483bb054a16b40df83b10b36070425a8435005a07d4168945f28c227a4a3193191aad518e142828b1be55186a3082b505623852a30c5ad0b46166c2d48d670566362aa2fc1c10205516e0fb83a907760a942d681bf0762166c0e08e351a7e38dc6f0945b051a12d421a802d03ea0b446fd89e9057e51760818d6a83ef16b40df859b038207dc71a8d3f289e3784a2d84b5086a00b40fa861f1bf646d41008e2510321984032810104420aac08180f31ad5516e0df81c11c4210d401686170889513e0df81c123923882a24cdff056235d298ccd3d1a6634ec158828713d1262e0df81c1131507dea2781bf038207dc143828b289127ee0e0810323120aac082931893ef487c041498b842e07cc30a802c83ef0ea41dd82a513ee513c0fb859b0b5a12d44c589f928ae06fc0de83b1038251544fd81f3005a18544c789b7043651661c181df13e127ee0df81c128b200b44fd89b6a8b326d44fdc6e904b927e60df81c113f227ec01654579cca122c6a25455a31206fc0e08a01940200b404b89b69403025c4da498b87760ec416789e90c0f03cc6ba41f787520eec15281c1037e10d401686172392513c4fb85ad0762166c22284b3131626d43038d3d0dd20974a2981f728aa34ca4c5c1bd038206fc21a802d131647246ef9457231213a40f08a00a8af07040df8435005a47241d881f71aca515615889e88c0f07040df8435005a26d430b8445090e47241d88635040220748df885b11e61ba412e945303ee27a407986a71b0a181c33e545382624622a27c3a907760a944fb85ad037e166c0e08d571c22512c01681f30c2e187c6f98e73236a3a4422284b328a6209c8df931f289d514e0e0866100ca4a6c11092911b11514609880f893ef06fc0e081f5005a10d44fb8e72a89f1ba4764544b886a39ca4fbc59b0b5a10d425a89f7050e27eca258d44a89b1ba46a6544b886a00e42458e6528961ba4737544b850e10dc21a8e5f0c6a194c96c88d893ef185421b84351a8a0a2c6f28e5f042e091c1248d0d1cde11b44fb5445a88a35646ab83a907760a9469f81bf0762070469e82d1056627a414394499a76511e8e48d4493d306fc0e089e913ca00b2a22c1bf038207d401684351a89510e1438d3aa88304148c4472d8ba20f9c396543f844e0df4130543d8db646d235ac6ab0d6a18a2a1dc6430c82148a53ac3ed0bb229d48c98717285d07de0fb81f5059d50e68c3804527f150de194883aa86b09d416a5433886a10e425654318b6a4ed2a17c6b30d5218a2a16d1870bb20fb48a18045089248fc3598754a84f1324a0dc7d5118d504620186d122a1502635c84b4a6ef191c9a092c701aa075297fc5a50b3e1572668c5792821333e0f28c7783c22b025f5d0f11e7211cc87f491f811a04f23ebc5c1123e4f122c5c5810bf90b5e9a487d718ee4bfc16b81e703c6308c59c858b26ee333c063883b27762faa667c70b078e461ca118cd519a216f45f593c309a213ac66793c528071a8c9cd53f98bb2500a9bbc70b078e0f940b793df03a2450c0678cd10b6217646678cd50ef24f14492847d10f613cc6698beb02de025c1c4857f0375162e16b92ff26ee162a9e9c16f0661162e0f38c2303c650240f381e3167202ac0678ccf0b1631e466a86a3078e4f1449688a30b824fe266bc3c705b650722c5c1e70b16335463cc5d914eb0fb43cc458b83ce078c59c80cf199e031c05e8a750b1633440b885d30b0a149c27c802d011606ec1ca8bea8b171a8c2e0877903ce078c59c8a7507ee1c4463c83e502de0e34197914306620bb41d682f30b2607ec016808b0362065c66984f319ae506c2c54cd78ef20f1c20f87b327a6335c133879d0dba315aa04cc23078e2ce48c3942319aa33442de9409199e1a8c5f593c309a24e6c9e2871127be31e29cdc47d2735502659c84eb27862faa16bd2ff1956079459282d7194a033c2758bd92787025c09f458f89d612c216bd2ff1822163c16b86a10d4632b4524c5d9278520ee324821a8b1f0f541e68cad18d20e7e2ec940885af32ac2da81e5164a292460892ff26ee0b5c65685d907da461ca01940903a202ac05e80c702a2058c6348ca7005a135423e8493113a2284453888110aa22ec41d858f10f61dec1cf8caf0f322f64385850b063615942b38365195250963a186910ee9163e045858f284a509c0fd8bd9285232241fe82ef07420c6c1338365189250ae1148258a8530df41168258a84f0a541ce831ca84b1c2c3cc54218822504e3a185df0f590b5e65581e5164a304497f847d28261354a1042d385ae0ebc1695421a84216d49cd542382e24162a10c7790b6a162c9e287b1284232bc36e841123b61e74644859307fa450c0e783a701560b5424980e528462272a09c7790b6a312420084d501e6504c3d88caf284624949e28bd90e1650841ca8691012e1dbc13082430361508e40488a910f6076c26484f1030214dc65485df0afe1d0c2ae541389aa16d4a09542182de05c4653871118d14f7e1f293dea83f16d4998858aa83b) (ReplayFast.packedGroup 6 0x113c71a8d3f1c4211640278043005e2dac7188de1040220849368d0517a62bb4712846d13d92bb6411833515d92f4e7188de1040246fc479863526112dae0278d3f009a0ea41dd82a51bc238d41468d990752166c1db87650eaa38ec1998e3f062a1e246044aed9b7635ac083865688b3010c6828e2d15da11ac23a845895db010c682804f1bc227b65768200911b4b2c68244599c6246ec712444f83ee113c22c8e728a2f2bac5b480b1183d11666ab802f009e010c02694431be634846d6811b08b2145c75d86571ba6223476492cb00fe11b402c8e910a9a3842446c02f0cae374c94f8b6b1d21195e02b807e8a2f4b2c04e846b08ea362474893231d9111666ab87dd237e480498f93150c6e3b2472987671db5114604d810b0171113e1d483bb054a07dc22c8517111a27b414581bd0cae34340268cfd023e071455d91671a220b5c09a945f05560b34228844f1a0608848ab8200911b27b414581bd008600fc6ce811f038a2aec0498b568c0f19bca1e823e8a2f116428b860722ce3522303c51708b207dc017888d1a66043c5e98d530c0e119ca264607805e043c02d80830fba46fc3038d3b0c6a510c9008d3a911b510402d802f28be0aac1668d3d0cc24ab4110451788b207dc017811b0a2e302c02d888d17a63614a2f82ab059a38343308221104e46fc7378201009e37c25e9c05b0c5a11b45e9488d80b6046c017888d1cde013c6f88201184b4d5c410488d8c5a11b4329888c981700bc8b3811b0516302c3ee884b05ce0aaca2f809d1af5302e2d681bf0b46166c2d481c1237e08046f48c05a392397a5dccf1310492d8e23989351d192bb6410926d259514ae09f8aec8a2f046c22c81f7005e145c31a930d104249b45b1852b16d7016c03f452b8c6a4c34410926d103a1fb408d828b005e01fc00380550172122c2954b638dd211623e1c7c31d0a11c474447c388ce11ac74f452b9afe24d4742451788b2046c14581f7005e0ea41dd82a5037e070428b8b6317724724025820b04a614ac7218dff00b201fc3ed810125521d6473e452b8b3616b425a83a9037a16a43aa852b0f8630145b58c29184a1c440ab8db097730a2c03e83a907760a942cd85a904b21d9c3aa8df71772121c6f2876b009a149c4174bb98dd216b42cd84b3181630a25b1c28b08b20ea41dd82a50b5a166c5b186e9096600242458bb898171e246fc4b63851611641d483bb054a16b40df859b0382472425a8bb90f871ba4a2b46cd88362ed228bc11b051601f422c83a907760a9428b851f15a21ba409c451788b2092428b81c124ad145e22c811b051601f437483a907760a942d6859b096604e4004848b15d911661dd83b108b20b5415581f70382145c36687c313db33e40218d44931f46fc42547c385160b9c42591bf0402195e32b804f0086340232bcd0d0082379228bc3bb0762116416882d5055607dc01786572886145c31a9201103a213417383bb0762510416a465787760ec422c82d105aa07dc0e086570d9b041407d4657838206fc8e482ab005e195c6a2828b05ce4d5c4274657838206fc8e4805b1cbe19d419a4517805e16b42d1859b0b52510c69d811b0a2e0b9c427926d00fe016c4f6445983ee1164a21944716c6195c3668d0102361f0c4c78dde8f8711645b186cd0cae340408d83a907760a940fb9447288600bc3e185172346302c1268de325661f7c426841905d54ace08d802f0b5a168c2cd85a9013a01fc6b2805b264637a2605c02f1a02046c28b82631be20d346db805700fe193c31685ad0b46166c2d487df24da213447c944f0cfe359423689ed866a37a228bc64d0cea19a46f38df100b618b423685168f8707045d882b502063592366c65716c607dc22c944728860704100881d109a513c366810319f51b3632b81f708b2511ca218201103a2134a278b6303821b340818d748d9b046ca2181f7009a070408183a907760a940de8d5f026a4b9a32bcb6307520eec15281f708b2511ca21859b0b4616b42d488fd005e34ec67c863524022064080944b0cae34f402c920a8caf1a4c69d8635005e48048df88f310321c4c9598d530cd209348d18d451a8634ec0f7801700320ea41db804d0c7a34d41958629061a1be44f68bf90f86195c3668d5d0e9e302a959c64f0cfe11b423a8d451a92353c026854d2332117469a8d390a5e0cdc02b92b2a8970ea41dd82a50382518c5d84b6387520eec15281f708b2511ca21944b1a7618d40218693005e06f4900881d10b62134353945728a234cc15a8b6303ba0b9aa28c1c128a1512e0fb804308b2511c34994430382512c31a8201103a216c42686a728ae513ca288d74a89f0ad408582e6a897010c6f254479bea35640178201104249b473b80431a4651162d685a30b3616a40e0809d2633040c6c54459837e07048e484591ced27e6334823e88b307040df91c903ee01041d483bb054a11646a2828b1a1a27e46ff823f0cea19a472f8e6f08da2eda4fcc2b31761116602081c1037e4724303828b1a1a046c22c8dff131f0acc32d80590fef0b9c3fb822088b307040df91c9048a0924737864f131e4a0c22c92ca931f0ec41db846d08ea397c734845d233219d4411898b8a960d72303c1c1037e511a0fbc1bf038207dc8e4944f0c0e39cc1458d448c0f0ea41dd82a503ee07040df81f3005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c8df884d262a0b9c72782ab08ba0cdc1a6834f1b9e3b4c29a8914a86f46642bc8440a6af121c0e081bf086e07d4016804d1b5247246f883a9076e11c426f919908823adc28c85751d9e0ccc18a8c068a9b354c0e081bf239237c4142843703ea00b40268da91c3a3a8c017943708e23adc2a68dcf26ae195aa1bcd53038206fc8e48df1050a10dc0fa802d009a36a470e802f0d024d5e3ee87eb038a02ea984c0f9237639ba96cc7170f314ab638b8708a51f1b946ac52738106487c90552578dca07da839c04d1b492fe602c92ad24152d8e8dd844b13da03e422c83bb037e0ea40e08d531a3a3a8c7068031023601645fc8ecb1cde472414f8df104ba0a14568813916c6128430089fa97f3016408d81bf03820acc9058829109a0b9c1428df1239239ba4f6d07301f227b468e84591aa6046c5fc8ecb077606fc1d483b1038246cc16a8d85056a495c8e4829f1be20a1409a8ae4a4af03e44f68e6ea3ff04d4569507381f227b468e84591aa6046c5fc81f7077606fc1d881c11d1a016c92b82ab05a207d473784350c864724251802d1be201341428da923fe44ec75b846b254241ca92bc0f913da2fe476581c1098a040c6c251ff9b5237c402d811b00624d447674e9f85a2517a73ec0311a8937be60c81e116cd366620c841f1cb5360e8ff80b89abf0dd41974bf98dce07da510ce5f08d639a250fc035006234ea38ec04b286d03e60fb80f90dce1c723e3cd0d08da4a3a38ec1f701f21a5c16b8459077606fc1d483b70b5207044f384350c86472414f87c719f2340468a828500724c7c232846f024620746888d190fda19b449a907d19f604e42a58451129e121c31484410d8a1c7438447c7838206fc16b89e7239203e422c847308da353493980091d0a4c7c49a88211afe49b404e40f985ae06fc0e087c701f247244f3cd0d08e6399207cc7c705ae11640e089e719f2348c6808d15050a4c7c091881d109a513c1738cfb055604fc07c49e788ea11cc2368e1d1d3e35349398ea900123a14142931f103a2084426926d05ce0acc703854d13c7195c6e547c785ae11640fb83bb07521f1c14f8a1f08ea11b44f18d4f1a7635146a480350c86128c4778441236634d428c8d991a66356c02a935093c70eec1d88031117246cc16a89e31bea4c7c410926d2889278e8d98a2113c637bc4f38d82944337944f38d7493c746cc1d483b70c8638fc251804d0882146419989e31b26357c4f3c285263e263ca2749e387760ec48d982d5023600c433c81bd13c60a146b2809b00aa0ad450880b51872279c9844a11a4ae2d624f3c0b502a6284450987c493c7046c0188a210fd646fc98f8d650136015415a80b713c6279c5fc81530f89288608d80310fba212c32b944f05ce35842a69460917316b42d1859b0b5237a445c8e94943f1f1c22c8cf91a46340445cc64f0c624b6498f47c785ae06fc0e091c91a1a07040df91c903e611641dd85a3076211d42368e691a8a39dc72f8031023610dc016804b1b3a46cc16a8d750136015415a879d1d0210dc45c88fb1cfa37043d086570286288450f87c6a3670eec1d881c1020646cc19a53098fba01fa959c4c51ae94a3e8b38e5ea4af469c12e513b8a321102310c6210d893876094811b1a9937de69d8d491bc3016c89d4d99821e046c6994aed827e462248bcd111a4612f468a488d80ca245a340c089259604a46a6467f80b61152328c6972449116669f84591c6219fc3288e1d111a341423a92cb0fba49b48df88f91bee38840df81c1239236646f0802d0c6207d434086551bf5223622c8e310cfe07dc16b930924ad194622c8e3103ee19fc328925705ad194633f856508b238c469f85a30b524acc5768dfb26ae38f4947855d0ca211a48cc8e248ca34acc4468650a51f38f40d18d0508ea4a3c9655357872a464292bc46f1bf3388471f8e2895db2bb423a93091a092bb632a92b31a7e1a04446c8f924da4c24446467f88b238c433f92b324ae00bc7168d3f03ee0eec1d4859b05ae4c24682847308da38847148e25009e128c14f8de1088214646fc8203104249b457686190f321b12984c0431c414b9e0488ab8a56718c4710804f1bc14a3e93688f90ca3194434051fd841e0a7a6ccc04f009a37848fe8d98a4af07dc3218e208cff38b40fb867f1e27388471fc6431b63128c222467f88b238c469f81f7037e07047148df7005a07cc0fa8de11bf600e431886551c4236c433f88f3237e080c9af8df98a3614646cc83151c7536c630b8c2908ca4b1c7128577233511660df81c108b236c40168df7886a38826f1c05b010936c66d88e2d08b207dc31c8d3f1c4207cc6f083a9037a0edc4398d99258e146471d8333062a07144c94db18aca07dc1d481bd0b460ec42cd86eb1c7e17d471485e7135210a40ef8a5e985306fc0e0928e981735ac2628e3697a713146b54921924238925b5c6190d8927b637581f688b3116471046059c4a12f47144459805e07dc69f804f008601346f08d051b3211644f686eb1c5204743028dfb0eca1a443b58e3b2572387419b815a924338a425f8d6a8c0b01643028e250cc2119c25f89fb1ad5181602c929f124214746dd852f1c7a050c32b83430c0a063a4f6c3bb0762070433186690cce38dc1688e25098a517222cc0431a0a1bac7168e29089f11c416b41f783ee) (ReplayFast.packedGroup 6 0xfc0818d3b1b26047c0e292e68207001c12683a90776010414f834d007e116408182851a69040e1d483bb000e0934020829f08b206f40818d44869b06f45ab81dd01222b42081c285020509360df81c1005a18540de83b1131209341a68218849b11641dd83a9053e206c1264093800e024c0fa89571cca001c04981f512ae11640df81c1122a181c127824713ca10dc04a802c93cb39bc4278e5f1bca194c8e1931e909f119472f46078c0e024c42786c7000e07d44ab821d1cbe12fc72746078126181c4274915800e024c0fa89571a89213e4278007012607d44ab8e64909f001c04981f512ae469c48a8e5e9037206c6a2454d870206643a5835c81f3298c0f0899c812703e4049894e869f27b44f4409381f2462407c8459000e0d3c1d483bb053e1534049893503fb16b42d1859b0b5235241428de8812706f4a2a803f126a024c6d081031a9103e62a6834f000e11640fb884f01f2518437281fd00720a14301931f103a1fb4a2486430086111424384511af6010c34046039b0a0ac470641fd9bbe0ac46b240f988b2213c1d883bb059e15341d4834f053e03e430f89e5050a46d46f340f981f21164427812307620eec167854d000e06fc0e0895703fa180c01649ed95ca024c5d84957837e070421a80430059213e1d883bb059e153407c800708b2352469e8d33022e0ac43018681985246d2301c5ad0b36010c257860315fe134c57e460381262f142698bc68a9b03e4427854d0776213c34083a9069e0a7c07c800708b207dc30183b107760b3c4ab81bf0382010c01689f3050a256e25f8d6492af06fc0e08603008600b44ab86e528c227941428bcc909f1a041d483bb069e0a7c07c800708b207dc427894f24ae256c16b84651cdd27ae5998ac3016a2baa4adc1bf0382010c01682d712af0ea41db846508c64d7c6f88eb70a32146c1428ecf1b520ccc18a89ea929f0eec1d88e9e909f112c69e8d3b109e354c372894e909f198403281c108ca449c478810125220882340c4351a8a1a041d483bb069e0a7c21a8019000e1164a2a881b850a3792340c4350c0603e21a7c0f9000e06fc0e081f32392010401681fd069e180e25f8d748a9b12fc699434f838206fc8e4800708b207dc6a281c1037e07cc020802d239219148c48041037a0d3c1288219064a36740e28988869f0ea41d884231c86106404b89c883fb10dc72f40f99a9a116408f80f9037e07040fe91c91cc90d360ef917b139107f66a6800708b20eec0df83a903820a7c004828503fa2802126c1bf038226d44db802c83fb06f401f80931b4a040e0e28b5681f346247038d4d000e11641dd81bf07520ec40e082cf1afe0ac44ad8957005a010414f8009050a2b92003c3bb076207044f6834d000e3a140fe8ea901f20b4408184c51afd03e64f680071a2a0d34742805b15ba116470e8d4d01f20d3c1dd81bf075207040fa854d053e00241428603049a1a0440d802d086a399240dc04d1cc91a067258da5184a4c52301c009050a3a140fa81bf0b4616a40e089b7005a1a0430191910ac6372c758853b17751a0600482851d0a016c1d483b71c961a043e187651d5a0cb41878bb28d030a1404187dd237e399498a90728a9b11644f680f9069a0d3c33481fd07760ec4124823f15da0b52003c45901f227b41a6834f03ee153400389fb15ba134c22c89ed1c3a03e41a6834f03ee16b40df85a30b3616a40e091c90dca253c5b18de91d2a0a1440d884f24da1a025b1c5ad0b46166c2d481c100b612f425f8df51b160a14081808305564a824a7c94f1a912b760df81c1143e472473e4007800e27ee1a68d1103fa12f469141fd88b207dc07c89ed069a1b941a7400783ee116407c89ed069a0d3c2d681bf0b46166c2d481c11c3a07f42338d491cbe47246f48285000e206c3728e9490370704a2782e7252235ea003c0311096213c3f5926d0172001c03f41fd88b227b407c834d069e07f440d8d48929f12f46ac481b83ee12f494741fd88b203e44f6834d069e07dc0fe854d9cbe1b9448a41fd8a9a2b741d483bb03f60a7c5db8c1f086a0ea41dd81fb053e11644f68e1d037e07040fe802d027e253a0fec3a9077607ec14f8459006227b470e834d037a013421f8aeb16d2308409c89fb1b42055c044881b03f927ee01881c100b612f425080830c021f748df81fd020627ec0ab8d951b5e089c8144add88b227b407c834d069e07dc2d685a30b3616a456e8de9097a2d8a56ec54d006211644f68e1d03ee03e41a6834f0b5a06fc2cd81c1239212bc56e8be70492380c02c80830fba1f6c3f5810108a2482c6024e4f9cee393c6ba4add80b627b40e081bf2392153401884591c3a03e41a6834f03ee020c25e87dd0fbe1fac426845115ba30161248c0495bb16b44f6859b095e11640e08add257604e2727c51f1bfd301637285ad0776168c1d8859b0b5207041689318922b12f473b454d88b20a144f681f701f20d341a7854d097a24545b1c6e51be9245625e81bf038247243728e768a9b0a140df81c1180a379a1a7cd531a3a3a8c7468e1d00b6119c01881bf038239bc8e48df1050a020c3ef884d097e4aec6c2434d93da03e422c81f7077606fc1d481c1086e2d8c0fa802d005e46ec6a98d1d1d46387498486432392013414f8df11b520a142a6848726ae50dc75b86810fba)) (q (ReplayFast.packedGroup 6 0x3a44690846d08d63b2475d932f0c7a21cc9448d57088a36b476d8031020e242c3b58e53065e13ac1888ad4921709249a88df2813b0ac419c809d243e087a0fbc90b03ed255e323913a921703b475383bb037e0ea40de81c11ce6472402484a512ad20861dd83a9037a070406d80df008e0a822a4cdf31ca601fc3ee87db237e040499592a91db61d6c76f451d826600f404c40ed8a9236244858e730a3a355c02480ed00da1a02076c54901da14746ab84d107760ea4150813d104127960df81c103ea01e40164957854203822a4ce3501da37cc28e8d5709a20eec0df83a903820a842a48821020a04b4690803512ae01cc4f2802d03ea384449a8bf91db1279628e8d57009239ca4abc0ed0a3a355c26883bb07520a84410812d1a423a44443c46705ad20862d681bd0b36070406f80d9009212b22a4c1bd0b36070400c943301c103b616b85491c2214746ab80471042014c4ab8d2108ce11cc23888871d223b247398ebb1ba601cc43992891b1236b4088803313ca094c32b80ed1ca5279631f83a9076e26d63b5832f0431255e410851d1aae011c1d483b700da3a4423284631d9239cc75d82550c7e21cc944821911db06bc1974821837e07044104549837e07042a48d2100d620868e48e728a930b5c0df81c108ce3a4473980792391147628e84d10b5a166c05584b308b639ca28ec9571a4200c408e882119ee37cc28e8ec908e618c44768e1100b2152404192e1243523b64108d89015601c40fb451d9ce60b5c31e843512ae348426885ad0b3602ac25985a3076e16a4233847111da11144178e911d7623f400880170cce147428c906693230aac95a495790423624055806703ed20864108d21098212fc76c92171d2120860558821000e01e4485c4bf1d21208605584c11db22084476c4d10b5a166c259846708e611c47488ec91ce63aec31e8445105e00442bb907c9043026c02a8e111042374c01888250fb6060c1588e34864b0c94293488788ce11cc2388e911d924a7c75d482189823b6425f916b1d21060e0f881010442087c30481830f811fde5f087f183be2d82157c1bd055e06f44ab478b9c523aa49058e068d2b04fc07f452b9c6211b471244b9849a35d2245c4751cd1117e0798bc488b30da41a6441780f24baa1ecc837110d0da626084bf1d290d362d685a30b3616a46bf8d8b097a35ea189cd671c2a130470342af83be079c5654289812606f455c82890b46166c2fd42ad8b5a0eec2d183b10b3616a416a8ad301e635ac6bf8d8b28c212f403c8d7a8513078457142019bee354a0afd31f131e0b9a03dc15f0d22001c008807b19f601c40af83a907760a241528d2119f201cc6888d0300de33fc9498d010402206408088db204a34241a187611a550a260af800700f633ec0398d1100e2340c3308cf91a0a024c029801105120a141a68d0104a634243728d031a0a348c1598849083634ba144c15f000e01ec67d80711a0634140498053038e1b9469141c785664b3c905415f800e01ec67d80731a2201c4681866103e210bc0378cff19ea33e46828093003e008468e815f055e0acc1568d2308b2345423288df1a563434335848b0d421a5c32188e10c52349c37c862f06d223cc47888f511da040490188db204a117c684833f1a3212e40d6869519fa21f46978289038e0c4c20b878b07b1122e22c8d151a0a33e404985ad07760ea42cd82a51a4212cc145848b0a551166003807b19f601c46818d05012633e40af82b31a460aac1dd83a9076203fc37382a51a420a2c68684eb1a5e10a422d841f04ba2ed20afccfb00e2341468e815f04c233ec0af80711a06014c0398d110cc20884414884d069e348441391bf263e3404322801108b209ec303c3890435116667d80711a06014c0398d110cc21fda0afc0711a06014c0398d110cc20884414884d069e348400881bd069a0b8c0af80f708a3077c55c415f837a077c5ac400f801e057a03dc00700f6344403b8382869f0a2c173434d84f60d3a03dc00700f601d41c1407b869a346422580e51a0a001c1dd83b11a060b3c03d82b119f2024c0de8135157a07140d08cfc869b001c1c18075069a340a1c1c1d719fd0d3e14293dd1a010d360038d050cc2014c94d8101097e13144788d151a460d34374890b1a390d3623486e91a39040e3a185588127001c0498d3f0232042468280671ad5024e092811f022633e40338d32800f07dc1a686bd069a07dc0038093049a040c22c81bf03820d3c0f986450082086c0168383023e35121c1c3b1070613ac0de894b03be25921a7c34d0c0e116408f848703ee001c049824d0206379440d945300720eec1d88d7508a21fc4410931f1cde093c1678dff05620d3a1a6c1f7000e024c1268103012a0d324abcccf1659245672f8e6f08d239a21a6c607038206fc1a6802d03ee001c049824d020611641d483b1122a1b9c4ab824b048e109440d8d9913e126266fa84c51ac9255e1dd81bd07620b44a289461132227a405a8a14922b07040df834d005a10dc0fb80070126093408183bb07520ec414f82471cbe1b9c1688e7728a24aca303c1f7000e024c1268d44869b07dc0038093049a11641dd83a9076207cc0fa829f0dce0b44a289461103627a2126c643008636c2081c45907760ea408181f3053e206c4da4103800e11640de824d0082) (q (ReplayFast.packedGroup 6 0x94e03e813907620eec1678093076e1d841ac8af904a613046e583391c95094e6b083391ae10886a30831312aa25641d883b70a960d8c57c8221104e20b493682bd0c0a094c50f807e857b16b42d1859b0b5235646c58dd700620af2302c65b1b32212225fc43703de27940768e3f1bfe05ec22a81ef0c02024c07686e51c7e060c25f460183de11540768601020a04a408789e91afe01cc8c4460182f64c8c076817b0dca07bc07687370c0203b40c18e651aea130473b4601886e07bc4f2845501da1cdc295cdff097f2fe473b44a181c209ec1734183806a06f40e08e3f1cfa379425381828917008491642bd81360af222ac0ed03de115471282d708ce37e222ac48b00e610dc0f789e51bf601640bd80ed0dca38dc412882d24da115404993471a7d122e0bd80ed000e11564388e2083df03b40bd81ef05ae004400380490dd60a2672f84671cc9088690582210cbe3b9a101c011237507be00891bb02f701f407683bb037a0ec40bd82d70e6e3884144846d08e6279c24581ef1cbe1154008802f008a011c3e38d9d1bca39dc8d982d50c6235d402a810f056a284403f8bf90fba1f6c6ff91bf0e2619d48cc845d0406208c297833702a6063c6e04455886e03b40de81c113ca27a40708dff025e09ec14e86551aea3794473803522ae2362144c17b01da08c639b8e6e8403190c22941ef894e12ac7324183853a03820bdc0ed000e00440c1817b00e207bc1008e031c2a12f47038e3f1bfd0806003817b00e207bc0768183040208c403780530126195414480311a7e352469c84551ab2223494e862f1a861d746ad4289800e014c008809301da020c3ed810122820a241598f130c090a2600383bb076201c4168801100fa03b407f813f1c7e39da118c00700a6024c7188d531c1a3b2c01892728403001c008852b040222e4746420188da08c20f7c0ed0d2e001c0bd806f00e2060c029801101261b9c250820103de0a2415580f71402024c0038053030605ec038806f03de184c25f8d531a7a115432991410dfa04046ad88f10cf512fe003817b00e2014c049807d0b5a06f42cd803101061f6c3ef8101109a12fc30084af16662b0c05a82e71c6245046fd4601800e05ec0388011012601f40768adb08b6098435e8606897f024c12e8ada8403001c0bd80710306007c010809300fa03b40de86b50c52191435b852b04ba08045af8bb7016a2f9a250c0ed0dce19ac2508e8d1a92380c6e38e851d3600c423989f724ed128607684550062128445c8e0d1b9e237c76944a188da4bca22acd531a7234f46ae846d11bd0a260bd80ed0dce01f434a41ef9d1a3524742803108e64bca0bdc18302f607bc7468d7b1a9203b45dc823188e63a145e28e5e83df07bc0768231006234cc26284bf1ab21b9c6a64231800e11b4029809325e507be6c28b5901d905ee0c1800700a6024c07683bb0762287c29580830fba1f6c8df9203046210bc0bd82cf046601d411482891c6237c46a98d851b9e07bc250809b0f8a18040c28454851310bc049800700a6287c04187db2406194c22a82891aca34ec6db809b030a06344df87c08513024c6f042319d1a38940fe88d91bcd05ee1448093046205ec6f0898882f701f407686e71bc2256c0bd4231800e01f412e823100ea024c0298a1f01da060c29580830fb6480c00f8e311be2354c6c28dcf0942131446e8e6f0c6e3b2c76992491d9d14ae00380110a56206c500c46d11732da42338ea290373a346a484731d0a1b9c45c4289a44e060c003801100fa03b4144881b11d228045b481fd1af603cc5d84b6988da38fc7374a018126060c40d85ad0b4601f42cd85a923fe2804474800700a6024c10092e101e63612474cc0b1c49206e03e8b688307001c03e807900e6060c12e828900fa001c03c818304ba0ec403983bb059e004407686e71c7e37fc73b92271aea0afc5d8881b1c41209632d920b04420afc6b54183800e01cc03c807700a6024c0768183178a38840768bc51cfa35d44128dff1b8223a4416926d0cad20966ba8e7d1aa6373c7068603178d060e003807900e601dc0298093104a0b5c0c18d8508e635fa0c1cbcd08e6372c6a68e070062026c1588182979b354c6e78e0d0c0600c45e3c09b0307060c3ed865691c300c45fc4825800e01cc03c8077003e03b46fd8d6b1c6234fc6dd8e290caa00c4239931b104a38dc3ed926d0d2e19b408088f924ee388471e88e10cf638ea5e2c4a308b52da607686e7051304e41444b639c0e0ac46bf4b59898a12fc76586e71d4527ee02389fa96af12fc6884aed88b2345256ec4c11a4528563b48798940326246f449fb8c8a0a7410b40f981f227ce0ef81e713590abe0f282ae93d3129c91d49b588d20b5a485c011007a001a1b4c06706d1152625f8d8486d338a41b48d6a83ef001c033806d124103b60768ea703ee004473982d70a923624039806700de3a446908dd308da11ac7648ebb265e18f443992891aae4b1c6d68edb136a00c428081431be618dc18a92c28a93242c70882d71ce607dc029801101da3a9c0eb8dd300d201dc6908e9108da11ac7648ebb265e4a246ab8031020e26d43b58548936b21cc31e932f07520edc4f489b493db1dac19749e987760ea41db8253054a0cbc803490b85ae39cc0fb8053002203b475383a9076e01c403c806b1b12) (ReplayFast.packedGroup 6 0x20dc66b49b982ee14a24c4c27506c1256e39f88de85871b1c16149558c52247c4a7c23506b524861da82a6923f1cfc3a48628923302cc14949178526124c485c881107123a646f86ee91cf0f948a148df8dae1b6c31448dd87fa46aa46cc4bf275922e601d9350811b091c046409d80b20272447c655250522362358de290e70f349e0484f84924c4a0bec72902f915263238548905b0f849ba4825811e50a2411c4f519a1206e07b891e8fc71354a1847df8baa50223e3c3e526cd017602e929a8f8b0ffc82943b78b0a0eda1b4c3e706d11f0e036851c855f178c15747a380ca1f8a3cdc5bd26f91e2e1ea93c48e030fa448c46fd80c62372191c3df03a10806322820082930c8c0a4417b8c8e05ea361c43713c91a56027888e8d030f849fa422584aa089232fc04f200d195e0c0855c8ca31044370822b2305181e22d8737053d18160e9943901b905f6178817d1abd180e20287a28c03089c92745f78e7e1d2435a45e78bba103c3d645ad8b92139c2fa45498882175c9bb452b87d24e3a25fc0cd27bd12e611586db230512a6067942289431d141ae449b87ca0742007c09b006e003a22fc0cd278511662b3916c86c310341b0445588fa16ec2c843b78b2616741c1c72927250da63918796869b0f8c8a7832c86270ebc1d186bd05490af63a18770855b175c0e942898d861e6a129c4110dba1eaa118c7412545088610282628403011c14e821a83fb126c25485ae83ef190432841ef89e6509c29f414982921c020bdc04d24e103b627591e8811b01ac339934280f7077c65a407781da01dc0bd808d19f607bc68a823102f601dc0f78d15011a33ec5ab807702f607bc68a8d1d1a0a023467d811700f603b40de81c1086e07dc4f28d030562451468688290956213425041f780f6012468641ef80ee05ec076807b04023432046c07702f601ec07681ef0022023409789e8811b01dc0bd81ef00e634440468d1900de33fc29985a30b52156c2cd8d1508c617d469785e719a507be03b817b00f648d4046807702f6346403d85a30b3604bc68a85f70bd234340df81bd038210d402491c9005a07d44eb89a904b2077c1c78a5e82f705ec04680ed05ae022c4858007185207dc39b91b51cbe39a42318e6482f7023407683bb0b460ec42d4817b000e024c036806b00ce01a4167855b03de07f41298e311c4a36ec71682210a662cda129c08d02f6001c04983b100d60eec03382cf03fa07bc03680ed0c064de4110c915049a094c232846f1d1107f60478ad283df05ec003806d0b4616a404680690ab60ec403583bb00ce0b3c04980ed0dca07bca3081fd04aa2b4a0f7c06d03dd07f6003806d00ce0ec403583bb059e024ca30822115fa2c0c22681fc83070e5412d417b81da242c0c1408d82f60234036890b0d0105ee046807702f63474991807701da05ec68e86eb1a2a33ec118c6e515b905ee03b817b00f603b439b82d713ce04bc67d81051a0a023411892fd1a0619d441183828463107c697417b85ae01dc03d80ed0e6e341404681bd02f634744f384a713d2037c008802f008e09ec8b391b31a0223646918cfb103a0ad4101c113247105ee03d82030305023603b80ed011a01ec39b8d0c811b05ec0768231011a001c39b82d7109e3992046c231121605ec07683bb07520ec41db806b00ce0b3c14482ad1c063a146bd91450562045c414808d109a213c173864324f2483439b827b03fa146c10b821b04a20cba156c17b0462019c1568d7f08ca0b5a156c17b04620a241d8806b0776019c167806900a603b4156808d0126045c39b8e64855b10bc07684651cca381c6e58643241a1cdc0f891450a36353441391e11b49023622f808d01e62bf2144c067124108c648580ed049a07dc003823100ce12e2118c06903ae37020bdc17b00ee03b468e890b046207dc003806700d236140eb8dce846305ec74680771a3a03b475182890462001a144c0670a91094e5b18e288443024c1dd83a915ca2b4c12a829e83ef04cc4f441ef9c4a38dc0338bd282f71a1c07686e50dd601dc0bd800703ee07bc0c1803d122d07de4a788e9129e0eec1d882d1000e06fc1d481c1122e518401e842903ee095c6cc8a0b141e00b20fbc1bf038226e44dd802c83df245c00383bb076204b412782d5047d05ee07686e50dd601dc008817b030607bc035807115d907be0f783691a0907be1dd83b105a2245c033946107520ec404684290ed636645e14183837a070406c86bd01b505ee07686e5076216b437580770776166c049807b00ce01ac167817b03ee12bca30921d15fa2bfc12984d31d5105ee00f801100420edc2d4927920e20ab435a407781da0edc2d4817b03de0b5c03b8221030607d433486eb051210d4838935f0d6a1464156c75f0e11060e076817b0dca03b40f782d700ee060c110ca211c7e1f0a0c1c0ed03de0b5c03b822107760ec4168845502f601f40c182890e6e21cc003809300a6094c09c806f057a20b493682ad006200cc69a42bda4161e2c2338e02855b278c23386571b8d094e07f8459069a1314742418381da07bc22a8e3f030614ac08289e90125088674a84671cee38fc754407785ae11540f7817b00fa03b41dd85a3076216a421b866713ca1804003809300a601dc03982cf0dca518425f8139055a499418982210aba094c75484711d7d)))) (q (q (ReplayFast.packedGroup 6 0xe2e7698c82841b0e2c10652098ba614928f1c26723c547fe069835382da07320a5c353029535366a68fe29df33e2c77c811f1e3d478617791e2a2df004c00880fa8e0745bc38185aea3931b048e1c71f0f2d052e0a582fc8e0b0e24105809504b10bf638282fc9bd31d146f2835d0302076a075c0eb1bd108e611c835ea0030f3c80051b3872a06e2800c5bf200101d611d827900ea06c28d5c5d10a45469e320872ea2cb175c0b691649d130644744519983c607745c948eb91d61f128c8c79b09e6325a8c4c1dd16e53a160c68e7c851f3a1414781c89c230ffc70851838156461a8b6c3c50635459606a81cea29f30f41b38c46a2970f2c3c751418e621db2893c73d224d44ee39e87472715449e3a386b4a1b319c49044df584ce0b746fa507d87fa1014651507384ce0f343f340d78d7a035a6f4c6d11d6d1e461e887908613183c3228de8852320cc3f3830905213796405880f0fce210c1768de505810a261f58288a0cf0fac96c50538412096a814c395204f1a441304ead8e863ab2803c3dd1e27102c8be47078e0e13f417e4ee78d76390c3cb4edf85f20d6a76dc227081a460a76cc5250a4e1c9422241239db2048c0948f029db33ecc08d8f4885f71e0c17d83c09da70d9c6504ecf840e0254131485b90b61a9a765c1f303ea096a764c2090e5d3afe2bf874b0ee93aee2e890d89d6f11f426b84ca9d630bdc1ae4ead8aee49f2754c3dd08513a9e35c87949d471ccc44547cd885e1f323efc585036d036621a843901b21f7a35fc5d50d7d3a7e1d38e3a873b096c1ce82609ca71c8472946bf8d7e3a6e38f87949d2b199c31443038e421e52147c30d06064a5c1474e85879a3a12183c307051d1f3603287cd0f453a462c285229d1b1a84377460185a20df41da86009bbf20fc6ef4e8985ee1802742c7fd10061fe441b8300873b010441d4301873a0c041474e7d87fe1ccc92087c482a7054c0aa87ce9cef08cc1674e7384de45dc737c2a1008e399631f82189cbf0be438c8fce882f1d2c0cc852d082e36b252fc66914bd394e2c287709c9f013c9764e4b8e4a18a2721c2a50542011c98548fd91fa122a71ec047008a0caa4fbc3e726e51b7e36f89f69c770b541688071246938de00d801101b90366013801901b134e61058d389c6b0f9471a4df79bee01041954e3582de37e49ef4e3189223b849d74e2d87b648ba714c275018a4652712c7b31861334e3d98cd29c4301d41694e1d94c61ecc5594df7865637dc10b4e1584560b4a708c7330f4d383617887270e3625523dec7850f79381e7018075059d24863c189209c070b54167866f257137fe1f391309bf70b040c0821d06b12a165428a89005937e66fb9359065521d620788749bef0cac324832e9beb100c07586d109ae11f44234de7913e144c247858d0a0d2bb65768de718a10e8640883a09be70cb43228bb89be31f1c1d6917a9bd3096c131806b2345379e16f82dd1831379610e835a9bc715dc8a64de18d8e476a6efc40301d64ffa6ebc3d50f16496448c4dd38d221bda6e7c57f0ee9372e36c87aa8d571b543554dc7837606c42bf819a9b83144c285485b90b623d26ddc06700d60b3a6dbc19527210c861da832105411126224931700920a7a6d8c6870ee92f1e27d873d0e362f1a6d7c6730ee936b62bf855e9b5306dc19487729b4b0bc41ac4da19e46019c7ee4d9d87c605e406981cc9b33249449987c49a9b35347cd4d9580ce497c04c44ff89fe16ba6adc57f1ab5364e178874506b5362e01e829e9b130b54167866f1b0b01ac95c4d7f84c6096c6bdc06b248535d603590269ae3452c9f14d5ba7e6117411d80750abd34761788d1d20ea1e0c6ad4d6b8a3e0d6a6b3c3cb0f193596072821d05a5345641c84e11a2935861f393c89abb0f241e38b6c9ab70bc483a840d0f0a2552355c6ab264d356639481770661355e33587569a9b041c7934d49840a0a8a6a1c6bb06d10836393820d066134f635e82a29a772cdc33982d09a7305cc19541618e361f1a0aec1610006057269ac44d03dd34ce34886ee83f307e45b14d2f84de104436e8253166e19cc8c14d2b81ca0b52693c18106b9348e2c9939499fb099c67e4d218f0a09cc1e04d1d87c60844393832c9a2b22042484d1180ce0262686c56922d93426682844d0b1a1512682c4db1a0711342644d0183764c140da4cff8af213d49304cfd85da1fe267dc1bf05e6459267cc2c1073a0d2a67bc20f02e60cc267ad093209a0ce486a4cd3a75e334677089e8999f07ec1954c2990ce24c2612c20f2479308692380112489307e03a823e82d305a40bc802c98171a5429449e98b821a8c4f44c05804e03ea5f3c3b5074e0eec5814bd382ca00b25e6c5bd0f212f1e17a870897730cb4197804b042d2ede17a871b23cd2da62e085c517412d8e179802c96bf1c9c3b74b5985ba099c1ea85c10d4602cc48c88391102279a5abc2e117792cde1688a5f05a9287e8a18a1f03a52c0e8bc927b07812bb616f82e118012b96023929294230fd45084add80e2464252fc0712571287e02280dc94230fcc623492185ea0f02199c9210665282e139862881fb01bc07e4a0180921122381c7030c5109e6035823a814b029413c49f78dc218a24f4c0b313cf135c9da49198d4624624f2c273264d035e1f480d70549278e36e86ee937f) (q (ReplayFast.packedGroup 6 0x4b1c2e784350cca1d843ac875f00d24b1427584a9033a3ecc088901b23b216940e284f709661ad435e8c0b1325018e3b08665017241342998063066e361467a40638eb21d843468111209a44b4040800380c63acc75a836b10d621a48df81010e26236c0c7909300064b94995800882230bfc10c939481731a34222808101da1ba42758d11022202e482a84c51f9502e629980b88223426c2628fd481730ce4570874b15ad020634687610ebe435c9e280810d2202e422281111e4e2a7c869846321aa1ba427590dd1a224f92088c47108d6435486984530dd21fcc0fe8f9b2146437447090868173435c00880431e4e11ac8dd90d281034f143b0875921be1d7c86b868d01023c9c0218505258e02e40889037024e095482e8097033a356480683151619049e0349223090e4b1427590d50bd215cc27288b5119d04463b093c501023c9c54f90d30d1a1d7c86b875921be141421a8665024e0cd40358110866b1f2c3308659210e43740fa8d8512b64a02093c24f0223421c33087ca81731d849e280811e4e2a7c869868d0ebe435c3ac90df0a0a010c08291e9210e198405c87cb206d02e608293c50ec2020479380690d224b12040c7610fb640dc02b81111f3600c405c80810236428a05cc75f0ec2435c3ed90370172434c29993c50eb2437c34687e1237214142b7411182221d849e2875f21ae1f6c81b80b921a61d6486f868d0a0a4b349f641118ec24f14997812721a902e63b093c50cca02e40fe932f21aa044419a8fe283fb01f49918d4c81731d849e2875f00fa1f6c81b88d32442121c02b868d03fa43542298e3f26463e6c86d8fe30062026c04087dd0fd602e414590a283fb1d7c33287590ec21a349e287db00fa234c91084d113224b1c72d8e5d03fa12748eb916883fb4f14346875f0eb21d8403e87db11a64b1c3329221132214542e78e5b1cba122c0fe91d78aa64992245c68d0cca12cc97191bb09021cf4245499180fa234c96385cf1bc64992469c04d036d1f6e3b087db08c2434a3edd3c50ec21d6486f875f21ae1a343ed85058a021414903900c8fb71d8402d93c50fb6234c3f291d71f364cbc86a812701111f6e3b089910fb6421a4c8c6910dfd1f6e9e287610ebe435c9f987db0202480c914852f0cc21d84851805d204a1e8c7f1833713214fce02d85730bd2435499791d71f354fb6299856ea453198491453e5898a3f8a9e2c761219d4f062268f3ca76b176c9b153ada4e64fb29cac009225a0c3c86a4427a32e1d2c48d432d87b60cb421350f9a1f243f43c490f4a727171c29193918b3a17e29c7c3e10f2d4d4e2e681d4a29b171c2ba914c99ef0bc41b99352959b16e42d98ac7159a33dc9bec6b906054de61f093c8a6ef10443d553738cce49929b8c79b0e224e9a4fcc07113f14d3e20281da847b42ac23690a4847708f411d860f269d364e1ba8d929be30e146f8488d806a22328e4c3eb239149c61fe92709d130df47444b698b6e2da290cc403243105f61f2817c927f0eec03b86a107520a921ffc3ff127d4af620292bca6cf0fa49b852d78b664b5a5eac18117a91fee03287faa6bf0ffc62142fb837e0bea9acc74b0ab14d5e5ec856b17bd4b260cc92c8981705dc3948c0b1ab14d462f180f8a68f4ebc5b34051841e01429a1c57f233535661c68d58a64b006c00880e0952315ac2b68a90a5670594959531b82a206c298cc41307814c5633a8628a62701242224a0189562802985c6ff0ab10cce1998442a6134bac79645a58b4a165c293530585ba3072196c3ad07460cb297ac16f03754bce05987d6a5db008c00a80dc984b0f8c1508c2505491d562ec8754959b16dc2dc8acc8fbf05dc3ef4cf78b7216d4562432187c6083c67b832106554bae879846d21c54b9e2da85b319614b862308772a5b348ac2585127886e19c4893919aa56713f495952cfa7ca4a0499252c388b611045f4864706613e2e2ec9187013e181231dc63b0c7e0cb277cc1810ab505e60bc8442973f16dc2d98cbe8c4316e42da85b3173d0cce027833286430f8c190417987ca05e402481cc82433be47c5812102563bca309c6130c4105a61f281f9065e0cb40f981688197032c01652bb88022f0a0c3c645030d4ace17992f496d7183c5b54ba38b6e16e42da8ba2a54750ec362512383ce4a7a5d3c5b70b7216cc5d34f45a21a448c2368f44a543079c0f08b8ca53f07845ae529d8c861102500c64314012f4e01f8bd28e9f103c3a78ede80a305cc028529b80da010404c52698f020bc4934433387c601240268332a52f01bc0388da498ef07940f38c76a5130b746274bb197624a22947c5b70b6a32da5b1d17916c60f02944cbc3251e2ed284ac2b5056242525d8cbb125110ab606782aca527079c0f28ad8868f0fcc1a3529182362fe2947c2dd15b14a269448ad297630b8416f8bb08faf1a8c1ea87d6a5130b6c568527b8ba61c02916c381012e1a2c9165273803a00440bf5271831a076a725c7191c95497e04b813c86071744181525b87461eb292cc2a500964db292bc695042a496c25852498b0a05d40dd4007800e0f02923d1810f1d490e1779072a4770654119835ea473078c5f0437ba4b60dec0e648cd87be2332916c22f04c1208e2e98822a44f174c0e9521f8c8a086a90ed341095d486e0f18a629da72f5c5e7836717c1) (ReplayFast.packedGroup 6 0x4c841bf851e82b72b6c5758245050e3dca093cfad1f6213b427385f3024a3e7422d89571ee63ebc3ca828702471e24579411d89ce13b437386e901be03b40854117822e161c7c64117911a3e1c22d8f6e821749fc7df8fbb1f1e3eac0858111022e09147cc841b024a2bac5998b250d461a0459d41179f1e01f41318f77050e2bac0878f6126420b341bb8bfd05be3042088cfbb1f7e11ac7d18fb512ae116c2f98fbd1eee1e543c48287024a2bca085c51f1ec2043c56882871eee116c7d140ed88da0b5a05cc6550cfa23c4080805d0f463bb449a8ef6813b0e1c917409387be0732046c3e70b9644c2040c40b0f5901c6949923915c5003e00790ea80071a4400140638aa64b8a02bd1f92049000e34687590cca1d7c00180190022005c02b804d0086018c213823f2572023448f86eb0dd209dc993869f0b4a20ba031c75f0102000c02b804d00861d643b0804f06620124017801101261bac37482a300c601c404e8f591eaa3c8c18782871765027604e846b00b644dc85f901d1f72046c45c409da17242447d89291223d024e0468461036d02360468093222e119c892409388d611c4888408d9e9e3d242318f4280e33c54841846b20dd015e00180110cca1d7c02b91b500a7014c87540578006015c01e86eb00820a8c3ac8761007e0cc40409065216201c4186830f204101c65d982872209018e33291b480af199400180110ebe003c8da90ea80071a34332875f0006015c03886e90eb2020403190eb26463fb4213846105a6441c84690b120860ad419c8bc10e964b8a038cf3921fa11c487840578ebe19943ac868d0102000c031844500e23d3c88b87f308c2425c828808d00ae134419c8059217e1bcc49a8fff0562027410f80351056420c8e5928d1cc9023625184ab0dca44947dc90bf226a047447040718d1a11143af86650eb2000c031807108e2015c25184ab0dca444485d81231f6644ac3f9803117f2424a02bc68d258e11142e780810ec21d6402b932f0dd213ac24c808d217244747d8911f00620a2c08d8bf921221bfc56882a30fbe3992046c68d0cca4b8c8dd873d0a9e154c47e4057a222044485d86f308c21fcc49a904d19ea424c1b58ff700ae21a415891ea80e33d0c3f98f1708c23c34030868d258e11142e78f2300e2128c43886e50d7a3c0c0918f5727ba071c1428f1480e33c5c0408f2308c23c3419c80610d1a3d5403889350dd23c2c7a4848b0562045c10f8829109a0b9c13d828715ca3c52038cf231e2e1bcc7ab8453264613ac1598f031e160b4c0858ad280c7003c21a92c7088a1404243806308c611ac7ac8f49265e38fc3748f031eaa3c8c7ab828b0c661a4c3538903120a24443e8930d1e2a07cc732821705fe0f8c38a82a50df2282a031c00f1e9e3b1c762846700b644949978e3f0dd213ac7dc9133217e44d4145811b15a2071c26282a3212e3ffc0389344801f43f42358f38800702043b087590ebe000c00780530dd61ba48589107085610648588e811d06442c88280631cca4b9417f908d06de01948fb920a80c74194143830f176a0d345e54053a1fa118c878400f800643ac33288fe80071a340408761086a4b1c22285cf0006023400784eb00c6014c036848b224e009421580b880c713ac2e7868d0cca1af425986f3054612040f9812680a71d64890868d0cca1114963843501020894031830f0c6e3ec401c85012656207c48887150df235644de8bb30d6a0a3488e400f8d1a4b1c040875925ba47a49628d1121223fcc8908fb100a601a48258339001e0894049400f81020ce40f88fb10d1a1d64890800f0432024e031803902b5003e28082ff07c605dc67b90191386050c007408d80061a3422292c70ebe4cbc0498063044a3994068808d25ba34447f99111076e045c2d691a48127000c3468445095602043ac809304f6034496e91e9258a4244890911d00d218cc187904b03fe0ce48e7409380064cbc34692c701021d643af809325ba44848888c0b061e136c56a40938d1a111425580810ec20304215808d0172024c88e40b98d1a111496385cf086a1d643af806d237a1d2c6f18175181627044e283671379023654f90b880c72a7c83740038d1a111404087610eb2018c997808d08c644b408880b900120894068800281734cbc25591290006034485d842b01270a1c05c4003a3d24b14034904d19ea14cc001408d8d1a111425580810ec21d643af9137226618cc0469083061e024c14390be8127024c06890bf085602e620c8bb4812747a4962909700d241440ff915711b502367628ec7044a023473280d1212e0bfc85f92c51a2219840348fff20a20ac48fd40638ebe1994346844500c63ee404980b9086a42fc0c7909700ca03b437286bd226a08940e38285210503b63af91250d1a111496385cf086a12cc2cf84810b5a03b20c7c1f500d63614940873f0bee237c37940ed8d1a199407641278462399498186e281db13642268bf113ae1cf431440b9849a03b437490bf2266425c89a828b00ca071a049c1051a223ffc08590be80c71a3422292c700fa19943b087590ebe118c05c8063020a47a49628d11003e049c12686e90932024c169818f02ee086421582a3176236840848f92831f173c8ec8de30b3a169c27b8703264e0ed41d783590f3a1d5a093cfb302123fda05cc68d088a))) (q (ReplayFast.packedGroup 6 0x161491541fd80ca236c6de920b1bb107d605c8dc51c02391c929810111e21d6c02f867c8287048c08882d704a2091c12a81fd03ea09742d085a70ac648ac93c85010a36050c72c8e1b1bba36d49458eea82870eac1dc832f01720ecc1ac830f1bfa36fc7248d9b1cae050c3fd430f81720c3c6dc8e051b2e386419e853b06223192187c33b061e376c6c88dc90c5e0c4437d891320490c3e929882b11ae0c3c29d8e992516368a187c33b0efe498c64f8c650e721c346d941f58172063c0fa8e8b245639247028dc91d3a14d49318da30a421dca0fec1230b42169c0fe855d23810bae2378e6684bb37147008e4720ee388a0fec251012e0ecc1d584230b3206ac8a1815b0afa47020adcc7723322cb40ef8aca8247056c47d81fd02b6118421b8251048e09543c2878303e61dcc32486290cda0ef41d982d107720d6c1d5917d1cfe38047238e231cf20cec159812283fb0ef40ad810b0cda010432584450ac209442308255075609741268453054a07f212ed2a503fb474410d415b848e094416b811102b606940fe42259cce119473141fd87720ecc1ad80b9077a0eac0c7864b03ea39247138e051d3a3a2c19d846f1d0e093422984231d260a946a58419051630320fac46908ca382c7268ec30112019417392a882b706940c7810b02b6389c2348e2e831f398c2348e6c82b701041de83ab0b32169c307866b02b63a2c2378e631d0e0674915824d08a6149c15287290435056e1de83b305a20eac23484651c1639347508ec11cda0acc12684530112108c1528d5108320a2c5fd411788a60a92088c2d704a2091c12a83bd07560ecc1dc8e511c1e38cc0888e8f022e056c19d8ed5031e183c33582d11d9a0acc0ce8dab03ea1d6c2128ed71da20cbc20d8311186d07d61de83ab0b32169c75c84631ce23a94915824d08a6149c15287290cbd063e0858e7082b739447078e8f204a20ac8e592af1c65045e12a82471c1e044474782511ca2374446d83391056472c71992af1ca1044612a8e33048e383c1288111022e0acc1588ecd126a361a08bce0f1ca2374419c83b907660d641de815b126a0b4408b415b9c1e39446e8833907720ecc1ac83bd059e045e7198e5107560ecc0ad4111822e09541238e0f04a239442308ed506760ee41d9835b1c660ef41d5811105a2056e21181238832310a08bc2551c66091c70782b31d9a04462308251261e10dc12a87850f0607cc33693bf0c51042e3c2878303e610d432586288173194c32a8e0481133af41268ea080bf18bc73d403b87c21e62017c4e709da1b9c37480df011202e47df8efd242e3eac0858f6100be037c7dd8f8f1eee0a1c31a8fbf00763e6420d802f1f46111422186470b8e3ef43ca8789061e306c1968c08805f00bc0ad403b9f1e3efc01d802f031d00ee01d8f81021f01ac125809880773e3c330805d104e46fc900803b0221017e7b0805f1f1e13b40fa8f810cc20ac420f81131091042e37480b909da139c06f80891dfa019c085810f1f4504460d48f668173022427684e701be1ba43738111022e3c0c77f82d701723bb449a8ef708d23bd477d845b0be6255c7778f010f2a0a1c20f8789177e306c1c8826281733bfc3168f0301723bdc2348ef51df6116c2f989571dde3c043ca82870226048a05cd27f1de20ac405c411789da139c37486e7242e045c0fe80df05ae019c08782251ef6097411f42e78c5a49d212ec6550c5a49d432a81a5035e3da49888f94847f3e742348fa0821f116c021844508864b1408786470b8e096c0d493910a4d08967d684691f4a043c7db41fd822e485c27684e701be022408886e90dce0b5c0fe823f00861114112862b1f5a3e0c32981fe844b485c11f845b0c5a08947b6906b03fd08fe7bd8fa7083e044c97e42258c5a485c14382251efa19540ff42258ca611a41128f7b228a0ac4101c203105108960878f7f03ff49d48a241fd9eba11a47ad810f1ebd045e90b84ed09ce037c04481110dd21b9c08582d700d6045c2b2846903fa3e7208bc06b022e3e840fec043088a4b14323824b0eed07d60358041048e026208bc10f1f4a18b408b802f0082010c7b88fa71eb60a1c0c7c41f02b7044c9008127931e0baa08bc06b013206bc2c182470856110c7b88fa71eb60a1c20f811315d104462738ef3242e3e2416b84691f0e3e34087c0430b06110a085c2cd01fd022627684e701be1ba4373808902163e3c7bc8f91021e11b423a8f891f0e3e34336916724ca15d40088442821f34fc6a085e3111e23dc8dc810f1f1219b48b39265003614bc7ba818f0ae23e32087c88f11f249b408b410b89ce13b437386e901be042c16b846d0221042e27684e701be1ba4373810b021e19b48b39265003600442ed8f7502b635546a981271f45063e2f9854682b711d40ad85f30aea110c6a38d450a8d056e2ed8fa11aa2353c093c443088a45a408ec6472299043e7d5812708ea3ea2085c08900fa13b427380df0dd21b9c092896712d62bac5998ac302161a8c59d85cb23261a043ca83a3074e0f9c5928b0d05b62b6c57e825d0dae1b6c167871d0e5624d47b281571669042e7e18fbb1f5a3e0c49a8f63083e4bf2044c4ed09ce037c37486e724fe042c08e8fb11f123eb431681271f5211d434188f924da056c7cb91cd01120cdc08793211eb9056e0ad810f1eba) (q (ReplayFast.packedGroup 6 0x166000802324263a1c0278e628047016c02c8e4f0046019c0348074809f016c027869480b30ecc011806700d201ac01080010f0a0ef43c183b903e6022c02c8d7d1c0a372402f8e8f0c7e18a41678e270cca0ac41b18e9d068603a457c405f804601a40008dc900d638140338d7d0116016c1d983b9010639240d7805e81070d9419c835901d22b5a02cc02305fe01a4035805908d202141b280891dc60eac1dc8dcd01063712044c3ab0772382c70080838356020a042c3ab0772017c0d781ab1c8e020e93c832e80bf00042cc85a7031e0954915842d0649016601183b300ce1684034806b0002016c1de85a7059e016402f86650cc6158c1c680831c7213146b7408387660ee41b180831bb213146b14083810a35a46b980831b1d02160428dfd1c36385c29d833d056a3112042c4c51caa3ba4041c53b17a901661d983bd0046019c03582cf0116008402d87850f0607cc314863f042238cc8bd8bb080470104000805b077a0eac01184350c2a085c10c80590a3a0a94041818f0dd639c2041c099086a016409881a5086a01d66bc81d71b89017e6e881d71b0d01661d583b900b208940a187651ce1008e02d804101320ef42d583ab0772017c03a80230112021472740238b560ef402d80410132017c03a802300020eac1dc81f300b206ac0d78083272e37e4109408380b6010400085ab077a026402f807500b206bc0d581a5076602a407a8083259e36941d583b3084616648a18d471c02388c6cf8e471b8a071420c833916f501d628e81310151017e02d8041013200041de83ab07660ee42d381f3005a050402f80890a3a04c40418bd3029e068c0c88df71c060a9403a824d1cc6351c6bc8e011c46367c01b809b03e20ac43e6408980b600042cc85a700b2393c1c1922a80b3398c73384631cd90006000811700b60104036929b086e0ef42d581f300b21f0c09880a9005a020c95991c08107016c1de83ab0426086432282a480bf06940d5814e80b3000408b805f00b60ecc1dc8059017206940d7808304b90166000811700b64a6c1de83ab00b1021693c814280bf016c94d8129077a0eac73880598d2a4c7422d400182520004738812903e6192c0428e0f00b6046c34a400188e611d402f843700b61e142d583bf0b4216640f980890d2a192c727810b08b648ac13d808521b20bfc326866d090e14040fa80011d823ba428c8ee50df61c54486810124ee23ec6ec40018216193433e805908b6121c02d869504f623cc478824102024afc22581fd0b4210dc0f985990f0a16ac1df864b21b22f140008ebd24ee23ec6ea41f583ea385c349885b1245022602d8e6d048a39ec0448e01123601e48cb833722ce14bc2a58e791cfe193c6f640898caa016433e88f10202088c19b88fb011237141a18e7e848b10dc22587850f0607cc3248769010a18a41878e471c021934173405f886e112c02d87850b560efc1d585a1076616641dc81f30c5618b404290d903ea0914736805f061e1da41ad8e471d061094711833b08362f42122c05b1c9e48ac3948334822f04a402d8d1f1a1e393c91581170c5e1ca4694411783e6343c32585a1086e16643c285ab077e4364696805b0d2a04a468f83bd0756091468b8bc5022d091691585010216193402d8e4f05fe11bc68d85191a521bec38a923725a9050e0d588ec825307cc31f831481131e0c3c086710285020e48d898b232d016e094927f05ae016c09482490112344c747847308ea3a1c74580831cc502163c28783086e4c5202dc129069a0924122805b0c921dda02dc08900b604a4124834d048a02140f98d0b1a0e1e143c183ab07661094698841b149a36bc314434d8112016c1a68d0e86ab331c3688c4e869b04a4044805b0f0a1e0c21a864b244a349404184bd1a2d020e094824507560ee4041408582520924044805b1a3e112c12283ab0772484c2348d0f1a2e346c041c0832455016e094824504920eac1dc805b05ae11ac2338e7124563ae475280838a32146c197834c80b711b43418129010a1e143c1864b086a4894236805b11f249b41aa8e39097a020c715435588da4b4a042c36b1cf611b4329805b010a0d5433f4085912622443f288f9010a4b2c94180331a8e39d46cf832904010d56297836b1cf604a4236805b06ee37141ab8e7f06aa39b434188f924da021401981a11b3d0d5e3c187810ce60d5c3ab43778a661bf4736875b1cfd0dae23686531c464b4c33d41fd9c56451490581fc869b013c32f41fd9d563a1c49a8d80809f013c1de83ab03f90cd6316862f1dba2f14757408381064ce408c8d408107020c01893391a8107f699c8e3f054904a61ca81fc823709ec085864b00b238cc3368ecd023635542298ea50252071a08dc10b0cda3b3413d80591c66046c0e3432d8e3a06843b943158f0a1e0c21b8e94861f1e142d583bf0b42166473f8e63086e4362175c031006634da173d275255507f6044902683eb38247008bc51c25050e2a5875682473ae42368d1a822339b4687846b1cc50226123825105ae044409181431ea6022205cc2eb1cd902260fa83b907660d6402083bd0f0616843c085a70172156c0c787570c96111433582d104aa02247138e051b923a5c7458339056611bc6228e8709ce15ac623408988d21194705808905ce07f212ace4d08d239220fad07903ea) (ReplayFast.packedGroup 6 0x194c12390a903fe422a032c021006a04c46024057806a006401380570266129c37580dd0dce09ec14e8065006a04cc010923480cb08440048035086a43cc3298fe72152418c87b90fd056a18c433e88f111ea0404426914505ca422c20d824b2191015e1088035086a015c09886e721ee13147f34057886a1bac8798437086a08fc854843521fa00241ca90c9083617fc08f8964806f0a14093931e801300d430a8021003202640048219042e350c01b89dd086e02dc88b40378032008401a8099020a00240f980370c2a08641c686150032086410b861d1a8609ec17f8001004210d473490c925de422c03281c713ba015c87b833b0dca43ec3ac90f8806f002400c8021006a026421a8211006e43ca004c43703fa07cc00c8021006a026421b84350106022437586e521ee014c08189b700120a147d0812d26ba276426c84c51fe9002621b843512520022081c6bb13ba02de9ae89d90f6e1ec44e4936913c1022600c8021006a02640828437086a027428e8131017608fc8318fe70072026c142931f103a1fb405b87c9033a022205dc43521e5020e0108035086a020c04e851d054626dc21b8435017608fc14590f4817741fc143912e8107020c3748019004200d404c843520c643d48768287136e4bec4e684df26ba276204ed0ed08ca43ca041c6f30032008401a80990c3a10dc098844d13aa040c96489e125720b4c4dd90950da23fea01ac437086a0434083811b03e2063c10986e90dd6003c0fa809d017600d44ec821121ea43dc31a82870cb21a4c041920110322074483884d0da61ed4172409d820e10d421b811b03e2185430e821303ea003c37586e9031e288408681110042006410c821725de0da41f18435211643dc15989dd13b226ec3db809d1391084e21a843702361a440f84211886e07f621a90e28177063c05d41f5831e07ce21a90a8831f063c21b8435023607c4007810d0d2227744ec87b10ad6278408189d4831f10d421b811b03e204340c7869113a215b44ec41f1a5d611ac23a90e48287177c2d7411b886a3cb40a1818f086e10d40078107021a185400c843b030e07c4375869102360da410c87670eb23c3c79285590b26464c9f383eb1e623c6c14386cc83e310dc21a81ab9e5211a4797411b821a050c0c78187020e10dc21a843b0dd61a441b48795271e164c2ac811b0ec23c94769856d13a1063e390818e828704340d581431566040c5518437086a11347944143821a06ac5578437086a003c083814303e211a479786eb0dd23cc479987890f423cd43ac8f3683e310dc21a8f28835706ac9a48437086a003c3d887b714da040c52d856b278106ae4ee8437086a003c30e8615004200640a1856b0ada1a441ca87771e4a1dd40d58a99154e1ca49648a31148a0d9c534902904c6468c487821a82530f6c9f04107820e04a20d5c6910c3a185401080190f6e1ec40d5826304c207c45558a9d1d7e1ca48d19365043507c630a8019200e3c4c1ed821a835729b43a18a5a831f10d421d91aa830f2a4455185691529040e2ef810282bb10d40a0ca630ad615b452d8a5510464d4208cc44d06a9043621a810d023211ac21b8107001e11a4797843b09da3c6c20f814112ca10ac22689770bb61d842ac414189da10d40108113023e3c1491a8ef4823304340838437086a003c08c84ed086e10d48528125083e048a08cc437086a003c086810709da3c7420f811902474d244b24119886e13b40108113023e3c1c91a8ef6821b10d421b8111024604a40a18437086a438c21a843725d600ac00c8027021a171c2e485cb0b9a13b406d8fa1023226044a5896f0f9202d40bf89530dd643e419482a2821b10e421d85af0bb613b40108435004e03ec7f3810d0281050e21a8f2c828311344bb4129886a3cb421b84350252119c8714129886a43b2091c437086a288468c411b886e10ec9ac4107820e10dc21a8f2908c63caa08bc2f107c64e72081c4370876040a085c80708a9041e21b843508e211ac87040bb886a418a05cd0bd0a7640ba042c6eb0545020e15582b505663f9c4fc908a80ff041c03f4037820a010404182d708ca43b409981311f4242a47f38085211602e48648419006e061c109821721ea183c1458d8508fe2ed205ccfe70346022201bc27b1fce026c85480370113075c81d40378832067480887c9006e02dc3f787eb2396212c1b7836d05c60bfc19b82ab0475021602082b1228a20a40eb884d20760d3c0d190f521924f7420c9328810742a412890c9048e422c08282d708ca43b409892871fcd01d603a812502263c2203acfdb021a3c8202fc23d1e35016e26f92a080b3448c3fb403b8b9600ea027ce4f0e5248aa011cbf717ca2f843d88be280030b5c011805908b6017c0008d0f08ce399a000c02300b2116c0008111009e016c741876b0ebe39fc1d583b30dd2109403a405f80b2116c0008e6280b3013c02f805b1c9e48ac0bb805880bf017c273805f09d60ecc1d5842900b616640ad914722c20dea03ac7811cf2388c72387a108362f9202fc05b0b56166425789fb095901661d585990772169c39489ed0a4d013e02780230002016c7388d1f1d1e1a54727845b245611ac233827b05fe121c28081231d4a4ce428d8d551b560bac08c81c5017605743fa87ee809f0004011921300b211b4687804f1a2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x840f39349149a00242b28019006a161c2bf85850042296c52a84f30b66009c1088a5109be47d412588e514d202e628993b927f1009e9a48a4d0012161c07c4019a692293400480190b0e008200cd349149a071c4ce8009086e006421a80270176094405c857f14a2080c6a189f101c202d40ff8f9c84074d2452681c7017600242c2857f0405071e9a48035038e295400485650b0e008405d82510b66084452485d907da4fe48c3879914a21a840a880ab0e16137c2488511020722ec4504035820600d2173c70b18f1040e9a485870206008205cd34901720942172c3eb0d7647ca171c93324310b3e3508a48856717743d442b1819a0a7a14ec7b1275d0a2e0d781a30abd0a1e23284731e5109762c3803484af025c814420384ae09441018437086a09743da89b3153a28d45558157089a403a12ec437086a267452a8a2503fe055c8074257949a1ed453f4255a48e4f8a128c251156e1edc53642518f6a1ec4534410383ce040a0ffc1ff14b509161f48244849716d40f385ef283e295447289f1124e12fc3cd8a2483ff113452641cb88da3caa05dc1e70175050622684c682471edc6b340d9882207fa05cc0b90512036205dc0bb0b0a00249a48a4c81774d245268009149a15942bf8123028202ec275824b086e10d40e58a5114aa296c23e84f3089a398496b88770e6222ac3d586c7098d092e205840f082229445268a5b1476283c124c47d01e6237205dd3490176050421b84350afe296c526844d21c1072e2db85b514d202e4528412383ca048a0a0d349028105763b086f682831364526411b86e204a2010c02114c610ac1c889d880571ca42c289b880430504517841502ba188c30a802b00420064013921b01f209244bd83e5055a2a149ef916102de12fc1c6811b0d8a402c20c81ca849305045178415073e03e2122c0cd22ed072e00c802b004e0084542815d0c4618540e580cd0d8a046c804414193e6091455781c7152a1c442de8249078a057401580210032009c0a085650afe2a8c27993710a16107445f88bb0fb224ac108831f0f222a140fd86a10236033415141c782e216140e3424992f6105490d424593e60bfc20a86150032486c4bd936104364eec4ec423f8d76292211ec6b9149108ee8e38508842717641f68a492792084a112c3eb0d761e5a10bc3eb266502e627585d50171084e35d8604831f063c8654211887210d42eb84eb019e12ba101c02b003210d421d817f0e42174474841ff8dba0b520e3c435087648220c3c3ed03a905760c3934914c605042b281510c2a189421a857f0b0a2a8c54a84f302ba0e040e393f9155e16f40ff8a2f0e5e1c448668507083a22ec4958d6683ff069c54493f9155e188c30a843511ce12fc2c9811b0d8a21d470e9104838f4d2407c415d8282161454a857f15464d2453181510c2a189452081c7145e055c4d693f9155e1cbc0ae41a78bae4ff20aec7110b0a10dc21a815d21ce069c3b1903f0a7644220e3d34914c610d41c681c703fb2ddc86741c7828207f40d28a792692298c20c81c713b107f61c6818702a206c404b89d883eb0f9c19741f385e2103c25041c7886e10d4348805e831f3c9423690c4830f25ec9a4921a82bb1854312843505fe0d9c388872f219905060048a78824f0f448b9879a82372abc3518a0482231354a0f410d881e364a083d1e50bdd040e0f289648177002452640b9887210d49d5409d88fa135c95e405d8e5e1dda02bc47d25e5014e05c90b4806f176c2ad403585ae00269a48053001210d40a08053006e0024234805d006a008400c8435004e13b404c896501f603a43488fe8806f027401b805d00ae10aa04ec021006a017401b805300120064348809909da0572032c33925a100de01a805300ba10d421b8915006e429404e8965023e01947ce409d886e10d400c8021006a014c02e8915006e17fc04c4065806a014c02e8435086e245401b802112ca044c91a8fe4806f10d421b90e51cc6187430a8021003204c409990a51fca3e7401b806520be08649779089056227249ed89ba80cb10d421b90a50c3a008498f8285139220644db810107ba451414192b9211100de21b843502663e7409890a5020a4394032803720bd019621a84371fca429408290e5048e4bf4844405d80120174004805300ca17f4215815c811310648594057806a095c05d4053801210d40298089013a015c05dc035004206a400c81a30132002421b84350ece1d8427685290abe061a044c009006a022412b809d813a10dc21a80bb08d2107c85240bb883e42aa04ec4350139022621a805780ae022405bc4192161027604e846921fd027621b843521d5022621a90ce810717342fc4057883a10d44284053886e10d4029800900ba015c032c035001210dc21a81a303521d9c3b0855f0a5217f40c3405780ae106c8528463214d017621b843500ba439423790e080bb11a423190ee80af10dc21a90c708c64312004c4350422015c04e86910011015e00486910176019402b8211001200d430e8021086a194c7f390f50c5a020c02e908b0496432485480b701120aac8d1833721fa106c33e88f723960db205bc4350422194c02b90f50c5a23d433e4089909a0b9420d90fc80bb10d485482b104060172041c211086a00d400480651fce015c87a808320c60a1c85440838c5a) (ReplayFast.packedGroup 6 0x324235ac16300f5016e02d82d68d63172c2518e9b0881128e251929c8d4f0fb47c546998096399234bc3e903a5193e177921485b30eb416c4067826600f4033836b2479005e00b864e8903005c2404633802e18ca2a7c0170a9d002600b8008886b005c21a4055802e0152257c017095d122e00b848a86b3005c1ac41c1802e070203dc01700f502ee00b80ba884f005c2134423802e108a1edc01707b50e5e00b83968767005c1d94377802e0dda118c01704610dc600b837086c7005c1b14357802e0d5a1a7c017069d0d3600b834c82eb005c0ba4343802e0d0a19ec01706790cd600b833482d7005c0b54329802e0ca2192c01706490dae00b836a85d7005c17542e3802e0b8a016c01700591a4e1d287930e111a1623e8d048d072c9c0ef8ac48a8f175475344e98806454200bc4e90a8e4d2400b89c48cff172c9d44547a69219fa1d8c3e50559005e00b940b0a8d026e1d885a30f3900e604d80388cff27140f389d68cfb176c2bd85ac8cf716dc998879a8b4310442d046718f6a2d52335c91b2615198e37a86970ded1986130804104b5196639f82f906b9194e2df81570a15193e2e8872106061acc35487990eda0e943438fcf05c516462e0847d0b2119363518e3080071dc400187768c7f139c2fe463787da1d52319c1bf065224fa317ce4f096118b636c91da8a9f16148ed83810e8a1b5436c84230ee112062a78721090118ae2b28526872f0dd41cb4629897e4d9a21dc56708750006000884e8c4f0004978452d870214b20f9c37503e50dee1d7837a893f000497240a3893e028a312c6b113c90a3e1e9828e87730fec67c4397881a0ee2190c17306410cce94e8332861318e41844301872e0c02311c3d512310dde1ba8376870716141c14179893605e230fc1e5233118761c08ebe877b0e2469c437b877a0dea30cc2f90e11185e3908cfe8c2b102ca0940d784de035a306cd590d2a00aa302c3f7257517de17b8191249d17ce0688d3c85630fa415840398072360c90045c985de3a122d7c36705de45b22d0c5dd0f3915d637382d2882f0e0420b45738f621f122b0c70f0e1a18322a3c1df0a8d15462ee933e8a8f151c0f389a88a8f10542ba41238b6e048a0c3c3e526a500a62ec8186804b1b4407993d4803f201480f400f801e0b5a00bc4e9002e007c0ee8986803f00a427480170b0e17349c681050c3e007c31380250bf2440c2d089d3233603ec0748fff1fe6078c29889c5200615443ab4029805213a44ed85870a8e261c24c89df0f6615822a3c4e90a8e15869a489c48a8f07a400b44e9872a158200bc01727424d244b040178052005c9d0897c893b0e5424e4017802e0d949d085611299005e9d084e9082a15cc2e6861f003e440c4b9919b0b0e17f430b8017003e139c4b38445089a003c8698395013113a620a85870f664e842b98499130505fe2e3938c8053161c2e5802907da074c9d08017004a4cd49e480dc805300a49f585748053172c9c6910302fe0e4c01489a503be295a014c5cb22064e340bf8393072a187c014801f0336466c27485470b1b113416b4547a08a063451b81df132913a62fe857309d20b5c2a38569139d160e811868520d105fe30f8017003e00a4313819b0eae06d4729817e8aeb4e842b9c57303be078c4a34573933207744b045718b760272296c1990a5915be2dd856388fa4cf22b0c6911d95154e2ef8eac8aa306f420383df22f1153e3a0873b067a0c0a12cc6a904b21e742c9859f23260e9c34f425987460ebc8c985970d3d081e04a820704b1036e00d801101b5152e015845b1ab1151e2e387210f2a10dc4779392848f091c6c2452b85e2357a294c7790b7a21da290c48f0b1a142228fc7410dc24dda28dc2db240914662dd84948a2b161c24c45058bb617e2280c1d71fcd1396125879a897b170404e44af8ea21d34171429185221e42256c38d036902062ee80808957177c3d444a78b9a440a250c58d0a7d127604b81ba893317349c644918f32164c2cd87ad22f208c2022c74b033236b2004c09f008a00221acc61906ea0bc430d860f06b1122e1f590672392464c35782e2890b1d142f3407f80e646da02ac6970cda0b8a018c055006201fa240cebb06060e941d191e70f561b6419e44558e8a477221dc4f30a7d10e62e484e90bf510de7fc858114e510d60c88195017510b6097924481471a6405184848013002489c4169801205a20fcc00903f1109e0049248884b00245b144238012392a1edc00922750ee60048e0c8767002436f43ab80122c0a1bdc00917cd0dde0048d1c846300241184371801217da0fbc00903ed0dae004852a86c700249c54359801225521abc00911bd0d3e00488e8869b002448f4175801205d21a1c00914e90cf6004942e866b002435a416b801205aa194c009272d0c96004919c863f002446c4315801248ca187c00924490bae00491ec85c70024314402d801200b2142c5df0e861ea212ec1311a21094627985bd26e1093e021844284970b8c4924211894623ba101c669049e36120ffd0731109071e16686e282bf047c0af41c18012103413782f120ea33ec0e0893f1c7a00b494b8e7682bf0a140af40f9804e37bc065c1df16d902ee00480c1019501ee00480c720c100d6950807b1741009e0f081e716cd00860b7939c80330dcc2a8400984ba)) (q (ReplayFast.packedGroup 6 0x79c501817f150d1f2e21889ef02fe293a3c9c763269215223b1c03b0f25126601d85d7093212a48c780cf22c2461c3b18aad0f272a4c1a08a2c8ec715242f3c1e714cd15260f38548893308f424c85e706460794386c1e712c5179e24c85e703ca25fa2f3d2c103ca25c41a0895c8a93294c1a08a22893300ec4bc8aad09322a4c1a092c11459126601d8323090b078c53044098b7a15221a0c779086610c42de87110e190ba621984310b6608ea0fac35d074a0a0a0c3c97f0f6226120bfc6a3092905ae0b5905881030dd40fa403b830e1e4c01d87fb02fe2aa44d385e70102102c174417f89321fec01d8485030e05fc218840914fa26c42e6834121020f7c055815102062a34156898501d223741418a46820710cc2188102881312642428409030d0ba63b182e889331fec01d817f0aca179c2b48a7d0932267a2f3c7fb00761e4c5548499134d16860ab85088813125c3e5808080770b5c01d840902fe16fc38a88b7112a12140c38433085e15a423b87f50a1201f40c08151072606c201dc03b09b7139c9d8403b8bce1024242817f0076136c3ed8a6f134215a42e685a08fb7179c242818708621c5444e848d091e1a8435180ab068226341ee870fa5d23aa226dc18708622a2c4d783410156123c38a889c807710240bf87ef030e00ec385817f0866136c28345e78812179c0bf85bd0b76061c21784310fb6268454593e90e1e284c45b80f30da222a426747db830e05fc2de848508624de44d79147231e4fa4503897f143a101407482dd0da21f6613388468bcf05fc2de85bb0aca15a42fe8a7b133e500453744098ef6061c0bf87930812269c1ef85e70b7616f454193c91549179e3c981870b9a42040a88341015612140bf84330862235443f88bb1146142424785650c7e2a0a204c77b090a061c0bf8793085e10c42df86df1156132426380e50d8e1b4450c8409235e430a2d0c18702fe10cc84081510a12136e38a88b6890b13449d84187830e161c26d879314b21214535877b02fe292c2b48433085e10c42fe85e710ee1fd438a88970b41179e0bf81870b7616fc2de8a4f1336500453344db830e292c26d87f68b4306040c688b708ee28e4284807d07024c6a242c187090a299ca0284d102fe1e4c52c8a4b0ad2179c0798a0d082216848ef87cb8d8e1cc43e545e78f26061c52c848514ce5014268817f149615a4219842f0862132446e88ad14721f4c3ed85e6890b05fc2de87790f26061c52c8a4b0ad210fc0c684848e2b10cc218877b10f505fe0c3934914a616049a481870e2a29ac0bf8a52890b121451c47cb886610bc21884c7283614f2395c433085e1f6238ac7fb030e1c54529899b030e0e6c533879314b21604525877b08624d744b185fd01d23414273872b11551c569d884d10e2a17341ef8323231a0a0c3e58a708e2b13443fd877b085e10c44d193c70e2a132407487f28e2b22ac36f84e70e291fee9a487fa8f9710243e547fb830e07743fbd3a112c51fd63bd843e8f2715ec3c941038b76123c08185088fe713b44a447ed86462a023d7c43128291e4e2ed80830f26176c0c3843308621fb43d787f30ef64d244cd8a4b149e138405887388fe71ebc0c387f30c2a07744d847f383ba266a3d7c5db0f261ebc3f9935d0bfa25b44a4898526d247c44a880b5005d1fce0c387f28f5f061c3d787f3a6ba258a3d7c77b0bb61e4c3f68433085e10c49ae896d12d2134c3d7897f0dbe21fc45588a3098e123424786d10d421a8c0558959231625423f6c5b10bf11c5638a89af0b862a2a3c9c5db0b5910fe219842f0f2505d60ba802d087e14920c3d3a1030d1fae8f7853e8fc31c5c1ab41878b0e061a3efc04922b1061e31f818703c625b20c3c5870fc214540c347dd97d24b6c9a947d1a4ca4b8c3e84187a7621f740c384ed07361f7a3eec1870b0e1f742fe84ed03c626123eec5870fd6508c8d080ab0fba17f427681e312fd1f763d985c10ef610cc218887910fe24bc45193af091e134c4fa47af8b9617e22a4c4330f361c449084187830e15243ee85870fd64d743bd8431086616ec43d889d0b9a161c2fe910309a2123424786a1015629243d787ed0fdf15a416b47ed954a25d466989fe8fd7161c3f0d35d0fbf078c0ef89488a9315243eec1e3274225c22a4c1870ef6161c21984310b76152443d889d116e14249ae85fd09a2123c0f181c5129115262c385cd0b76061c3bd84330862152443d88b7124a14240a881e326ba239c4bf895d0f661e6a0c3c187136207a49d08984830f2a6c53e85cd030e15a48818aa8830f2a6c2dd8a7d0b0e10cc2188549156a1de4269887b113a22dc24785070a1202ac3888151030e28ca2a4c43308620fb463c870b0a92141c73591c68fb71cc429e47d98dbe4bda3e8c6d905651f3645488b68f9710c451e8a1701e623748818a8e8f47123408185068f271b7c461853e8ed724b445184948eab22dc2834751885e10c426b84c88e9b294c1cd899a8e734cec247472b949e170436f47158b8a17044d0471393622a3425489848e1f00ec385850d02a242149bc89a08e1b446c46a458989a217f2286c50d0b121442381c2090d1e098a37ec29701b911b687f846d21d51bee23e92bc83eb0bc40fa46f984de0d5c6998e428dc308146bf46df886210cc43b46d3881a503a366cb1903ca) (q (ReplayFast.packedGroup 6 0x1de42198431192e1ec42f4800b13fe0fa42db84310446123c0558697039a174c547879b02de28aa111c5b70ef210cc218933a83ef25d42b3897082b329642b38a52801b1ec42db8779086610c400681d119fe0f0c3858c970f19003600281150019048e0b792b327be01ec0cb808b036504562b682d6801b4d24081400b8d461eba002c1870016001400681150b6e1ec43c3877b086610c40f381e510f6258c471881d0bde42042eb84d512d9045608a81a70b6e1ec43bd84330862079c43d892502460f0c1f483df0f1e27bc3518a4e82471ec42db843108661dec43d88e30bde22740f381a7039a074405580cd0f9613545408409213228a208ac77b02a24d240b881f70207079c52940e387261212006c00d001600140c3810302e205443bd8433086207941748971152e294c8c791870fee2a0405580e282071dec219843127f2299c84080930b62175c0558a8b01c721ec44e80e2801b079c002c00b030e00ec0028a61001a078c4bc400d8076003455687b308162a1c40c8103022a1f6ca118a92822b00ec05580cd02461c3a081c03b02de05c4111400d807610cc21893f9230e0e6ca03815101562a4c54387ed0a1222f445187fa800b00ec0c3800b02062a843bd800d000a10541918a93022a25e40f6918f102a08ec6c6815102b24fe41a08aac822b00ec191877b022a2ab49fc815126f208ea08ac03b06462a4c3bd8433086216f4294876310f6202c1c2816f25824f7c44e8a87015615fc24781b5022a06049a7423b807610cc2188a930fda08ea242c3430afe1d1c6d8417f90f6280c44e817e83ef10cc21885bd238e10cc2de850882471a8c501400b830e040c01d800b024607dc24284991542185453044998932233452c44998b6e1de4219842f0862177c30a933f050a283436380f32462133a242caa50c2a299a0fbc1f70076079c55641f780761de40f181e7154225e40fb8819087f177c01d842f08624cfc1428a1b0d8e03cc36f88ab099d102e01d84a92582088e5498409145907dea0983a30559048e081818700162ad40918a8d03ee261401d81e5156107de01d8ab10b6e1de4219843103ee29ac43f88d5114622ec11189010126174c0a885091535088e01d8ab10b6e10c405580cd092a1a8c50441f78076079c55841238206061c0058ab5090e048c389812300762ac419181eb14d5048e54d81230e224b045194123953600ec55885b70866141c45d892b02464d24535400b8816292400586b91519002e205800b047a2a0a005c3ed1d7631e452485d900164f24a16400b8e2e1904305800b0c1210bc3a1828500aa07dc87490e321121cd450a891d218a21bc19d82228817121c01d8433086229241cd8c7906861a843f6870b0816141c45e88a3091a135455081f51561102e5478a9b03eb1b641424187830e4d244cd418780761212081c1030932266c0c3840b13621dec3fa872b072606040c68731132e101c0fa440b820612644cd840b030e0de44cb818d087e1de441689ae893300ec081848583ce26aa0c3c103007626ac2d989a30b6a26842db937d135d040e01d84990e9a061c0818979090a0e6c3f6448580762a1c24288a901d21d42242c5d90862227445b84850a921fea242c03b086605440b885091525040e24c874d03ca061c4b684d527f205440b889712306040a0c3c8051032138c0c3848503ca258c4b687b709aa10c42f7941f11ca254444f83e927e2123a242c187007612144bc470f88621dac8a54549807602ac05981d507d2280a0c3c4e3100a206401d8431012602ac0c38979150e152426b848e8a9300ec1918a930866228445d85070e161c446f88a2c830f138c04980ab100a206421881e512da1354247889f119a23940c385ee89c7201440c8779086610c40a881710a92207438780ab103e209c54084e30e71209e40f877905d1207e01d8a93150e135c081454982de05c43b1817102de1522387c17102a220143bc803b103a1c3c54382e9150120760b78171007625e44b8895d081223340c3470f87be05bc0b88151103200ec21981e5152628b42848711117624ac3c5879114061a84387480592fe00ec0f28aac8e9b126401d874d06460e6c8d09423100a206454585b51559206601d85b70b822a1a402c0ab007610cc2188805155a2a1c50187790d4621ec44e8494900b02ac21984310bce1de40f3887b113a1f2a3f9c191032a01ea3f6c03b0fee2a4c2dd8a868fb700ec21993df039a28b41f4871114061e4e283920f0f151d3624c8433085e1e4c3f9874d0fda1f6c5458805012602ac40c853f1186227c0714819831a4614521480582a20ba43bd88cd15691f6e3f987f70866461c9fc942d02a21ad428487db116d1fb63a684990fe61fdc3c98431152e1fb48c393f9285a02ac35a87db113a1fee16784948fb710cc2178431118221ec3ed853e8e9b12643f9874d0fef16cc2da8a808e9b12643f987930fee22dc2f3843327f2054428481e70e991fde3f98793086610bc21888c110f614fc3fd87f703ce293a3fdd1870bcd1fde3fb93f90bcd1fde05581510d6a1f6ca1684d502062a5a3edc42f0fb51fce3c9803b086610bc2188aad15262a1c8c393f9285a16ec35a81510a1222dc460887b0a7e1f6e73081d700e635da3c9c03b086610c43bc879322c24f7c25f85b1015621ec44e90990f96) (ReplayFast.packedGroup 6 0x2b5a010c3e900411c567a9927c8e1f4d241aa463798f20d0c3b386db0de9182641d82010c6d0d56001835503c61caa1aac70f0256000c8c382130036027c0f18a490d4208f48c380ab196603a41cd8cbb0b76279c44e88a91d6e08f41f68c79287248fc52483430a2a161c3048cc706aa17f43d085750ce63faa37cd4010bf91aee1f586bb044a472438b86f8830708ac0c142598dba096499f859304a61d0439d86af067a3a6a313c62705a51b168e482308d8305442d746af84624dda328c833078a0fd41338307860e41ca069c0d300590b8636086af05c504ae9a4812b0ec50b7e32886dd08221a444f187ab0e760d8a095c71500061ca4095934905be0b842a885870d220e54305907b0eee1dd4393834f06ae1bd427386c516d609dc3ab840d27990b865dd82e117bd182e348839520f61ddc30587748bcf19cc3ab42df8bce0b7a095d3490006078c09544338452023c814412b8e2a1ca43a685870006044c08f812b0bfa139c65985c108fa07745c8940b07d246846378cbb0e22123c44e88a3115224b475b87910d8e10ca248c3950d221dd4248877720f63b246bf476b86c61bba16fcbff05be305a38ad3490e2a1d8e00181e319891d462da8cde8e2b4d2439480030e2a136c3958cb30b0e1734a0585f918de17f42ce84d101d211f43a88c1701661f5c385871124c232ea3a8cca9281631bc2e685870e2646841b58697088632ec3888fd7215e01bc033807f03721d9c02f474d8e2a1ca4001874d0e56000c2e68cc7189e161c2fe80e909a2139c1aa8cb31d6e170423e8df51156305c44f86970156123a3a6c72900061454395c1dd17211ca69a4870e8d1f1a3c0bf943e8e1f1c3c38ac1e300051c4e1f491fe8e1f000c0f28cc28e1b090c3ba47098d7a374a370c6910edd15863c191d4829f053c0164005800a15820a9c00502a51b7e00287ce87bb00143e0428387ba0a0a325c5bd0e221e42311c2dd04ce188a312d2db17d23f42305c39d0ce6089c3ab45e785c24a2224cc7b10f6e331a0bdc5872719000e24c8003266a05ec2f38b2b03be2b241cd9187149208f450086a71c6e18262c385fd236e1b9c88390eb098a3fb20bdc00309324cd42f38b2b083e10740ef8ac9230e50e41f68c79047a48fc71b93f906860b5c8db868700be06a484e40038932161c30585e71656000c1b2841915c21a4485f82d70eea430497184692171000e24c85870c1618242fe82d709ce000c1ca8ae08007161c00190cf02f6191c2298fd08c1718245a685e7165612643d98515169d18262f38b2b03be2b2205bc0b7219d179e215839115c1152635193af09c73b843f1449996964d240f38b2a892b1b4426a92b089231a443708774887f0d5c16a44338d421bbc3488e7286a701ec1a9443189f60b8a217c205277504e604b81388817025c0db440987d60a24220929d0c8e1e5a005c6470881001600281e100150e163b7868d0c320b8a1a0c74510ea1674174925d23b61b6436a833d1d360b8a174c2f925590b9e2bf8bc706d21c8c1c6833d0e8e1dc20fbc77f1bfe0da41f387230b2a164c35986a9092208c41d687090f521b6419e41eb8b0a0e340158d590e52192c3b887770462152c34886d50c4a1a52071c0170d661aa402ac7470e7a0b8a01dc6a10605003636a8258801700ec9a48a6103be001601d800b000a00345498055154215a453b40558076002c0068a9300aa2ab42de877901c600ec005800d1526015455685bd000a159421984310e2a14a44928937269229841e587b30f361e343018a2d0e161cc41c6877080ab002c01d89ab047a00ec005800d152626ac219842f08622a1c3f6942d03ee2a841738ab1073e23345168c79149207ac53087170e3e21ec730805523b628fc0c683671b8639140cf93f885cf00ec005800d15261fb454389ab0e2a07aa0fbc00d0fda002c01d8a87152626ac0f58715156207d41a141eb94921a8463c870b086610c444e88b7092a143c05581510051061e17385ae82ff0254744808f005905660ca80d4801b002c01d800d155a00ec00589ab064629840f1942312f202ac3bc803b001626ac2198431019e0334543881902fd038e21f8ab0801b00ec005839b1355002e0c381e5001a002c00280e3152e15b453d40e3801a00142b281e727f2461c07181f702b21ad41c9808b274a07aa071c1e705d2038c4b142e9a30e4fe400285650d6a022c0cb81b9072a0e4c4e3423b850a19b41a141eb949210bc8c38a010bd643aa06ac0c501aa00b2006c00b07360c8c2f3400b801a16dc3bc8005086610c464b85eb0b6e002c19181d107861e343858cff03ce29642b58a4a8017002c0f381ea801717a42db8779086610c4005810381561ce2005c5eb0bd208ec2db800b28464f7c17481030ada1e6c5134103a84627f49b4810285d32a6c5198a0907d24f3c21987110f36483c28742238daa08c20f5c1eb0446177c2db8779086610c430a8a53149e175c9608a2310f61d0c38888b70a1e054492d914284472a6c2b68a7c83d705644668aa90ace2a6a006c005001a07ac11185670f6217a49a481e714a6293c8d0800b13dd088e0f58567044607940fb83230e19088e8c780cf03ce508c52941eb8f62088c541823b03d625d48c781e714b107ae0f58a5906464b04547879b145508ee2db8779086610c464b42238b6e)))) (q (q (ReplayFast.packedGroup 6 0xb6c1cc4859a7763b4a314c26f10b218a21e9c38907a521661f48713019a07343fa816311ed0f4e1e9816510b10ca605f83290f82022c0dc497f8ad232aa2d0c4f30b4125f62b488c90a8123ae1fc88ea92f70e043f981b892f30bbc1b38e8492ef06642bf81b886c31614a1181710fe606d2103c2271d120d841be820692eb06344454973811600b2103c0f701ea081c01643d384de0f4a3fac097026905ce0b2817300590f4e3fa83d2810f15e4043497182ca00b24b7cc19016a2e4a4b6d0012706194a4b5c4d305ad25a607493d492cf1a8c12a45378a6e133a4b2c4f30ac5258e270844d08fa27a4074924d0991258623e887f0a33228c28c495d88da0b5a4adc26705b650424abc6a312ae4eba3ecc6d101e61f624a5c6d1129513a613382db09d125666cc93ae92af26fc49649558b7611f4269848e89d31b4427443d999ae0f6428d433f867e4d3a4a9c68706c61e5a4a8c6dd04a61d0459b487390e621f20a0c47d09a605024a6c0f324e1042e80f84f3021512ae36384aa929703cc4574949830219624a3c8130b2107c60f89264927f03cc681492989a64af217dc4d311b90a9e98b82a685970b2c17d832883e301fc33641aba61207c40d549238ad243f2336c66d24fe0b4a159c7430565247e34682e291230da439183e71a860e1c4fb85ff112123868ed810d11c207ca48ec44d19111b861f3872306d20dd417886b30d5237cc1a686e0923322441b4489398aa224ca0e49158d421e42489c499198924461d78ee68d8b003410b82250b26472436287170f52243e36c82e285bf1b7416f91db1a5d24369a38b948c671e042088cfb04de0f8c06c937b01ea18cc19491fd08490cbe1da83a7065d0c06180907281031c8c0404907942a10aa2bac57514910efe35986a906990dde3ba835d06b61a443438c1e83830ddc1df81c092071b1c36b8902920b241460e87b7186524163da87b11835240e3d38423228124061e383c515cd23f63ae82a891f313ec95644b9914627a2158c8f50f6e2eba122c6db1c2908de11b82d2843310340de83e904de0334122837705620a7c2b081cd06c6012c25c821891ef03d407b802c91eb2e543d88b9683830dd40e048f3827604f401e80e089c71a8c27144e981e613a2478d219127a22c42f784d905ad23be2b6867a812746341d790990bfe0f7c06682b124b2024a476c4030ef6490a474c26308b611b2470c66f183d22461d68df290b7216c2ac44dd89ba2242447c0e9111d213e03e818e85c30fac1704315862a213a1a9c01506a5019e033926a8b231de42c8460989aa4d52023c0470c11237e2e693b290b30f8c42c40218712008235dcd430d750ba639f82e886c309bc1b04359881a0d6221bc5c7086d07061f181c091b7135426c8ca491b332bc3d88cac91af33043d88cbe91a7324c9d78c0c919f2d6460e48b99bea306a2bbcc530f623152071c57701c60c0a45ad1f505ad146e1e3851a87a70ca48b8401f87a60bbc00f4107820e486244bcbfb0166312a449d30518a9224626a8b2684372f1c39382e28053086c02580470051223e0798b08911b0be41714885882e356a3fdc7fb0edd124617e84908c0f116c30382a0887b173c21e852482871e040a148718b264a12130d32104c121be021803f0a4921ae034806d26c5216e121855a90a3199c13042e18e7a0b822d4c5a90ab91e5e73782a485c31d1c3ae82e08c8b1dd4322877685c30b843cb45a9a65a15622d3c5a90b4d1c1e1378dbb013201046c5405da0f60172322c64900a90a7e1528645053d169e2d387070781213e01680d30151165e138859686330c643c8484d996e1ec465c484b8d220e54829484998ea1ec4639482b88ea3caa313c1f5001a0b8a107c26f07c64c0c1508c250dde036c10786268c8f1c9c3468776895f0fcc1fa8af8866711043238332895712bc25545b988fa135426445538aee13d42ef87430aa620ac25545b38b7216cc5c7482d8aba20ae2ac819722cd20a691582a2904f105c348861c8e5f1cbc3b641d587d2034c18a816d03a91ca63948ad4891717643a3848a903f011493f852c903b2ca4597879b1615205640a88228553165415448198d3e0b8a40ad38119fd072e87781cb21c120161fc840326bd11b62368f388ff7183c39747f781861f0200cc19900311fd61c48205011e50aa3e0c1970f81034e06180d28fdb065c2ad806d03651f6e65b8cb10f3631aa11dc5e304761cae9a4815a870713d42e78382847708ec3ed936503ca079c395942116611f6e1f4823b21860fa40f281e7228e2c9c0e88b29047e1d5c5978b0b0f9f1e6c3e5c92f11620b5c26f91f48f83064c0164495880203cc24a47638326058c0da47579b3a1d5a248c315078108ee9a4871303ce1d5c3b181e50e562cc42aa8b0b07d207445948afb0bd617b42bf82850476504c59783af0e2203fc07984908ec71c4c3ab876284771c4c11d476383ca0fa40e89147047e1d8c2ef87430f521b1c0f38afb164e2cbc5948b0b0f3603cc3d7c4d508fa4dfa3b1c76303ce2cc23b1c1e715f62cbc59484e5161512467fa8ffd0dce1244721475782de4acc9ef80c3005a065c256c57f095908ee9fc918702c6030c01681970e8608ec6d6474d88061252395c79f047e19c22cbc0c30152165c34b46718e561edc338472b96621ec4597472986ce) (q (ReplayFast.packedGroup 6 0xcfc163401f830e309c0719099003e30620c3c0e321320e7c01a80e3073e0b0484c83d905ce1dec6ff85b106d21a841f38ebb016a007c661818719790f665c9801f17410b0607181f719c6426400f8cca856b0a3c33982d2846f06c404b8df681c74d240718237047a03e211bd34901c6306400f8c2681c74d240718c71046e08f428c4237a69231c400f8c7a84630f3413385ae81c708c42c2801706061a849be848107b23aec1d383a3077e038c1cd9349058232d46618c9105de08dc628860b1da60bac3638d3a846f0bbc202877b079a099c47683ff046e202c15a927085871b441614231846208f435c84eb1ba60b3e9a4805884630f349a48231059e32f465a8c9105de106c5c9901f02ae200442a88bb17c216ec9a48691072a4eec0fd831d0e161ddc2b2857f0a1213cc66142cf84624d2400f803504520b3c41d423184621dec9a48409197a32d45f0823926922e4c348861d0216330a204c23905834d2400f803484634d24204823d058200362ea86b90f2a1c5c9e483a30d7e00341188dcb05c50b061608cca88134d241ec82590682102465e8cb518a2324420080f308362e4c80f87fd101249c40ed8cc3030215fc3a1941303ea0aa41d683a300aa464a20dd34900524eec5f04409a692007c62c82cf00690f669a48ccb003e338a1ccc0f528690bde17b81672709015635486b3067a015447c43879742134c5ce434785b62f2218dcbcf05de2f5a18bc38707c227dc391891885d710140c6873324823842170c09722b909c61c08976846f30644b792de80530fb42ec93cb005107f6412827102e5032e8f7927080bf007c0ef82170b62164c2ca86c526c22dcc5ce8bad09a611f436883f505ca102407992bd115e2ea420f8b770afe0b8441690ac803f007c02f81fd03be08a412c80cb175a2de43bd8dff05ce1cb42d88ba9174a23145ce42298bb20fb48a1918706861ad436d80f7046d07f60ef82ff00be007c0fe83671da608a45c241fd85fe07f45b08433012e4eec34883952052197c11582eb0eee41ec324833d069d0bae9a183988583077c5d641fd8bb20fb48a19187068607f431b86b50db604bc11b428f801a094c99f859305d507f61cd942d03f908a62ec83ed2286461c35a80f7103608a42ba405f803e017c3f88201812e1a44a1f405f8bb20fb48a191870d6a022c07b82330aea04f200fc2c1003e3184600877b00be20ec5b985c3016a080461e836905ce1cb43508c5d030e316a100cc47180220ec5b983c705de0d9c10080e318b6407c0ab880110aa0c5c0fd83d88403311c1b382ff180220ec5b98c610ef631740858c5b0b0a005c5e48c5725c6025c9dd8691072a197c0c7405f84722602023c05f083611b200fc31b003e077c023418789e62582023c4ab05b6011c5bc83e7071a3aec5ce92c316c2025c348902908ba017a023d187073e011c9dd8bce81972e141cf8c66803f0c6c160801f019605263bf81bd0bb20fb48a19187149231e414c803b82924c6200fc3c505fe0c6c1fa82c105b6099c0c385c3016a00ec3bd8347051e20fc1008bd705de007c96f86a106062fba100c395040116be36883fe807702d413382db078a0fd465182ef06ce16bc00f92df007633a22d7cbf5072a387a167c3c505fe17641f69143230e31e40a880ab008e1c2c9dd82cf0b5e2f5a32ec2cf0b5d061e0c382ff0efe104c32e81bd0bb20fb48a19187149231e40b18299269919763bd826705b60f145c282ef06ce20c43f44187878a2eb465185d907da450c8c381510156061c167c26705b6215c41b82cf05250c6e0ef831a879305cc0d842c388fa1dec2e1815709e6506443b88b7126e22ac3d384cf0a621422100c09727761a447c290290402087416186ee868f0b6c1e487ff0ca2072218dc2c106360d1a255cb6d073e301a1a3c2390dc22de211cc5d907da450c8c387f304721ad218dc2ff06362db42ec83ed2286461c02386b5104a2ef211cca490d521acc1a1838104710c6e18d8827175a13a420e8346877f0e0418183bf1ca50d1e17f82db068e2d821ccc18f17390d1e1c0809720524eec348922d1e3208b432f919b109e2e7218dc2ff0bb20fb48a19187008e1ad441284170bb20fb48a191870d6a022c05581510736292463c86a10e16335c41a88bb17de16ec5f884f30a1615944bd4239869a08e2160c341058230041e38981188e17641cd839f07da450c63c918718b6453c61e81510e1602ac177831b10ae228c4aa8c5685830d041608c0f019617641cd839f07da450c63c91871856301c0a8870b01560f1417783670636215c451895518450b061cc8341142212ac42c81df170a0d9c177826705b60f1c3cf87870f72250423e80f3256e20c416087e9108221143be8861102222941a392710e6a1b3c32e84ce9063087412b8b6089570b6c508800d0bb20e6c1cf83ed1492450c63c91870d421acc0a8870b0156335c41888351072202441e88551102260c63380f324e249542558c7e930716bc64d895505ad0e661cc883b1303077c5b9483b873e50e463c883b07b34eec5e4439986820e641ec885983ee14660ef8b7887b30d0450883991aba077c07c8b8505b6099c1b382ef240a220c72087f88733461c9fc839b073e292463c80ab008e0544350870b10b20e641ec8c0687330e646078c2b0b5e11f428c88568733) (ReplayFast.packedGroup 6 0xf04016431785de0d9c73e42e78b0a05c42e992610a4a1c94989429d88fa1f5a14ac4230eed094616d836711d508362b38250837f159c33d405b80b616c48b081bf03ca2b320dfc1e70056016c2d89161174e0c5c2d94165983a1a9460b40e189d602a206ec2a7264a46b407040bba5824f7c71b92ed22c2164c0b783e5071a10441b98dc7007a037404c8275041a24841d9940c80b70e3414e877900b64f7c05591610b2605bc24d816507620f9405d81e703ca0b9c1ac8237267e04440df8401052a2f6a1acd3df01560ec42a48b2685cf016c8b085930936059405d81e703ca2ba411b933f037e2ed214ec05b22c2164c24d816501760b9c0f381e5165e08dc99f8be3037f4eec04b82570d2248ac22e895c80b7059405d82e703ce078463b8b9500562e3c15e8b910ace448c2f180f918ee4eec04b869105ae016c91584eb17d5016e950805b283d05969fb80bb8176126c9a483b105ce079c0b2829d046e048c0df8c15196232fc6468573197506fe05d82e72692059414e8123046e4f7c05583b103ce0d6422c81bf0d4a159c21f85ef09aa322a0dfc1bf19651166606843f182d0d66649843f19890a769ef80ab0762079c0f28b2f164e2ba40dfc4e30539059624d83b103ce07946668c1d166232e466081230c16331a05dd34903ce078417f8c77172e00ac5c780bb0222009c2b388f08177079c0f0934918ee00ac5c7838d172e0b9c22c84eb015206fc0b292b3172210fc5bd840d07820d640c885f706e20cc40d8849f0ded02a605487bf01ee02ec9c4802c88b3079c0f092a10f962432173c1f7073e22440f381e118ee2e5c0158b8f05ce10fc3708b7a887f063422c42e783ce07841738b9086570e2417882271d1236dc382802d01ea2622123c20d048a0dec1ab843f05a60eb4123832a86e705bc1f281bd05e210343f8852a846f0dcc11b483d982a159c60b42b58dba0ad49bb483b8dba1bca41cc4110dba4ef46998950906f32cc2b38cb080331d2c00c483180924e02415cb6b0ddd01be0378e20900b4ae41694483a7be4b049768e3703350e5e1bd93268183235c3db8396815309d407a8483018202a2400c8d90f6e1ed466c47ff86ae1252158c2b10f6a23d21cbc7b519d50d661ac87270e360e5c1bd833506ae4c9a3fec46722251fce2ca93a28fe31ef41cb463b8c762ee23f4c18d0f8f251c269429584ce4ebc1ea86a305291efe09e813b011602ea013d099004d1ee63488776892b1bcc37a821b8d0e0cd2013c723004e086c0f38355196610041c681e117220f941cf816f097e4f7c6628c1701561de413383d50d460a543c5870b27a61f1c0fd82ed25310a56492892d0ff220dc1768ccf0529086e013872303ce15fc10d82e7092a1dcc09181e111e91dce0f28670892b15fc10d87730f72078424a8b968f7307942bf821b02461254598477383ce0e0c09192a087070794593426188ba216a013c02703ce07841d88b90804f009c6b081e103ce0ec415e88f4830f1a4413086f4804f1c8c6b081e103ce1df41d88b950ee615fc1c18b7b043618d45cb802707aa486449b893b127a210c40881868c6b13ac31a421b978e1d0c0fa82850daa086c171868d0ed90ec61d8877da58231da391c11103ce4d2461b403380661422088d3490e461de42db81e703c207945b88afb09364f7c25f92c1024631340558bfb1896313c2b384f30d4604442f68562862f17fc18b423785e20f940b793df0fe608da15ec38d03ea0af414286d504351dce1c6857f0e96066420b80970d2236a49dd47358afe509215ec57f0579048e2bf81228e47079c0f08c53073e2dc237ece3d01421bf2384cd430dc11b3e0748afa8d8b1134886466184b6198490f446d8cbe11b235fd3210de11a9647188e51266249c3e288d319151a562b3856b194d19ce38583750edd18de27580d1278612da31ac0d10d7a4b642f9462f89d6497a015c38d005635642c2915b012e1a5222cc7330f8a3f0422c460b8ace04422b9c29d230215ca2e7c73f1cbd16be3da87b7190d15d62758708896f13ac06886bd0c5e17ca19fd165034e0ab40b183a51b6e0cfa1fdc2ef07f641cc25b451b89d6033c09d44d388024c1a265c74523b61dbc36a86d9084512ae36e86f4885313ac06793c288370dec16844098e3a1dca1f5c1bb0e3a1dda0bac5cf02e90f9e2759256829f02440d4814e82a7054c0e443d9881e1d141c083c183223ac2172c3d10e2216f417284f30ad24e9a148c3d10ef2249c148433f805a03d471442e58e222f320ffc1ff0a350b0e43284f312f90b061208f2c854f0054008819a84db2e6c0b8826c85133894617426d87de0f02120c241105643ba120c46f08e23cba112cf471e8a11a479d404d809a1112071c79d0f5616742c9875d0a4d017e94e82a6803f007c144801f07d6017c84c85ff122210a202fc01f1a86007c9b080e30ef609ec3c382e50d76089410b870b0b620b04402805f18a231c45c98c91196a32f465583cf05de055c23e86d109a603cc45784cb0f7e22ac4a18853113e1f9c120831d091a09b431a86a48583007c35d82e526c2038c40f840500be31446388b93196a32f466180f30585017e00f86bb26c2017c01a40e3803e1b1407193491995038e00f8289082a007c35d86c500be338a00fc0e31ac2007a0c3c4050ef6099c36880f30fce))) (q (ReplayFast.packedGroup 6 0xc41f682530dba0ad414786650dea04bc8c3403183ce00c2216c47d209d00c60bb933f0b264584314859d27d217dc94788db03b200c46398c6b180631b43bc82e788fa1a8c82741d985ce508a018c69511b60b5c22693bd04a61cc436e84110a5e00c42888cbf191a03940ec81d70ef20f4417782d50a86099443e88ca80631134947933f0b26094c398879f09e614f446188c7113e144c493889b0faa00c4388864b0a161a840a8915f107100c63dd8cb7128a25542dc87e5006211da0bbc1e7045205dc9f488011092126c96081038182213423e928f09b213cc0c78ccd18ea1de408193de82ef1b140bb43c3834e058c054417784524fa4297880103e218a44828207018207442c2828102e2508c1d183a709c612740638133085a05da103c84d08fa4a3c279818f199a1de43518c970c95063e279847d0ef621dc45588c309e6159c0a0844d0f4214f209cc6bd01a213ac296820704ae1a4435f813882ef381c0d94119991a255464541078b720464304409383ce01140bb83e9055a468406681cd063e04fc5f4813501ca134438085b10b2616549b08629097e0b5c049810710ea063c1f3851111de47d463583c318dd14466588c8d197611f446e43e78e8615fc4168284831f32dc65f8c9308fa15b446e90fd0afe3312083c18f07ce15b44778723020e31d21f3ccc1189a1d34658418f999a314c3a68cb6809f1af406886371a92013a0bbc04502ee025c12b83950d2215d42884177a692448a023c047031d013e35e85f307ce18d406884eb25f6474c02781770b0a1692296c6bd0be60f9c06893028a43079c5cb4511a4fe23a416b432988963be20a3c7f5072a127417b80c9028e0ca2271c56b09c500ce2dd803280bf4b6c02f44ff8b7a193a25bc4a900910f9e25b83e689bf0fdc3054237897e08da236c73d11f110263918c3c804f0bfc013432d85b61942004d3c30012497a000c001081109c667e835c82cb2d5421f8b22808b4d24022411581d21a12022c1e7008a016c6018115182611b41388c1b02ca01243e78c1482cb01140f38c1704e2306c0f28ae9022a304c2da805b180611b416b84df0ad623bc2f78c1511c605c414081d120b22304606816507460b9c0c684f10b3a505c2a04271808a079c08a8c1308da0e6c9fc918709fe3052022c11503ce0114196827108ba1a8c9d7892d114616d426e939889f3079459444bb8e22141a22ec1e5165d0cb6236811508ba01240f3832d0afe016c16b8bdd012e0e5417b93bb0d22127432f871d25c206aa196c0450976079c138845d0afe016c16b8be3012e0e5417b93bb0d22127432f81ab0aae0cb222ec46d008a079c22e84f905ae137ca0f85650ad632ec0b8849d26ad13e6022845d09771f2c9d7445d88da09c40f38cc508ba32fc0b88585093a2f8a22ec04505ae137c8fa83c391c60c9626f84f30ace11f4226845c84e301140f3846d07364fe48c38151015609c40f284f9165109c623693f9230e02ac0a8839b00b600a402281e727760b5c1e18bdc84731f8c9fd84d2808b079c08a838300b6079c08a846d047212ec2bf832519160664296804504e20b840358885046a46d2192c04907fa31ac177857f196e1de41e687db124a1fe41338c4b17b60bdc192849d032e1ad225dc1e7022a08e465b846d00b631ac25d8c8b050232c441b88db0cf512ee0f38115047211b402d84bb02e2161424e8bda897732cc0c68c6b07fa32dc3bc928f19621f6c41b84f3124a24bc33d8879101212ec0ed423988da4fe48c380bd02a204540f3839b287208e464585110afe1f0417b8bda8a2304540f38cb125ce32cc41b84f303ce0454236818d087e32e412c8c4b18f2134c3858dc1101513fe0a880ab09f30b5c1e1c5b509be15b41e188e50bdd0f0e44f85130a410d861708416809305c441190590092205218ec5b70ea10a061c0836084fb178c051d3f902c6461c2ec877f037a29241a185e10146186c27f411587860454106c1e703ca2ba208ac1e708da45941e185d700b607945858605165e144408a80c5041a2ca40b882d7072a16140dd81b5011e1f0415b802d09f20d52106c2d709b223ba08ac1e5165e1de458585d7284641b40e9881d165205441d283a3124a24ac3888855041a0d541e685e30afe153436683fd05de1fe418e828104fa04547c644f98ad6138c27c84a50a49181611e846c8bd30e8c74f4511a5260f0e23694070952079c5cf82ad074e0e8c0d3816302a24594067805b0786300c60d8c150f362494497893311621a9409b88f717f6486460e8511282620f21e1c46d280e12a40f38b9f034e054402d86e108521c145e583c30bd22f74288c7110f36483c28843c38ef2079c23682ad07860e8c1d284a917ba19ec3cd8567124a2f0c3028bdf04ce15343fc82ef17a11c16236842903ce501c5f146e188da1b1615683a7034e058c8b280cf11ee4654016808b02691a9626888b4826f46544b981368c1710142008c5488db31dc02d82d72246025c12b93bb0d2249fc23642f7812e46ca0c8c19105ed17de27586dd04a61cec24a45738dba161499f859d0b261abc346943b0ddd15260798ffe89c7136436244d5870206540db445d9152230422e84c8893f1b74255883b0c721aba15ac0d9074e0ad222ec1d70a7d11660f381e116e90ec60f081e717210d661c0923b081a) (q (ReplayFast.packedGroup 6 0x62c0954261a4ca4b8c30d87fa831f104412986dd0a3e34cc39d833509de063a124c7431b9d08a61af835b034a46c412f4207850a1b540fa85df0d1a10c41f341e1a3b61b5431683810e8a103c9de845506ee1a344464187802e2c8c3db8b188233178c00b80708207079c0f28afa813710f48ec87190ffd005e9a481e70136046408180170afe4a7c12b839527761a44115907b0c8a0cf4308834e802f040c00b83b08293116c0d5411983c2061c081c09b0452078400b89130136178c2bf8629004603061ca93bb0d22025c1f540a3879a046204dc1e703c2028c413809b029215fc8918257072a1a4438682f68137078404d81870146209c2bf81e10bc61c042ca859304c2095c011409b83c2028c41380c10136178c08140c183c2213448281e1014615fc40f857701e6100400b8027040e030440588ab03b618240c086d105ee2f92051c1e1002e09242f180a30761092624c89130f6a33c20f0c1e10822063c268942104b217dc99f85930b3a0b7c0f38017198a32cc60b86a3002e32cc662831d076207648b08cbb04fa4e6c32541e1802e009c0f0845903c2005c013824900aa079c637424983c21c8c00b8027049109f663787b71901092600b85e503ce31cc63787790afe177c3a1828528261b1c1d180f3055a09f4635855d08fa0ac20f0c017051e07841d8805583ea504c1d683a308da01548e1862683c3079c14780170762155404d8017051e0ec414286c728260fc42a987430bbe15fc2f18249006a07845c78b9501e611f430488ab116614a440984f10cae076a147c017004e0a3c9b08343005207d49dd81e717bd0a3e00b828f0aaa18b48ed88750e8a0e0436386d50b3a164c2cf83850e021c2c15f81e7189e331460b8cb301e60ad215fc0cf09d648740d342b58f5e1e2a147c017051e10a415683a303ce504c5ef428f802e079c14784b702e2161424e8bde851f17b42f285eb002e0a3c6478c431926322c2bf85df0e860a1413e87790d8e157423e80f3056318242789230851f0bbc1478701019a0fa42ca8593039a05441f38c4f196632ec66284010ef20f44388850d116e22f43fc88a304ca49449cc428f85de0ac42bf827d05ee0a3a158cc4f196632ec6628c170802099c351877907a21fe4492864a851f2f7c2bf85df0e8607d414294130daa0e8c13e82a90aba074c27d80ab05c61a343b6870b17c62ed414e8bda84fb504c1d185df0326065c03d81d30b2a0f9a136c59d0d2509260f08b7084630bb469384d283df0afc1a54033866a00ca0c7d3bd0956127c13b869112a1005e9a4801680671bcc37b80318daa247a00bc1e103de005c39680311ac2188401987b5171a063c5c74033806200cc290401783ce09242c281ef0ba2085c2978033077e005c9be83030e42242427b85e704ae3aec6ab8031074e0e8c168845917ca2ed45e1823117a109260f782490baa1ae43ca84eb0062374c5ae85b30d2a2f74279870b0bda11640ab8653116e22fc4039001015612c4259934108f6369c43d424983c200c42d98033171a2e3c5cb818f831e2e2a103c5af109107be0198031030f07841584033806609641a080310bda079c0f74033806600c40c3809b8136448a0c3c5f709d6448c12b862f045a0c9c9e1409b89d6025c3178395030d00ce018820700661b7404d82530e764ef416f84110f0216140f5857307de09dc3de826d12a2052c071840a840f00c4019854f03ce236c0f7c5eb03c22dc40c58b7a8067079c0188ba30bd617b495081e1172a2e3c5c58779030a1e242164031806614bc2f18031119a028e1cd80a2806300cc1cd80310a5e09f2018c033073600c209bc3c5230e4fe405581510cb900c6019823d0bb2085c63c870b00620e7c01483412776079c09b869525ce312c6248185189904de34a92e7026e236c645818b81e602b209bc69517b206145ee41198e221a8c18c41078ef21c4495340c18182333462988ed192503063bc87b118aa490c64a403383ce4d2401985e30182040e214802281834d24019880101820bfc24d810281834d2401985e3018216140b8849d004503060199349100215ac947884d006214bc06084f302320c7c06683e9026a073407281510a121f340834119a69200cc40080c11092081c48241118e221e4a019c03309d6033c46684a922ca10a415681a7074a0e8c1d38163026e039408c81e7022105de3a08dca82231a5408841198702476c3a28d6a8223044426c8bd882232f44056c18d24e2203416b87d3089a128446e403383ce233401885ed00664f7c24d8237022202ac16b852f089a03cc28880ad113a04640c6927123de10ea019c5ed119a00c416b80330b0a0a040b8849d17b62f0c1248bd0806717b42f588cd251e00c42978033063e1c0406683e90b2604d40e6887501ca054428884f3015a22dc28440338bda17ac947879f006605dc1c0840f23b621d43a2862d0d8e1b542ce83850e16062c6588c15028246a43c5418b8ef211340c28c131896099c1ea840101e6133445588ad0fce1f4c1768d270875061627983250ea905de2978177189a03cc28841778ef202b445b817718d60b9c601417789e612ea056c44d11820c9421d818d191500ce22685ed0bd6314c65b8a650f7632fc60d80f308fa0c944a084f303de225444e88b708ee06140c58955006602b41ee403182ee) (ReplayFast.packedGroup 6 0x8a407e820d189903f6268871101fa2fec6258897053903f62de80fd013a304c65282dd03f108a627386250b9a0fa48a18151045108b657d8b25165215a40798fe6845303fc0f980e9045231346248107189508a610681e705ad083666084bd196107e62b48fda83e72c945938b29020f15a423e85c109e6041a07ec8cf197100ee9a4803a817700345eb403b801a009c5968c5101ce10040fc8ccb0076306416e8267041a32441c080bb284632f427987111bae32d42eb906d03a605441d283a301fa16f438885130a1d02ee006802718a22cb407381f9199600ec60c82dd041a32441c08229017632f40b8858502b306440ac81b48177003406285d70156314459680e703f2332c01d8c1905ba0834648838104ce13cc38885bd017605440b180d51bbe0034289850b0aca454c5f040bb84ce10048a183a5074602ec07ec80b107e37ec0ed40bb8b7a1c443bc851303e602ec2858fc70aca03f40da4229801a02ac6288c1904ce2cb416e840101ce0f443bc8cb518421a8c6eb92df0e220c141858cbd02e23f1a01dc00d03f2332c62883e903a2451c65e803b1969085e00685bd0e2213cc289897f0a0d084e00685bd09e615940838cab09120b92106c40107a21de40c682ef0e6649c49ea880b101e20343f3884310c20ae41dc41f9801a314420080e707a21de40fc8c1905ba099c10687e705da0bbc6488381081e37a2106c00d0802202c41f9271058a378464841f9801a079400683e918a213cc2de9147196a1fa4648874503c249742b2914308fa054408341f384ce0f443bc8833060d07968d08cbc837f202c40685290fa6130c2a240ad8a2613cc38885bd0a1d00ee2de809c804f00ec0f180268077003401d8027082a0bfc58281bf160d00ee01381e303ca00ec2c388df0bfa2cec2ce80ff015a139c0ec8b470c4a079e2b48fe683cb00ec013841505fe06fe28a8093a30e4fe45248299012500ee0068027007604de0f18b508077009c0f1800d004e0bfc09b8b530ef631e45248343047e1c7c354802915e200ec590818d0e660d9c1fd403b801a00ec5714137801a08fc5788c790e160d0409b8b2082cb13442b7410389a21a842b74027a692009c26d800d004e08f466440bb90660c02013c02702062cbc6298cb70176468445c41038f3e0bfc2ec83ed0736461c9fc8103266a287c050809394921aa463c864107da1dfc0de858706861c5c34381190125040e00693f902a2461c05585d9196a2cb46288cbd09e616ec63c8a49042e1c2c3508c19079a0b741338293106a22ec28740bb996e15c465f409397364c62013c00d0126009c466937909b633ca013c00d004e08f4049d349001a009c52486a1047e0e6c8c380ab012614545988cc11972307426b847d0b760f34249890b1125024e0068cb5165a314465e8c1909ae11f42dd83cd05ba099c48b4045801a2fd2013ccc90a2a3332006c1e70019005e1c6820500421a449a581f8801b4d2400b800d0126070c63b4017a692003404980270bc6005c30f8ac0802f079400680452342024c27c91470f0e08ec0958017166210fc58c84dd001a024c3c38045047604ac8d08b290ace451c59383e90b6e06fc2f78b0b11ca05bc9ef852b01561c2c6f3402783ca4d24013800d01262b02013c027020602ec00b800d008a0c8c11d8b470e1e46140b24103804e00340498b2e804f003401340b9866a0b8c34686f080b705c491381910b0a034c6dd84d4804f08fc0224017801a178c00b81f300b6009c319810327be056a013c1f3002e02e42f1800d004e024c0ad816f11ce164c43a839f00b60f8c0e891470e4607940f38b2708ba13e436681f789e61fa2086c745021907ce00680930172005c0f381e5161506fe00681be817302e400b800d0bc6024c0ad40ad81d202b205cc1e70176003405c823b008902e600b8355001a01148a391a125ce137427c856709e619ec2f7845d017223920c3c3a72329040e13784110dba38ea05dc00d0125005e0069369008900360f280bb2692005c338800d073e31da006d349001a005c58587b5162d02ee0f28017269202ec11d8355020607dc16f81eb042613cc0c3800d0e46079c0f9845d0f8e2c9a05dc10303ee4d240068017055e079c63b820d03e64f7c22e8b27017602ac3518723004e061c11c410d881e476c470810d176e1b543488b5f061d084e9a48017168e1edc59441f3a692005c3be4187a69206040c681f3030d040e9a4800d002e079c585403b8d160e54117834d02320d7c0d2825e801b0794114822d068608fc00b823d0d4e4d242f1800d048a01c2006c229045a00349a480170736040c8c380ab27f2084c0508a490d4231e411e83ed0efe06f40a8870b0bda17942f5801703ce2c9c01d882706aa13cc9db422da692003400b87728453005c9a48c7683170e041a6894e830b1ddc3ba839d1afe35ec121871d036d04661c0834d0ee9040e00b8b290f6a2d22056c0f3160d01562c9859d1c9e1a64292400da692079c08c801700aa09642408341001a0d5426e810303ca2c6459480f30ace02b208cc5e3002e0bfc08c818f0bda17942f583950d220924095810318ee03fc16b81e708ba062c366854f23b621d4207874507b2078427c82610b26167c3b78711045208b40c280f3089a0e0c7f7916501aa1b9c8ac84b48317005c08185ed0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c2e080b312c9041e056805b11be16742c385fd09ce0764312802714920d0ca1c918700521a9c3758e37030619b404c818a815b016c46f859d0b0e17f427381d90c4a173428a80270a5e0fa41b586bb228610cc0f88151031e02b40f381f303c61ecc39485c9163a2c7c0838b1a83e7078c5a18b49020e2cf20f3c0270b0e14bc0f886bb11be16742fe84e703b218940f18195967606fc5a340ad832a07940f981e70e6602b20dfc569037d02b60c680e924e2202c407880d0faa1f4c68480ad194d079e646891d191215a487141e5995a03f40dfc44d21c5065665c8caf1982041c666418f881a0e040ca87070371032e07480ca831706ac5ec40fd995a15a465f40d783c62d52053c73f0c31016e006802700b64fa463880fd00b7009c9f4805a812700345eb8bf512b22fb202dc05b03c6003402d8093014e1ecc06b8026814f016c0f1800d014e016c0138b2105de0d9c74280d796a6063c57140a780b6024c01380a70f66078c00693bd16a5029e02d81e3001a009c0c580d7014e2b8a0c5c05b0126078c0068027277a0f443bc8b4116a617040c58af10d464ebc12a8925125a202449988a3270e11f443d8539269e13049cc418b801a17043bc847d234246445a2405b801a016c6488027165a06340749271101e20343ea87d317c2063c66587331a1232aa09bc3950f71016e006805b18322cb40498027026e32d40538be082ff4994333826082cb3c446888fcc814f175c1c084331d12089c348943f01aa096c330817f0cbe38a405384b4826f00341c086a3097224b43c5864b0e1632f42c287770d222f8202dc00d165a024c01383e905be035c6658cb50b82016c6488165026e1c440f24137801a063439982ef080a04dc3488e731da61a841a48c290f2105963638968826f063417786ef0d421e44492880910ba49c46b2834a80b70034013809304de0fa420681370e22016c65e4137801a0fa40de802704de10342b08093026e254c06b8cb508fa17043bc8713234232f4a0c8165124a24541504165a6da13bc37b41379db6089c425835681cf1b74208822706fa1b4c3a782d10ea609d4347837a81270034073813701ce024c0b281e30315060e343818283170034590818d0e6631e4445870b10be4fe442986c082cb009c297840d18f229241a1871f0d521b6c11a86870e92062c16c807f0ced039e0068cc9004e039c11e83430d4e09145f040e7801a332435d8026812700340138093026e0034013825903c62d4a049c00d199209646654081844e1802013c0270102502c0498af702ca0f7c19188cd1876310427980e7187e4dd42038c35031a1ccc074934f037e4f520b2c0812816009c0498af703c630da073c0270102502c049839b187613cc8c380ab0a2a31043bd85870bfa292437c84d10d4215bc61c4093a6920594040940b004e07dc04980e703c60094631409383ee024c040802703c6502c2c38c0316b218fc63540e7870207dc04085870b9a502c01383e906d6451c8d09143032a454c5f481b91b2a039c0f18c6d03ce31a20fbc16501260204a05802716161ecc079895b15ce02042c3940b004e0fa48a391a116221f744918b0c82cb020428a940b004e31d40408515004e502c0f18b1681274d240b280812816009c04981e318e5024e28a940b0125059604085150b0e502c0138b15162e0e6c8c3877b1622292437c85fd015613cc3508165161d02060068081160a00340f1934918a102069a4808082fb36643c64159801a2cb45a98b4115e21ecc4ab409d9a1a0b5a040c027010208340ac83e52582074404e81e3001a1b3465a81f71979056600680270102083404e838d0a5e2cb4590818d02b22bc49ef92c1090602ac5a08957083a05e48194159801a06341f29147168207445a284f30f8d02761cf815881034614013820d07ca05bc0be852b01021c2c0ac822f0472078c0068027041a05f41f2816f0a561c2c0408159045e08e48b085b12582332c04e8cb4847300345968b53168a0f2c3d985bd04961e32117c3e502de0e041789295037a49a49ef92c10df90566006813702b1083600680fd18e105660068cc9073e31c207ec00d03c62c4a01dc79b1689009e07e8585041a0034013803b03c62c12013c0fd0b0a00ec0138159041b237c2fe859d09ce07620acc1e3001a16140b883d1041a2d4c3d991a128462bc4055825112ae2c845a0838102b1083600683f70a9e2c848d08af104ce07e6079822881fb00ec0f1803b004e1de407e81f90b0e08bc1068b0109e616f43cd892510f611f42fe84e715fd08be2c387b30bfa2d2427380ff111e18940f38b3c841b07e42c380fd0076009c1068b49045e2cfc2e085fd09a21bea117d14709d22bba106c58701fe0b5c2b4854883f3003407e803b004e2d145828b530f66139207ec00d00760fdc01383d10ef214545a28b0501fa03fc07981f91682451c578826705b608a45908381081e1d146f281db083a1d141c0852f1fc214ec106422987a21de417783a124e108361c0862d24ca3f7a0fcc00d01e613cc23e87c70a5206344558b21083a0e043a291db1fc21b1c29d84ce81fb00342de84f30a2a0fdc1e887790f362494404887b15c60e5407984d308fa49c40c08b411642451c207874504e22bc201dd3490076009c2c3851511be17f407f859d09ce0764312822d01d2) (ReplayFast.packedGroup 6 0x77c0934143812e0bdc9dd8691056e0522004c49d00120bda093c00d27422de45d6801f17561ecc5d48979170a03545b9820116c1041e15b91b7238249cc0d94103878202a206ac5c10ef211f490c8937127624f443b87d51022134c36880f30a6d018e35c854710e21f7c691403b801a00a403a8b510ef200745898901004e1c3c06a8b41018a018c5a987b3103e00ea031c00d15e2009c031870e81ab0034014807516a21de400e8af116262404013870f01aa2d4c031d4210aaa018c2578b05050a2c8413380f3028503560068029004e1c3c00e8af100ea2d441fc87b3275e249449987a524321b1c582881f007607442f49422807700345a88b13168a1c445908367007501d601493f9004e1c3c2bf85d90a0a08f400680270e1e185c2bf942d18f212143b381a909de01d459c4029804e1c3c2bf8127018a00a406a40c58afe05c467f84f503a2508c08383a5018a040c0d193ef02ea1d740368dac81ab003400e81e3024e08f4664877918320f5463880270e1e0354a10855500c603a462882851922100413381438d8e478206ac00d03c6332c00680270e1e078c00e8127047a30646648cbd18e21de41ea857f080a03a440f8c9105de050c32586a101fa0e5409b876301aa018c62886d123c50356348839522ca10cc06a4143801a31c41778cc90ef230641ea91650afe24943fc826718a22f8421983950d2204dc3b1907b234e03561ce80d5059a34ca093c0270e1e15fc014800d024e078c00e80270e1e30646388cb50286012465e4143801a33243518cd10c95049e0f180270e1e15fc2ec8505090a0e5407e412180ea0b5a08ac00d051104460b88cff284615e44118831020f45940d9906d018a1f0206ac5d701aa00b40c381d2807700345898b2d12022bc45a8803b168a2c841fb8779125624c409382ef10aa21ca081c5d302e213d4a11857910de20543b181b5032e0352056c4a525b5020e0068b5680eb0b0412090f308e643b2031c06300e700345764063801a2cb457882db160900769a480270e1e15fc01480270e1e0074389914707d215fc03183db22ee030c03984ef02b901ce013870f0f821d8c0dc802d011e01c2031c0270e1e0074031826f0e26451c1f481d10afe020c11f80ad072a041c0a88163033e06a40818dad0552246c0e980d300e6110c27782d300ea0b5c12086e50f2d041e38983e9228607343fb82a8815b009c387801d010608fc389806304de0fa40e8857f0ec602b40618697039a0aa40a8819d020645dc14f81210dd60172081c00d16262cb45908367020d02b62bf87c1005a36b40dc845711fd020e16f801c80c71c4c2bf83e90e9606641ac82a90186074a00ec0270e1e15fc00e80298bb6020a00ec0270e1e00a43a5874308260f6c3a3848b0e26451c1f481d10afe03fc2cb87c102060e543b0801d015a018c8a181cd0366164c2ad87c302b900761f481bd003a0bf469086e309de1bb2081c00d004e1c3c3e08763036a06e40168151011e3b4c088402981fe009c38787130afe165c3e082a92206009c38787130b2e1f046d6857f05524bfc1f49143005201b411f81b9072a0d9440f81d102a2040c088c107001a48e2083c00d16262cb45a88b5316422d143d984fe8207009c387857f0e26165c3e092ff07d20aa48a180291b5a115c03681b9072a06f42ef814309f61eb4103876d06c60ebc7214073832e01cc6d640fd801a2f8206bc00d071502b61f481bd02da058c01485ab0921018e1f4859509fa07542d3403b801a2c4c01d8b50805305b40b18314804f009c01493db002f005c01493df25824bb471b805f071a009c1b9816f07ca371c935803d048e026202fc38d05ea058200bc02928164f7c6ce80c3002e01c202bc7b30f8900a601393e900b6161c31f805b0b0e015c02f802900c6237c2fe859d09a207640f18b15161e2b9c5888779031d018e02d85150b0e015c013852f234207c40f18b15162e2c4458687b3089a15a488b4029804e1aec014405f80b6015c0138b0b18d6018c639805f1806258c634405f8b0e14bc1f4826f234231b402f8c6903e206fa031c51518ea1dec2c3839b230e31b452485fd015613cc0814057804e4fa402d85150b0e009c46f85fd0b3a139c0ec8625015a015c014810703c6018c16b80d716922cfc5778b1f0f66256206bc52f03e213cc2b480fd15ea04445a140638a5e035c59181950e66063403182b72081041e056802900ae016c46f859d0b0e17f427381d90c4a1454013852f070207cc0bf81e3032a2b7c27982d70ad22b440888b4301fb11343d991168053016c46f859d0b0e17f427381d90c4a009c52483432872461c01486a70dd638dc0c1866d0132032e0d582d680af02b402d88df0b3a161c2fe84e703b2134428a810703ca03f40c581e70ef214bc0fb84f30e2216f408a80570ad204446458733019507de65380e90a21032e0c6877909e61c442de811500ae15a4065854081fb324c65b8cbf165e32b407e847d031a03a469a41e5820e02b402d88df0b3a161c2fe84e703b2189426880270a5e0e040bf81e503ce07cc0fb8cb1194e258c60a41f78ef213cc38885bd022a015c2b48bdb022316f4088405780ae32920f9c381044e1a441ce8136822b304c608847d246204520f3c779164e2ba4594818f8d461704216418b8ef232e45988c1d1982)) (q (ReplayFast.packedGroup 6 0xbb41a081d107460b52059c0b300eb4d2400f815b073e01d2041c08301f902be20580af04f9034e5db8032816710ac1c88250814323fc145407388220ecc20d402d87961de416d91e2802f0adc21e85d7056a164c2ca8779064e00a4059801702de0f9402f838d01560b1415e857f07f64acc25686470fda06ec069803d04ea49ac01686a307aa02840398357048f091c6fc866b05b101ce13a835f0b3616640f7841300e64f6221ec61f064d0fee0b7819909590fc633688fe87d73d4c154414f8116053a112c22507e20fac1fd8f3c8757171c0c8d26f1ff1060e0c183aa81c3064407042c98592111a21dc6a3042508be08280290c3d02ce08293df005102be0578325016a08ba057c0b3015e08f221cc27b087227ac0578b988873102c4f5443191a217e21fcc3f903de100c0f243f987f20fd40d8442d8d0e1a340c1440b816202cc12544078ef61de40e94115822a09d21c5c38b06510ffe05986a31a2a188a1fdc3f108ca3d2a1f8c22507d611bc2318f3e87d711cc23887fc844b08947a2847508d6443a143c59520b5072e1f5828703950fb620080f303b61b446b843eb83963cbc23390e487cf0fdc20081ee87c703cc8aa84d287c3137c0ed43dfa8321d52106c5cd004e08321eec5930e010f6e94e882887b30a2400f8292879f13b457443cd8e620aa2125d34916ce092c9d081e315750f060ee824a877f077411e420da206000a0bac5ff0419045e130809304b1028e2de80a2817f03cc204408f82ea08140478117017e20944b843bd8c7a190c37b43b981fa07a40a440c9856e077c1944051819201420a7c1a3029d0ec61e59162874349948cb88508717090c3d9824085eb1cec38d8bb705ea1dbc1d186910c750e1e06886bd0b1d0e0e2dd87a2801b00341c3431b801a0c6a1a3c00d068d007e006801e86ef00344b7436b801a3b4a1afc00d20f90d660068c9c869f0034582434b801a30021a0c00d18bd0cd60068ce0865300345d54327801a2cb2192c00d16810c8e0068ce4864300345c2431d801a319a18ac00d19310c2e0068c90860f00346504305801a328a180c00d16890bf60068cda85f7003464d42f3801a32f2178c00d18b50bb60068ce685cf003467442e5801a30b216ec00d17510b1e0068cdc858b003466142c1801a33b215fc00d19dd0ae60068a5c856f003466442b5801a32d2158c00d180d0abe0068c7a855b003463e42a1801a31fa14fc00d18e10a760068c828533003464241ed801a07b2149c00d15e10a3e0068c0e85130034617427d801a309a13ac00d183109c60068c2a84c300345f8425f801a2f3a12dc00d179109660068bbc84a300345f9424b801a2db2121c00d172509060068bac847b00345d0423b801a2de211cc00d174908be0068aca842f00345f74213801a2fb2106c00d15c507f60068b5083f3003462c41f7801a2dca0f9c00d18b907be0068c5083cf003466a41e5801a332a0eac00d19c5074e0068cf2837f00345a941b1801a31820a0c00d186103ae0068b85037e03ac0f18b7a81d700344568b8501d6177424b86c7036210e45bf8615028106c60068abf170a03ac24b86c7115a03a475b93d116fd03ae0068b8501d606fa0a0cb7d02822e0a075cb8903622e1c45088ad03a62dfc4f480eb16ca4d945b741d3801a136c5c241b183a606c45c441d3801a2e142e588ad03a62dec1f0937925f22dfc5b780eb157e241c9ae41d3882a00345bd8b8503c606fe9d08abe836300345c2936b16f617740f1867f157d036e06d851c833f00340c78b2f199207745ca81958b9a4584014418f801a33242c3800d26ba33220c5c35706f60b520c3c93d102224ec3ea80f30da2134c19484ce83071e0c3c282e282eb08141f1917103fa4a52061c3a325d1023e1f183891d9e0c841de868905ea0d8a010c00d23110076082801d004e0e24010816f0e1e0bcc9ef87130186034c3e0808f036102960068127003e33246388b9319863144200816102ea0fbc60c8267014a07e464840a5801a306400f8cc90ef2153c65e810b014a32d20bac00d18a2330c0ba8c91001a03cc31b8cb508fa0bec6554175801a007c6648c710a9e078431b8cbd030632d20b0c00d024e2e4c6618161001a007c66485c502e9060e279871102ae1594109896c82eb00346658c510c6e32d423e892919550586006812719963144200801f199231c45c983cf19863064133816119220bbc0c6873311da08a41ff885f03dd0586093800d198600346288ccb0da203cc1c08c1904ce100400f8cc918e203f404b93bb04ae1a4410e83eb058e161441f82171979050e2c282f6824f00349d0801f02c200349d08519001a049c9d081df1752060c0ba8ba5001a153c2c28ba9030e10442b986dd0a3e09dc59b81431739061e0068b85174211f45b980f3070e23745ce4183801a13cc38885bd0ef205d45d0847d283214a449288ab0f162db416f8387173a24fc5b94175801a0fdc1e587790bee13ac31b8b7316da03cc16d826704522e141c08745081e18b46f280331292134a0b6c2db27ad029627585f707021d1443a91db081e18b42d186d50066196476f8561183e029492f416183be2eaa093d3a1024e016404b83952776095c34891972456057602382d6829300345b04127a742049c0a493a100b105262c281df001a2e842758008824f) (q (ReplayFast.packedGroup 6 0x6bc2fe803a85af171c76c421da74200ea106d0a9136a42920b6c1af0c7e00ea0a7c03b032a08340d485cd22860e947e881af026602f4143814e825b0ebc1d1821c80770e041c6839301fa04b402f803b077104b61c98059003e09443bc838d01760e4c07e83f304be0f1418d81a9063e069c12c82130d460b5c2ca9143039e0e8c1d380ab025a36240b6825a85af0c7c12c801f04a206a40d382130d4617041c6825f03b2085c325892d114625ac9cc42c388f20b5a15ec46b05ad0aee23182d6856711d416b42a58b020eaa149c655058508a61e78274811f0df404740c587fa08a2024c0c500910a1696d83da80a302440284127882a049a01dc41500750656082819480530414014427980220d4a136c18f165d097631e920c80971b6c48140018096000212ac4030fb109262088950840f0f4418c404d8c7a0132050c0a1056615ec3a1910301ae45ac15441f583c6017a050c615057a028402f80290c2a056c050d4210141030643a8046814303042a980a0824316f42e28238814315fc15e874303ea18dc12a8207050a504c124876d07460ebc0508e430d6e1b9c22481208183030412ac3950e69030612d82550c2a105c1f382bd020a0a1406086c706360964079802c84ab185407e422f845e1022123c34704b10536915814c845b0d549f3812a842b2b1c0ef8b2884232c640ef8abe83fb2b3c0ef8b30839707745c641bf87020e5495c405380a614cc2989030820f40b40298535216d035e2ed843080434d24082802102de239c08381e3002d02be279828a8043152c1c683c1020a0b5c05780df2586008406b84e109de3e7a010c47f077e00841ff804683570fa41524185829a24d437a417b91ee04ea0bad1c10741057e197842482b3007c08340198032105a08cc7270e36062a087c23b04860904190831705b9041e3c38047073e4fac0ad405f80be043c39583fb020d017e083810f057a01d40fe81bf00be1ecc0ba832680bf05d408c8293037e01d40fe832707961cac08783e509360c042de810702de0e3402f857f25824f7c8b084ad03760c9405585950b2649ac351815904aa0d3c36382468233043c3958757020d043e0ba872b00760c9a083c72b004e000a010ce2d004102362d4877480c7139c2c5405b8af61cbc017c7870232011c2e5858700b600bc34387610ece499c3cc86eb067a09b42fa402f80b60e541c980630f0e046402385cb0b0e4e84046802f0422440c1aa8027020e1bbc3c38047266a17f4251821502f60b5c01380df03560aec0d18deb04f2043c2c182ab22de072c7d0815f139505ee2fe82d703560aec1168bb080b7018c3c38119008e172c2c393a1266a0234017817b0422440c12e907b0eee1dd438f92e30bce110402d93490cc20d5401382d7035606149d682d322de340212ec7870232011c2c385cb0bf2167c2fe802f0d1a1a1c37585cb04b9018e3c38119008e161c9be84e700c616b212ed26723261c5c1d38818845b0b4c8b7825c839715a40e5818d163e07745c041cba07a11a481c4185830a2ec415d411980b61acc35481cb045a161c08c422d8396172c02d86eb0d0e0cf4174859d0bf5072e9f5801f03960d0c34380270c3a0d520e5c01f02b5016e52482ed005e1bbc343868d0b96499c8c987170eca0e9c171869f0b3e17e2017c02f003e016c34383430e55016e3c3802f008e4fac384801f0c3a0d5402d872a805f00bc9d8414d83960b5a017c787029a011c2c386e714921e1c0a6804709ce13b499a802f061e172c18183070e3e110434082eb06d21ba41ad81ab057635d45d883950739053618387170e3e0bac3738a4906061ba43bf93eb068a172c27384ed266a464c0178441074a0e8c1d4830f06b6053415d8bb106fe1dd43a5835501fe047c116835d8832107c867414d8af605321add10320ad0c3e21c851685770aec852414d8be21d6c3b4835b06ba0c3c34e814c868b007c3738a490e550c1e3738a4924ce0bb600f872a85d71c7c3f042e18d0e1d2436d82350ced08463908581060610dc9c982110bf9089616b927f04490476222811d08850b6609e815a858749d492942bba15211a4855428b8ef211f464b878a81031034040422f83c6077c1a781f7045e0a04178879b0e2224ac45d828b0aca15fc0f984f30a0d0a2e0f081e3069e077c0fb828105e21e6c4928809082a096c04b82e112f6060409a80e507c108be2e281f70b7a170417884a903f108769b780c284171a444a941e78afa06ca0c3c377056901e61e583d504e9011e0238079030e4d24117418791220e7c30f40af820a02ba06bc2b503d208f2059c9330f4d01e6023934903c60ada023c07501660adc0fe80d701824eec105842f0d22095c1ca80970056011c03c86750d864d0c24e81b908c20002023c1e72456011a06bc07504a1030603a80b303fa035c16080c9056e0c1c1f9821d03a615fc1458341018218dc066831f0e020cd409f85950b261b4423e84d1030e0f8c3d3818107990a2e31480c18182094210ec57f040e1d0c3ba839504a1035e03a8307053a0bbc05982b701ae07f41f9852f024e063414582bb068225344068861068a087412b8250857717dc99f82530b3a079c39881d911160b0c176428b831a0bbc1e283f303a6101c39982eb1d461b1c42f88650fce204446481e704ca49c468680e50576) (ReplayFast.packedGroup 6 0x11f42c884c90e161a8439884f1089645242ac855f0b261f04291805104721e6c11d40d180ee0c8401282dd0afe000412581470291009605482410286090c03b8001049614bc012812703ee0f4c0a440a98286090c03b80010496028416e81270c6607dc0798149040a35640778238810301dc00f83290002092c0a1824307160b7c05081f705ba0634015823d0f8e13cc0858238805709b406883128003050c0ad8001064200ac11d808106560522040c02b0476050c0ac80a90716090404082428153000419080a9277a07da054c2ab00020c84015823b01370dd4086402b8286090c01581f505fe050c12180a1024d00ae0a18243048201dc00f838b0056020627481f68057050c000832100ee007c1c5802b0332090404d892512664f8c36380810291026e0a18077003e0e2c194800106421e6c9d7823901c208f203bc14303ea090a015c2ff0286049c1214001866e011c0a5805f0f0e050c01580a1071609042bf809b071a000411e84eb00120522000c27b275e1a8c49280771266180c0a4873104ae4eec24e800105ed027611282568137050c1218787005602841c5814b00be1de41f9823b05de0d9c04e8239013607fc0fb409d8286090c1b3802b0f0e02841c5857f0296017c27f8151093a052204dc0a102861e1c1c5877904860f1c04d823d16d24ebc351847d124a24b41d887f9114609fc4b58492813713d42bf84eb0152059c04d402b8296017c0a18243024e00ac13d838d03d60bd411c812100560b740c6814b00be0cdc13d814304861fbc04e88c31196249c409927101ca043c20f841d205642840d282d9026a13ac06e410f8286090c1e393af0f1e08f435084eb00661a1c37b409d89e60912015c2dd031a052c02f8787066e050c13d838b0482043c39987c5127200ac3e9809d0471052e30f81438bfe0522085c54b024d027e2e0824308fa072a039c2b5003e063c13a86a3030e090c1eb87790b86094c99f94210e6216742c982c508fa01cc26887d70396158c2c6870b113a229c27988a91182201c17984c90392075c0a8862b0a8501cea1082c50822094c36e83990f020ad400f818f04ea1a8c03b877904861bcc37a88f30c262dac31c807306f60b8c04f829f07de042c3de835105e6052c0a18a5e813f03dc04f817315ba1bfc3af81b4855303cc077426d870e17cc0bb84eb0aea034c72742458fde163429f421d857a3c6a106c20d215506be3d581770e761daa0cac01700bd020e0f18083032a06ba105c3bd262507a67f38fe5136a3fa2038c0172692065403881ae82df3e8c00ecfa1136a3e7200bd3490c3e0074014816f002d009e013870e829b465c0a6401d8c3e0074010c029258200820d7c1dd16b9005e082861f00e200a48b093f9002d06a61ca80b083230794399830a80e304140f48303020a0654038416d82da3c7c15e90b282db0aec2278f1c82a7183c47f409f8712025c9e1925f10360cac06e809f079103c68e0807f027903be3f784f3031a16343f592708127173401391030e1d018e00f8415046e032202ac09304c1012e17387b305e5000e02f800302da018c59440038096017c0b68b290b02162402f85db000606a402f85dd16622c9c23e85db000605b459481af257a2bec017826d032216042c9859d01de227c10581cb0d422ba402a91490dae1b6c211852281df017c2ed80030b1a17745988b2708fa05b459481af257a2bec0c885810b26167445584c709921b1c07280ef15d209bc02a919f0d5a24241d18423238a181c1229337249503be02f847d0bb6000c2c688ab0992075c2ee8b31098e1b243658191161600bc13686a307aa05b459481af00be11f42ed80030bba2cc44af820b10164d3c07880ef004e2b040e580b5114e1f5c40381530009015669982a300aa1bba105c89f0919072e05a86a30925070e061919e835f17042e1826d07362b02025c05f0bb6000c02581a9804e2b02025cb27005e09b42e0805f02da2ca42c0847d0bba2cc420285db0006070c1eb819101be17f44b592bd15f606a439b932f22921bbc44e8933009506a613785810156164c2ce924b0a460544392871903920d5c40185e91146082c7468492832305b41db8b2882db017c2ee8b310ef6176c00184f30322009c56085bf0c7e17f43f78b2709a211f443f88d5257a1ce445188bb15f602ac05a848d02da2ba43509303161506462c3805e82db170c2d040b1872602c20abc2a922050476021811c829f440c2ca82a91ea600da058c21d029e00ec0d181af035202c40368099008600f40b68191042a0c5c3f7835526b607740ef819f071a2c2c3888157202a23f48814191843a02c40368099007606bc2e3939110dd05b610e80b100da026401d81af02da171c43784f5238105b601d814f043a06bc0d1816d01620c3c18d87ef06aa0fac88140b1843a05b40a7803b034606bc0d482e901b6064412780b1060e0cbc18d40b18396085419e80b11f420cbe3f7832e867b0cf40ab81df071a2c2a19ed0052022403c299832f86320d5210ac1dd0429072e34181e903950c9e80981c51f450c960f181ca86372e3c0f18ac68633176c2ad85950bf10c5e3e48fa0861f093c183d03b22ea1402181cab903c62d72180c1dd05db077c56c4191807606bc0d485c7032200ec2e3816d035e06a4021939105ad0bae1698bb085d3)))) (q (q (ReplayFast.packedGroup 6 0x46207bc10b01ee1b6c36b81198b0a0e0414a410b8dd203de206839901b20b4c1198235021503d637482d305aa08d41da83a70776173c346818281b303d407b81310702109a012c0250d2213ac06c827709da01bc00f86dd082200ac3ce86ef0b3a164c2c292a281b3009420886dd05a208ac9bd839909da00ac06c8131021706fc2134025804a20e427682770ae600aa012c4ed005601bc00f84eb16d6009413b8572804b104436e839909da00ac06c937b166e04bc0b58379004903b60f580a10149030e0f2858d032244fa037c0c300de13b400f84eb09a2084c12d847d269203f41fa80ed008a008c4a540ed80de13b49a4802b24f60162061c4ed00de030a069c1df0001030e31482ce818311f44a5408588b6032a037c5ff00de1ba437384eb09da025c9dd8257085e116c93f866f019616142bf802b010a04d416681c7014a09cc0d54085a77608242178257019a0a6c14b816106ae10cc165406f812e1a4403784eb09da021401581af07460ebc30385850195026e2de8711040e07ec9dd4085810a01bc275869127760e5422d80ec810b1a442ff806f09da007c27584d106ca021411080cb013616142bf815d016f101c15a82b7053e0bcc162847d0b82464204dc41d0dde0ad415b829f0d4211f415a85650b0a15fc17982c50e2213cc1c140858e06116c229808504c501ce0f286d103dd01be04b927f205100ce14c87b3053d00b614482db068100a6014805e80570654050802b005a00c427580c102524b0c03785650c8e034c0858073013602dc3488032816f091c12486dd04ee1aba04dc12d213901be01680c10252034c050803109d64b0c04d87870056028c03780b7058a0c2c2c6818d2071028e932905726e620aa037c11b005a030409480d3006213ac961802b014206940d088fb00de04e405180c304a61d7c0ae40c38b1a0b940f982db213901be05082a7005a0304094803109d61e0417982c50616030c03980ef0dba10441cc851f00de06f41f280e50232057a09cc419025b1074858411b805a030409480d3006213ac08580730236435c20f90a08237106420e90be82174f7c09992f48067025c0ba80ca806300b4015803301820bd437986f70db200c2019c033005a046c069c237004900ce060802d00564fdc17a810b00fe034c1d68e3500664a74096403380661b6424a40d3805a4fdc060802b05ea042c03f817701a64a7409693df22c227ec2c993d30f3a1eb43938222825b00ac0398247006a04864b590a680e700ac05080730185043e0b690a882171a4425586f50cc60c2448740c1871a00b203fc2490d36127a016c07f119a00ac04d80a1005a0bcc162829f04ea16f4279871105160ad421480fc817f05fc051d0d3083e042a016c0c1014201fc015809b119a01e43c380a3081e0e0443a8745277a476c0f0862d02fe167436386d5070a1d9401680bb048e043205dc0972776197c0ae402d87ee1de417281f304ce0b6c0798de5046200b2051c10f01760b941ac82a106ce028c2148260817702ec27985bd017e03bc18e828f062a1c4414540bf8b7a02fc079871106960a2c0fc40bb8852146c07280ef0175043e2de87790bee094c3988121021e0b92090c12106b20a841b380a2824316f43bc810e81470d6415082c705de028c0fd93bb04c1043e27987ef0b1a14f446188cb10ee219c23e82af12ea0c52060c0a100fe00ac04d88cd00f21de41918271055a0fdc06082fb05de063408782f10dba10442fb825305fa1cc423e896b0b1a222c42f88630fce1f541328d2b0991043e05083230136099c07980c481830284191809b0f0e0e049de817f05e2163416d810a80ff0284093802b269202942fb80728077025c01d402b80fe4d2406080a105be00ac052838d050a02dc061c30b05e60b1415481ee816f2ddc05b407fa692030405083e9019a12fc380831f0c5209e431a81cd0b2604fc09a807f256a0a1408781ad02421e743d480c30e761d041b141218dd24c8412b815d01f9043e09f82f7019604b4374879c818321d414185930e02009204dc09b0242043c0238415004a0f7406041218136011c090823f27d60092090c1f501364da415b409b808e026c0fa802f01cd026e04d810f803e011c073c379056d026e050801f058204141ec804701ce4ef404d838102fe04362c6810ba13e107485c40e7808e0b6c1a080e704a1041e8b281a70a36451c27580cf02c60a3c9e188f705b62f02029c053020d02be12f8213042e094412c82610b761c4405740ed9e4a431407690ca81c30c2c3d9830480730a3401c40dd83ba2dc206ac215063502a606590710151034687588871e7102a605480d1136a03b47a640d19e820acc88a40a99ea244bc15e9118811f4b6c127813e811b164c2ca808c8103091c07e404f845e0d02012c0a1277a026c052815a80330dfc2654001804a01dc000824b003218cc04d800c80330094006814300ee007c1948001049609041c5808f038207dc027823d01aa006416e40258286090c03b8025024d01460cc857f06c1009640f800d864200340c08077004a0b742bf82f70291003619080a90482020400683ed03ed00360a1824300ee007c19483cb0642020401282dd0afe02a412083f70002092c06880e501ea076c405880f1022204c09c889f124e1f5449e823d16d200343c6878f0c06) (q (ReplayFast.packedGroup 6 0x1dc0258bf680ef005c02f8075012e2fda037c01700be0014004806f00a2034a037c01700be0024037809700e501be004806f00e7096412d84e9008901be00b804b00bd018e04b804b808e15fc0254051819a0c7c09f40098012005c02f80fd008f001404b869104ae011c9dd404f8d1a1a1c10d8357072e02e2025c0050d220272004c01700be00142bf800901f901260a093af03a9011e1128585029900d601a801700ea017c0c78047002e018c02f4035806a000400b807500be063c0238049083a0e04140881f0582163405f4049808e005c03a805f031e00d400081d300960124027404b802e017c002807509d2094422f8288809308041284035802e01d402f81df031d00b61928020805749cc8da4025804a4c8c0c2402985da2ae2012c0d121e1008602f934901261a0a00cc57d029d0036006855100560014277802121860e9c00c4021801a1544002805f05be00840ee807680331aac2b9400da6920064002800d01fe139c89e80d5004a078c0ee832501ba03a42dd847d005a067c5ac824b006a0ccc0508028806b067c3bc80d516ea1c4401980a106a900ce27987ef07bd009600c8005001a44f406a85dd003e0092016d13d09ce00142e586b1220600a63e883550b1a3f92012c0a110ea0d540778210803f03cc55e81df0d9d00660028093001b001402f802b03ba000424d88cd0051001627584ed005a00649a4800d003e01bc2688033004a0ff419b800116d201e43bc8115006a077c05a86a30572027c0f2856308fa227445384f10fae24cc454885d100e1c2c0e481510a060514025854b0b0a0a7c29382ef02aa0c442c987f904d609a400280c30f4e131c16287310896021a002c2ef07fa1e843658349000a062436f403389da00640009349005a1de4006801f09d601bc0828025022a038406c8381103e02942a5803503be4b0c07a86a300e60212012c019269213b4015802501d900669a4802d0ef2003427684eb00de13440288275056a170423e86a3003201241799399113a228c496864b0066506409182c4810b1ba4375910080934d242768051010a01241624085a6920144276801903ca00b4037827509d60ad4351847d0b821de426892bd014607ba00cd34909da01bc0288275005a00ac01280a1093607bc162829f01fa099c34880f3018a00641854051805a1de427684eb00de13440288085005600941a581f90b8211f4351809b113a0302042c02d001a1ecc9a4877909da007c275806f09a204540ea85c10d4602a4173808527320afc451892d0c96048c01940a9805a00343d984ed00a206c49a4806f003e045427581d50d4611f42e08779014702ec44e809b81ee21ea042c1d508fa413c1734051801a13ac0288179071a2dda028c00d083a0aac01687b309da01bc9a4801f09d6021408a81d500661a8c0518051096e038417382ef01360112051c02d269201bc276801f001a021408a84eb0f660754351847d0b82099c019841f07ea134415f858d052222ac07984c8810b003420f84ed003e13ac037802b0142028c04282e501e616347ec812f2845021603784eb09da007c05080a3005600b40e88171284616141d18133018e06ec24e80e30dd210ec054402d89da007c02380e700de13b400f8289008e03641a08267080203cc275833508fa13440168255108e37840e9400d89da007c275806f09a202149a4800d017a0a2415b83350682011c23e802d0192018c14e80b701e6074c2aa817128460b04055812f0b1a35b47e284c9065a22aa05ec00d2692021427684eb00de02f41a580f901e609f423e85c10ef21344a11813302220b942c684c9115621dc07bc4f103b102f62769349010a13ac26880bd056a11f42e086a3275e24b4451809f0183124c0559422817b003404284ed09d6134405e81f908fa170435193af125a228c24981cb018102f604284ed017a255c0ef80c18156508c00040bd85b64d2404284ed09d603cc01a9423025e3f72006c4ed26920364012808509d6003415a81d5062a077c11e9423093604cc157811112f20b1a006c4ed01b2011c037800d017a0a3a006c4ed01b2011c268806f2692030400680f9275e077c49688a3013d0306276806f010a4d240128105093603041148141056225e402482e4818313b406c8047017b1a8c9d7892d114602ee27680d9008e17042689398810b4d2404240b7880a0302042c4ed0056007c275806f09a2021405b80d9017602f205bc4d100de13ac27680470176021604284ed00de007c01580bd09d6134405b40bd83a60a2415b84e9068102de05e85c1016d02f60ea81f904fa13a415a40b787f202dc351814101820d2a05bc079273d021604280b68177096410b82130b7a500c9d7408589d6025c2bf869104ae4eec93f8084816f13b406c8047004a01bc2758117012e07c427680d9008e01bc27581050d224eec1ca845b016e05742688229056a061c32640b789d60e5434881f1004a01bc276801f017a02ec05b40bd88661a440f884ed01b2011c0378079004a13ac9ef9161071a4b0c09980c7017a16c40b4815d0e160794185817d0589036603784ed003e13ac1bc80d90402207c02c8373015d03d62688229056a0adc17985c10d4611f4246889d1146506449682c50c961e2c3a58673053d036620680d901ea036407b83f1081a173c170818b0c22) (ReplayFast.packedGroup 6 0x10c9c0400b8002470401f800b083a0144875400b808e00048e0842b007e1ddc385907b0eea0014017812b004e00d4268802d08fa1634005800d010e018c00e819d0032036c8ba816f021207a200cc7312382006481c908900c20ce4020836d0cb621a489f81010806087a00cd1c10bce08341138113006d003606a87ef21c5002e01a8005000600340248032801319a434482ea800301140248031008a0154037803b001200040058137269200a2000c0010076012c015803b009e0004065819700ad000602780750062011402a806f014200ec00480190896012c00080670b62068c0ce87310856006c00e8021083a014603c90fc80430024010847d08961344560840500b202ac028848f03d2227426280b280b30c9c4da8316809f4d24348803b008a0154004803c806300c4027806f00760114024804b00e204dc34883950016023423080ca80af46d4230861b0c1e02341c6805a8063013c037803b0032067404080710062112c348820d0896047c08981e900a205ba027c001007600ae0dc838d008a015401d804900f601dc0428747005500ce01680d5003a11f42dd877b0065011e00b80308083019498840238256008c116400f801e107c003403f8036431201ec301060500e69a081ba804b0e3c058401b8036432a00ec02503f9006e22580888033011401d804f003a006c04a803b088a110c0a98018803b011401d804f003900960f181dd172d007600d801d072a016401d8009004a015c09b807f0eea06742ab90c521d64394807841d2602417c32490a500ba0bfc102836f01be21b47ce8817023e07140f64025812a00ec0128018806f03fc0f440258076011427a8073033a1c5200ec6910037007400d8074803b00ec022806900da00dc2ca80248037006c058803b007200fc0da801d007a155c862403d8eea2a7c033401d807602c401c803f036a00742ab8a9f0ee90076058803f007a207c02084d1003601f400e82030cf2011c8078f9d20be0b0c84481c5061a22640758b5b06760cc43ac90e8803b00fc01e80470082006c01d800921ca0074035808b038a017c82f406ba02e41a40e2805f8606105498040398076002404c401b808a00ec004801b10d64b1200dd22b00760024047804300fa00e400d81650f8245fa01cc0390076002404780b10086006c68887c11fbe075c81a403984ba00ec004808f008600e400d8d110f823fc40eb9046807300ec004804301623404318803b0012023c021819d006e017c12692c5015a3444127806b090e02441498f7d1fa600e48474091a0923f247b58039821200e2047c04325b9006e009801b0131022e80989b5201d022686489b5218901e64da90fe80eb00ec018401980f213d40ce8074800300640004087a27a0002042c1e70001020608e800080ff053c000407b8632000203cd3b5000101de0ab8000806f00dc000407585ae0002039d24b0001016e02d800080df19f4000406781ae0002031c2a50001017e143800080b34d6c0004057894e000202ac8df000101460338000809f16b4000404ba2060002024cff90001011e7e88000808b176c000403b8af6000201ac4e7000100c62fe8000804b17e400040238b96000200bc587000100269ae8000800f42a410e90a480034d2400b805f00020014028804880034d240008007008a01d400480fc800f001c00b805f000a07ac0184007808a4d24000807501fa001c004c02300e5001e022934901fa005c000808100be001401880a104c2001c2e98585095205c40e7803b01e2043410581a3021d001e00b812700bd00069a48001002e017c00280471076009400386f707021034002804f0eca029c32c84350fe5001e000801700be0014023883b004a0e0419f80450a5a015436b840d00ea0024216868d009e0d343b882f90e36196491d82c907de10d40034009802e017c00280470ded000600b805f000a011c41d8025006a0e0400080550d8e012c02281f10012015c02c858d00c625ac1094063802e017c002808921a101661e582bf058e0b943d9896680af070410c812680ab005c02f8005008e1bca025c01700be0014023883b103e0092023c047002e017c002804500fe4d240124047802e017c1c0804b06f20114023828100b1012e206800506e2040a023c04706f201260228058808f005c02f8075008a001411b8051103e02ba000c01700be17042e285bd00020a0419f82fc808b005c031805e8077005c02f81b5007606ca012c01700be0024012807500950096037801700be001400480250832077c0008063002e017c314836506d61834960821325860482012c06f006a00241af8025008a0d64182801700be00140238883009224cc07293e3027a0fc426084c500764342023c3cb002e017c0ef84210002041c314828f008e0152024c305002e017c4418889101224cc0ed860303be14e4000859107860c52022c01700be077c000862900ee039400b805f008a011c1304045802e017c938880b1022249c49e8057009210a40224077802e017c00281df000218a492f851b022d009603b801700be00ec002800903be04f409f8001018e033c40a808f004901de037801700be001400481df000201dc0cb819300f604ec09f809111ed01de00b805f00de00142bf81b9036a1d8c048808b0d6a05ea037c01700be002403a806f0097))) (q (ReplayFast.packedGroup 3 0x2c9b986e90dd60014013803501b602c400c808322ea070a00cc35d0035000e005869100e2000a007c00b00024dcc2c690a48007000c00f800700320004023800b26e6001400d8001008e00140138450800f000c000804700164dcc00280071dea003c08f801c803f0004023800b26e60014013803501b6001c9a480ff1e0a044c00f400d9042037c137820f0bd21e5a001c047000a0004013800b26e601f4003800f024a16349a480030092003200ed3490037000c2c6804921c61fbc5944019804a10aa005c001001600643ba877725c600e406540198002011c002802707260e5401e400b8352011c01a87770016) (q (ReplayFast.packedGroup 2 0x2c01a80032442004c002882f002203ec375845b265e0a8c00a9223009a18f40009373000e00240cd8381037500260db876100a5001e34886e9000a4d240048007100a2ec2003c6910b9e2ec4206818a8007002c9a48691001e000c000804700161ba43758005004e00d40068006801f003c0018001008e) (ReplayFast.packedGroup 0 0x5c02380050002002c3758023008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37828 : (runProg 6 (evenMask 217) (s37828,get4 s37828 0) p37828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h34 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7165,(R u1 Z3 1)⟩,⟨(R Z906 u20 20),Z4350,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5426,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2490 49),(R Z6412 u34 34),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3613,Z7550,(R Z163 u12 12)⟩,⟨Z1101,Z4595,Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6566 u34 34) u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3813,(R Z7759 u34 34),(R (R Z351 u79 79) u103 103)⟩,⟨Z1309,Z4819,Z1309,Z1309⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6728,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5131,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u124 Z2280 124),Z6140,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6965,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7291 u128 128),(R u65 Z27 65)⟩,⟨(R Z959 u20 20),Z4419,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1628,(R Z5466 u100 100),Z1628,Z1628⟩,⟨(R u113 Z2515 113),(R (R Z6454 u34 34) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R Z7636 u88 88),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z4675,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1961,Z5700,Z1961,Z1961⟩,⟨Z2734,Z6604,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z368 16),Z3866,(R Z7795 u128 128),(R u16 Z368 16)⟩,⟨Z1342,Z4844,Z1342,Z1342⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u124 Z2984 124),(R Z6822 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z595 76),Z4155,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5160,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2320 109),Z6198,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,(R Z6994 u34 34),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,(R Z7360 u34 34),(R u65 Z64 65)⟩,⟨Z986,Z4496,Z986,Z986⟩,⟨(R Z1759 u100 100),Z5520,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),(R (R Z6491 u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3716,(R (R Z7677 u88 88) u128 128),Z277⟩,⟨Z1169,Z4757,Z1169,Z1169⟩,⟨(R u39 Z1987 39),Z5737,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2778,Z6640,Z2778,Z2778⟩⟩,⟨⟨Z406,Z3887,Z406,Z406⟩,⟨Z1377,Z4871,Z1377,Z1377⟩,⟨(R Z2212 u47 47),(R Z6056 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3030 124),Z6851,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4266 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5328 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z6254 u34 34),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R Z7523 u34 34),(R u1 Z102 1)⟩,⟨(R Z1040 u88 88),Z4535,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),Z5580,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6535 u34 34),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z298,Z3756,(R Z7733 u34 34),Z298⟩,⟨Z1215,(R Z4793 u20 20),Z1215,Z1215⟩,⟨Z2043,Z5809,Z2043,Z2043⟩,⟨Z2831,Z6683,Z2831,Z2831⟩⟩,⟨⟨(R Z485 u12 12),Z4006,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1411,(R Z5083 u20 20),Z1411,Z1411⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R u124 Z3087 124),Z6895,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4312 u20 20),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1530 93),(R Z5368 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6354 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7233 u88 88),(R u1 Z9 1)⟩,⟨Z922,Z4367,Z922,Z922⟩,⟨(R u93 Z1581 93),Z5441,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6420,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3619,(R Z7588 u34 34),(R (R Z167 u12 12) u20 20)⟩,⟨Z1109,Z4604,Z1109,Z1109⟩,⟨Z1934,(R Z5653 u100 100),Z1934,Z1934⟩,⟨(R u120 Z2661 120),Z6574,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3823,(R Z7766 u34 34),(R u16 Z355 16)⟩,⟨Z1316,Z4825,Z1316,Z1316⟩,⟨(R Z2158 u34 34),Z5986,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2942,Z6741,Z2942,Z2942⟩⟩,⟨⟨(R u15 Z529 15),(R Z4128 u20 20),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u76 Z1453 76),Z5137,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2298 45),Z6150,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3169,(R Z6973 u88 88),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7318,(R u65 Z31 65)⟩,⟨Z968,Z4435,Z968,Z968⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5479,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6462 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3680,(R (R Z7645 u34 34) u88 88),Z244⟩,⟨(R Z1147 u88 88),Z4691,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,(R Z5711 u100 100),Z1967,Z1967⟩,⟨(R u120 Z2762 120),Z6614,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z372,Z3875,(R Z7811 u128 128),Z372⟩,⟨Z1353,Z4852,Z1353,Z1353⟩,⟨Z2186,Z6020,Z2186,Z2186⟩,⟨(R u124 Z2988 124),(R Z6839 u34 34),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4170,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),Z7002,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z7365,(R u65 Z68 65)⟩,⟨Z1019,(R Z4514 u100 100),Z1019,Z1019⟩,⟨Z1763,(R Z5532 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3722,(R Z7690 u34 34),Z285⟩,⟨Z1187,Z4762,Z1187,Z1187⟩,⟨(R (R u39 Z1999 39) u47 47),Z5745,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u39 Z2801 39),Z6654,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z440 65),Z3979,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z4888,Z1383,Z1383⟩,⟨Z2220,Z6066,Z2220,Z2220⟩,⟨(R u124 Z3034 124),(R Z6862 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4272 u20 20),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1503 29),(R Z5335 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6260,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,Z7532,(R u65 Z116 65)⟩,⟨(R u29 Z1050 29),Z4548,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,(R Z5598 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R Z6542 u34 34),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3763,(R Z7739 u34 34),(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4802,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2071,Z5846,Z2071,Z2071⟩,⟨(R u120 Z2872 120),Z6696,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z491,(R Z4011 u100 100),Z491,Z491⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5092 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨(R u124 Z3094 124),(R Z6922 u34 34),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4316,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1534 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z6368,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3368,(R Z7131 u34 34),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7250 u34 34),(R u65 Z19 65)⟩,⟨Z927,Z4385,Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5454 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3649,(R Z7604 u128 128),(R u76 Z178 76)⟩,⟨Z1117,Z4652,Z1117,Z1117⟩,⟨(R Z1947 u34 34),Z5658,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6582,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z360,Z3847,(R Z7775 u128 128),Z360⟩,⟨Z1323,Z4831,Z1323,Z1323⟩,⟨(R Z2162 u34 34),Z5994,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z541 76),Z4136,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u124 Z1457 124),Z5142,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6172,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3183,(R Z6977 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R Z7341 u88 88),(R u1 Z36 1)⟩,⟨Z972,Z4464,Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6470 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3686,(R (R (R Z7651 u34 34) u88 88) u128 128),Z262⟩,⟨Z1154,Z4707,Z1154,Z1154⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨Z2770,Z6622,Z2770,Z2770⟩⟩,⟨⟨Z386,Z3879,Z7825,Z386⟩,⟨Z1357,Z4858,Z1357,Z1357⟩,⟨Z2197,(R Z6028 u128 128),Z2197,Z2197⟩,⟨Z2999,(R Z6843 u34 34),Z2999,Z2999⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4187,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1491 93),(R Z5313 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨Z3267,(R Z7008 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z87,Z3563,(R Z7382 u128 128),Z87⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨(R u39 Z1772 39),Z5537,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2577 49),Z6512,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z289,Z3729,Z7697,Z289⟩,⟨(R Z1196 u88 88),(R Z4784 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R Z5769 u100 100),Z2030,Z2030⟩,⟨(R u39 Z2807 39),Z6664,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,⟨Z1401,Z4896,Z1401,Z1401⟩,⟨Z2230,Z6076,Z2230,Z2230⟩,⟨Z3042,Z6869,Z3042,Z3042⟩⟩,⟨⟨(R Z720 u80 80),(R Z4288 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5352 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6272,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3586,Z7539,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R Z4563 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5603,Z1836,Z1836⟩,⟨(R u113 Z2615 113),(R Z6548 u34 34),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3793,(R (R Z7747 u34 34) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1281 93),Z4808,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6718,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4023,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1440,Z5104,Z1440,Z1440⟩,⟨(R (R Z2267 u12 12) u60 60),Z6126,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6949 u34 34),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4328,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5403 u20 20),Z1553,Z1553⟩,⟨Z2466,Z6378,Z2466,Z2466⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z7264 u128 128),(R u65 Z23 65)⟩,⟨Z933,Z4399,Z933,Z933⟩,⟨(R u16 Z1623 16),Z5459,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3654,Z7625,(R Z190 u100 100)⟩,⟨Z1131,Z4668,Z1131,Z1131⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3855,Z7782,(R u16 Z364 16)⟩,⟨Z1329,Z4838,Z1329,Z1329⟩,⟨Z2176,Z6002,Z2176,Z2176⟩,⟨(R u124 Z2975 124),(R Z6818 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4146,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1473 29),(R Z5148 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z6186 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),Z6986,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R Z7353 u34 34),(R u1 Z41 1)⟩,⟨Z982,Z4471,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6480 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3708,(R (R Z7659 u88 88) u128 128),Z270⟩,⟨Z1161,(R Z4752 u20 20),Z1161,Z1161⟩,⟨(R u39 Z1978 39),Z5724,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2774 120),Z6632,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3883,Z7835,(R Z402 u88 88)⟩,⟨Z1368,(R Z4863 u100 100),Z1368,Z1368⟩,⟨Z2205,Z6038,Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R (R Z6847 u34 34) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4258 u20 20),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1495 93),(R Z5318 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6244,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3285 u56 56) u60 60),(R Z7021 u128 128),(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R Z7504 u88 88),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z4531,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5554,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z294,Z3737,Z7725,Z294⟩,⟨Z1200,(R Z4788 u20 20),Z1200,Z1200⟩,⟨(R u39 Z2035 39),(R Z5788 u100 100),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2818 120),Z6674,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z480 u12 12),Z3995,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1407,(R Z5074 u20 20),Z1407,Z1407⟩,⟨Z2236,Z6086,Z2236,Z2236⟩,⟨(R u124 Z3080 124),(R Z6882 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),(R Z4296 u20 20),(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨Z1526,(R (R Z5363 u20 20) u100 100),Z1526,Z1526⟩,⟨(R u109 Z2365 109),Z6280,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,(R Z7109 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,Z7543,(R u65 Z130 65)⟩,⟨Z1091,(R Z4572 u100 100),Z1091,Z1091⟩,⟨(R Z1841 u34 34),(R Z5612 u100 100),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2628,(R Z6556 u34 34),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u79 79),Z3799,(R Z7751 u34 34),(R Z347 u79 79)⟩,⟨(R u93 Z1293 93),Z4814,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,Z6723,Z2893,Z2893⟩⟩,⟨⟨Z502,Z4031,Z502,Z502⟩,⟨(R u76 Z1445 76),Z5122,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2272 76),(R Z6132 u34 34),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6959 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5418,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6398 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3427,Z7152,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z7172 u128 128),(R u1 Z5 1)⟩,⟨(R Z907 u20 20),Z4351,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),Z5432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6414,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3614,(R Z7551 u128 128),(R Z164 u20 20)⟩,⟨Z1106,Z4599,Z1106,Z1106⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6568 u34 34) u128 128),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3814,(R Z7761 u34 34),(R (R Z352 u79 79) u103 103)⟩,⟨Z1310,Z4820,Z1310,Z1310⟩,⟨Z2146,Z5978,Z2146,Z2146⟩,⟨(R u113 Z2933 113),(R Z6730 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4046,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1450,Z5132,Z1450,Z1450⟩,⟨(R u76 Z2281 76),Z6142,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6966,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7311,(R u65 Z28 65)⟩,⟨(R Z960 u20 20),Z4427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5468 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z6456 u34 34) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R (R Z7642 u88 88) u128 128),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z4676,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,Z5701,Z1962,Z1962⟩,⟨Z2754,Z6606,Z2754,Z2754⟩⟩,⟨⟨Z369,Z3868,Z7797,Z369⟩,⟨Z1343,Z4847,Z1343,Z1343⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u124 Z2985 124),(R (R Z6828 u88 88) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4163,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),Z5163,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u47 47),(R Z6995 u34 34),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R Z7361 u34 34) u128 128),(R u65 Z65 65)⟩,⟨Z988,Z4507,Z988,Z988⟩,⟨(R Z1760 u100 100),Z5521,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),(R Z6494 u34 34),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3718,(R Z7680 u88 88),Z281⟩,⟨Z1170,(R Z4758 u100 100),Z1170,Z1170⟩,⟨(R u39 Z1989 39),Z5738,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,Z6648,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z3888,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z4875,Z1380,Z1380⟩,⟨(R Z2214 u47 47),Z6058,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3031 124),(R Z6855 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z671,(R Z4267 u20 20),Z671,Z671⟩,⟨Z1500,(R Z5329 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z6255 u34 34),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,(R Z7030 u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3577,(R Z7524 u34 34),(R u1 Z103 1)⟩,⟨(R Z1041 u88 88),Z4536,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1823,Z5587,Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R Z6536 u34 34),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z299,Z3758,(R Z7734 u34 34),Z299⟩,⟨(R Z1222 u20 20),(R Z4794 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2045,Z5810,Z2045,Z2045⟩,⟨(R Z2839 u103 103),Z6684,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z486 76),Z4007,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1412,Z5088,Z1412,Z1412⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u124 Z3088 124),Z6896,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4313,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1531 93),(R Z5371 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3357,(R Z7127 u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z7243,(R u1 Z11 1)⟩,⟨Z923,Z4378,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5442,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6424,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3620,(R Z7590 u34 34),(R u76 Z172 76)⟩,⟨Z1111,Z4615,Z1111,Z1111⟩,⟨Z1940,Z5654,Z1940,Z1940⟩,⟨(R u124 Z2663 124),Z6576,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z356,Z3830,(R (R Z7767 u34 34) u128 128),Z356⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨Z2159,Z5988,Z2159,Z2159⟩,⟨Z2946,(R Z6747 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z530 15),Z4130,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u124 Z1454 124),(R Z5138 u100 100),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3171,(R Z6974 u88 88),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R Z7332 u88 88),(R u65 Z32 65)⟩,⟨Z969,Z4447,Z969,Z969⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5489,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2522,(R Z6464 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3682,(R (R Z7646 u34 34) u88 88),Z247⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨Z1969,(R Z5712 u100 100),Z1969,Z1969⟩,⟨(R u120 Z2763 120),Z6616,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3876,(R Z7814 u128 128),(R u16 Z373 16)⟩,⟨Z1354,Z4853,Z1354,Z1354⟩,⟨Z2187,Z6022,Z2187,Z2187⟩,⟨Z2989,(R Z6840 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z606 76),Z4171,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1488 93),Z5185,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u128 128),Z7003,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R Z7369 u128 128),(R u65 Z69 65)⟩,⟨Z1023,(R Z4515 u100 100),Z1023,Z1023⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6502,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3724,(R Z7691 u34 34),Z286⟩,⟨Z1192,Z4763,Z1192,Z1192⟩,⟨(R (R u39 Z2001 39) u47 47),Z5746,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u39 Z2804 39),Z6658,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,Z4889,Z1386,Z1386⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨(R u124 Z3035 124),Z6863,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z715,(R (R Z4276 u20 20) u100 100),Z715,Z715⟩,⟨(R u29 Z1504 29),(R Z5341 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6262,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3324,(R Z7067 u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,Z7533,(R u65 Z117 65)⟩,⟨(R u29 Z1051 29),Z4551,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,Z5599,Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R Z6543 u34 34),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3765,(R (R Z7740 u34 34) u128 128),(R u39 Z310 39)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4803 u100 100),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z5852,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2878 120),Z6704,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z492,(R Z4012 u100 100),Z492,Z492⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5093,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2247,(R Z6122 u88 88),Z2247,Z2247⟩,⟨(R u124 Z3098 124),Z6923,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4318,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1535 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2454 16),Z6370,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3373,(R Z7135 u34 34),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7251 u34 34),(R u65 Z20 65)⟩,⟨Z930,Z4387,Z930,Z930⟩,⟨(R Z1604 u79 79),Z5455,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z179,Z3651,(R Z7611 u128 128),Z179⟩,⟨Z1119,Z4655,Z1119,Z1119⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3849,Z7776,(R u16 Z361 16)⟩,⟨Z1326,Z4833,Z1326,Z1326⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨(R Z2968 u60 60),Z6798,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4138,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5143,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R (R Z6981 u88 88) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7343 u34 34),(R u1 Z37 1)⟩,⟨Z979,Z4467,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6472 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3688,(R Z7652 u88 88),Z263⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z1974,Z5719,Z1974,Z1974⟩,⟨(R u120 Z2771 120),(R Z6626 u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z392,Z3880,(R Z7826 u128 128),Z392⟩,⟨Z1358,(R Z4859 u100 100),Z1358,Z1358⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3018,(R Z6844 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4188,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1492 93),(R Z5314 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6224,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3268,(R Z7015 u128 128),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7390,Z88⟩,⟨Z1030,Z4527,Z1030,Z1030⟩,⟨(R u39 Z1783 39),Z5540,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),Z6514,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3732,(R Z7704 u128 128),Z290⟩,⟨(R Z1197 u88 88),(R Z4785 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2031 39),(R Z5774 u100 100),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2809 u56 56),Z6666,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z465,Z3992,Z465,Z465⟩,⟨Z1402,Z4897,Z1402,Z1402⟩,⟨Z2232,Z6078,Z2232,Z2232⟩,⟨Z3043,Z6876,Z3043,Z3043⟩⟩,⟨⟨(R Z721 u80 80),(R Z4290 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5353 u20 20) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6274,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z7098,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7540,(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R Z4568 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z6550 u34 34),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3794,(R Z7748 u34 34),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1286 93),Z4811,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5868,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6719 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u76 Z499 76),Z4026,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),Z5110,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6128,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3102 124),Z6950,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4330 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5410 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩,⟨Z3413,(R Z7144 u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R Z7271 u128 128),(R u65 Z24 65)⟩,⟨Z934,Z4403,Z934,Z934⟩,⟨Z1624,Z5462,Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7629 u128 128),(R u1 Z195 1)⟩,⟨Z1138,Z4671,Z1138,Z1138⟩,⟨Z1956,Z5688,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6594,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z3856,Z7789,Z365⟩,⟨Z1330,(R Z4839 u100 100),Z1330,Z1330⟩,⟨Z2177,Z6004,Z2177,Z2177⟩,⟨(R u124 Z2976 124),(R (R Z6819 u34 34) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4147,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1474 29),(R Z5151 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),(R Z6991 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R Z7355 u34 34),(R u1 Z43 1)⟩,⟨Z983,Z4472,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5514,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6482 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z273,Z3710,(R (R Z7666 u88 88) u128 128),Z273⟩,⟨Z1164,Z4753,Z1164,Z1164⟩,⟨(R u39 Z1981 39),Z5732,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2775 120),Z6634,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3884,Z7844,(R (R Z403 u80 80) u88 88)⟩,⟨Z1369,(R Z4866 u100 100),Z1369,Z1369⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u124 Z3026 124),Z6848,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4260 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1496 93),(R Z5321 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z6246 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3286 u56 56) u60 60),Z7022,(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,Z7514,(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),Z4532,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5567,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),(R Z6530 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z295,Z3738,(R Z7726 u128 128),Z295⟩,⟨Z1203,(R (R Z4789 u20 20) u100 100),Z1203,Z1203⟩,⟨(R u39 Z2037 39),Z5797,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2820 120),Z6678,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3996,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1408,(R Z5075 u20 20),Z1408,Z1408⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨(R u124 Z3081 124),(R Z6891 u34 34),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4306 u20 20),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1527 93),(R Z5364 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R Z7111 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7544,Z139⟩,⟨Z1095,(R Z4583 u100 100),Z1095,Z1095⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6560 u34 34),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3800,(R Z7752 u34 34),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z4815,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6724,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,⟨(R u124 Z1446 124),Z5127,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2274 124),Z6134,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6961 u34 34),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6402 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3430,Z7154,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z7178 u34 34),(R u1 Z7 1)⟩,⟨Z920,Z4352,Z920,Z920⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5434,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2494 49),Z6416,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3615,Z7559,(R (R Z165 u12 12) u20 20)⟩,⟨Z1107,Z4602,Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z5646,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6570,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z353,Z3817,(R (R Z7762 u34 34) u128 128),Z353⟩,⟨Z1311,Z4821,Z1311,Z1311⟩,⟨Z2152,(R Z5982 u88 88),Z2152,Z2152⟩,⟨(R u113 Z2934 113),(R Z6738 u34 34),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4047,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1451 76),Z5133,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6146,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6971 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7312,(R u65 Z29 65)⟩,⟨Z962,Z4428,Z962,Z962⟩,⟨(R (R Z1654 u88 88) u128 128),Z5474,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2518 113),(R Z6458 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R (R Z7643 u34 34) u88 88),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z4687,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,(R Z5708 u100 100),Z1963,Z1963⟩,⟨(R Z2756 u56 56),Z6608,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),Z3873,(R Z7802 u128 128),(R u16 Z370 16)⟩,⟨Z1347,(R Z4849 u100 100),Z1347,Z1347⟩,⟨Z2184,Z6016,Z2184,Z2184⟩,⟨(R u124 Z2986 124),(R Z6829 u34 34),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z600 76),Z4166,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1485 93),Z5173,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6202,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u47 47),(R Z6996 u34 34),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z7363,(R u65 Z66 65)⟩,⟨Z1017,Z4508,Z1017,Z1017⟩,⟨(R Z1761 u100 100),Z5526,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6495 u34 34),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3719,(R Z7688 u34 34),Z282⟩,⟨Z1172,Z4759,Z1172,Z1172⟩,⟨(R u39 Z1996 39),Z5741,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2785,(R Z6650 u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z415 1),Z3892,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z4884,Z1381,Z1381⟩,⟨(R Z2215 u47 47),(R Z6062 u34 34),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3032 124),Z6856,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4270 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z6256 u34 34),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,(R Z7041 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7530 u34 34) u128 128),(R u1 Z104 1)⟩,⟨Z1042,Z4545,Z1042,Z1042⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6538 u34 34),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3759,(R Z7735 u34 34),Z300⟩,⟨(R (R Z1223 u20 20) u56 56),Z4799,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2056 u56 56),Z5838,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2867 120),Z6692,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4008,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z6908,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4314,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1532 93),(R Z5372 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u16 Z2451 16),(R Z6362 u34 34),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3359,(R Z7128 u34 34),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,(R Z7247 u128 128),(R u1 Z16 1)⟩,⟨Z924,Z4379,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6426,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z173,Z3642,(R (R Z7596 u34 34) u128 128),Z173⟩,⟨Z1114,Z4619,Z1114,Z1114⟩,⟨(R Z1945 u34 34),Z5656,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6578,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3842,Z7769,(R u16 Z358 16)⟩,⟨Z1321,(R Z4828 u100 100),Z1321,Z1321⟩,⟨(R Z2160 u34 34),(R Z5990 u34 34),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2953,(R Z6778 u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u15 Z531 15),Z4131,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5139,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2306 45),Z6156,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3181,(R Z6975 u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7334 u88 88),(R u65 Z34 65)⟩,⟨Z970,Z4451,Z970,Z970⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5494,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6466 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z257,Z3683,(R (R Z7648 u34 34) u88 88),Z257⟩,⟨Z1149,Z4703,Z1149,Z1149⟩,⟨Z1971,(R Z5715 u100 100),Z1971,Z1971⟩,⟨(R u120 Z2764 120),Z6618,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z380,Z3877,(R Z7816 u128 128),Z380⟩,⟨Z1355,Z4854,Z1355,Z1355⟩,⟨Z2188,Z6024,Z2188,Z2188⟩,⟨Z2991,(R Z6841 u34 34),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z607 76),Z4172,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1489 93),Z5186,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6214,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),Z7004,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R Z7376 u128 128),(R u65 Z70 65)⟩,⟨Z1024,(R Z4516 u100 100),Z1024,Z1024⟩,⟨(R u39 Z1770 39),Z5535,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z6508,Z2575,Z2575⟩⟩,⟨⟨Z287,Z3725,(R Z7694 u34 34),Z287⟩,⟨Z1193,Z4766,Z1193,Z1193⟩,⟨(R (R u39 Z2002 39) u47 47),Z5752,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2805,Z6660,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z4892,Z1394,Z1394⟩,⟨Z2224,Z6070,Z2224,Z2224⟩,⟨Z3037,Z6864,Z3037,Z3037⟩⟩,⟨⟨(R Z718 u80 80),(R Z4280 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6268,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z7086,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3583,Z7537,(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),Z4552,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6544 u34 34),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3767,(R Z7741 u34 34),(R u15 Z314 15)⟩,⟨Z1254,Z4804,Z1254,Z1254⟩,⟨(R u120 Z2076 120),Z5855,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6713,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u76 Z496 76),Z4015,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5097,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2253,(R Z6123 u88 88),Z2253,Z2253⟩,⟨(R (R u124 Z3099 124) u128 128),Z6946,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4319,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u93 Z1536 93),(R Z5385 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2455 16),Z6372,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3375,(R (R Z7136 u34 34) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R Z7254 u34 34),(R u65 Z21 65)⟩,⟨Z931,Z4388,Z931,Z931⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3652,Z7614,(R u76 Z181 76)⟩,⟨Z1120,Z4656,Z1120,Z1120⟩,⟨(R Z1949 u34 34),Z5662,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2705,Z6586,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z362 16),Z3850,Z7777,(R u16 Z362 16)⟩,⟨Z1327,Z4836,Z1327,Z1327⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R Z2970 u60 60),(R Z6805 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5146,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),(R Z6982 u34 34),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,Z7344,(R u1 Z38 1)⟩,⟨Z980,Z4468,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6474 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3691,(R Z7653 u88 88),Z267⟩,⟨Z1158,Z4731,Z1158,Z1158⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z6628 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3881,(R Z7829 u128 128),(R (R Z400 u80 80) u88 88)⟩,⟨Z1359,(R Z4861 u100 100),Z1359,Z1359⟩,⟨Z2199,Z6034,Z2199,Z2199⟩,⟨(R Z3020 u60 60),(R Z6845 u34 34),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4254 u20 20),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5316 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6228,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3274,Z7016,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7394 u128 128),(R u1 Z89 1)⟩,⟨Z1031,Z4528,Z1031,Z1031⟩,⟨Z1789,Z5541,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3733,(R Z7711 u128 128),Z291⟩,⟨(R Z1198 u88 88),(R Z4786 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2032 39),(R Z5781 u100 100),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2815 120),Z6668,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z476,Z3993,Z476,Z476⟩,⟨Z1404,Z4903,Z1404,Z1404⟩,⟨Z2233,Z6080,Z2233,Z2233⟩,⟨Z3044,(R Z6877 u128 128),Z3044,Z3044⟩⟩,⟨⟨Z722,(R Z4292 u20 20),Z722,Z722⟩,⟨(R u29 Z1509 29),(R Z5357 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6276,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,(R Z7106 u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z7541,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z4570 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5607,Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R Z6552 u34 34),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,Z3795,(R Z7749 u34 34),Z329⟩,⟨(R u93 Z1287 93),Z4812,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5875,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6721 u34 34),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),Z4027,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u124 Z1443 124),Z5116,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2269,(R Z6130 u34 34),Z2269,Z2269⟩,⟨(R (R u124 Z3103 124) u128 128),Z6951,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4331 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5411 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u128 128),Z6386,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3417,Z7145,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7277 u128 128),(R u65 Z25 65)⟩,⟨Z936,Z4415,Z936,Z936⟩,⟨(R u16 Z1625 16),Z5463,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2513 113),(R Z6450 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3671,(R (R Z7633 u34 34) u88 88),(R Z218 u13 13)⟩,⟨Z1140,Z4672,Z1140,Z1140⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6596,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z3857,(R Z7790 u128 128),Z366⟩,⟨Z1332,Z4840,Z1332,Z1332⟩,⟨Z2179,Z6006,Z2179,Z2179⟩,⟨Z2978,(R Z6820 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),Z4148,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1477 29),(R Z5152 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6194 u34 34),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R Z6992 u34 34),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R Z7356 u34 34),(R u65 Z62 65)⟩,⟨Z984,Z4487,Z984,Z984⟩,⟨Z1755,Z5516,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6486 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z275,Z3712,(R Z7671 u88 88),Z275⟩,⟨Z1165,Z4754,Z1165,Z1165⟩,⟨(R u39 Z1983 39),Z5733,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2776 120),Z6636,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3885,Z7846,(R (R Z404 u80 80) u88 88)⟩,⟨Z1370,(R Z4867 u100 100),Z1370,Z1370⟩,⟨(R Z2210 u47 47),Z6050,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3028 124),Z6849,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4262 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5322 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z6248 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7024,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7521 u128 128),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z4533,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5572,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),(R Z6532 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z296,Z3739,(R Z7729 u128 128),Z296⟩,⟨Z1204,(R Z4790 u20 20),Z1204,Z1204⟩,⟨(R u39 Z2039 39),Z5802,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2822 120),Z6680,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z482 u12 12),Z3999,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1409,(R Z5077 u20 20),Z1409,Z1409⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨(R u124 Z3082 124),Z6892,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4308 u20 20),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1528 93),(R Z5366 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6288,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,(R (R Z7117 u88 88) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7545 u128 128),Z141⟩,⟨Z1096,(R Z4587 u100 100),Z1096,Z1096⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5633,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6562 u34 34),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3809,(R (R Z7753 u34 34) u128 128),(R Z349 u103 103)⟩,⟨Z1304,(R Z4816 u100 100),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5962,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6725,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,⟨(R u76 Z1447 76),(R Z5128 u100 100),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2275 76),Z6136,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6962,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4343,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5421 u100 100),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6408,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3451,Z7155,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7207,(R u1 Z8 1)⟩,⟨Z921,Z4363,Z921,Z921⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6418,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3617,(R Z7587 u128 128),(R (R Z166 u12 12) u20 20)⟩,⟨Z1108,Z4603,Z1108,Z1108⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6572,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z354,Z3818,(R (R Z7765 u34 34) u128 128),Z354⟩,⟨Z1315,Z4824,Z1315,Z1315⟩,⟨(R Z2157 u34 34),(R Z5984 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2939 113),Z6739,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z528,(R Z4126 u20 20),Z528,Z528⟩,⟨(R u124 Z1452 124),Z5136,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6148,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3158,(R (R Z6972 u34 34) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7313,(R u65 Z30 65)⟩,⟨Z967,(R Z4431 u100 100),Z967,Z967⟩,⟨(R (R Z1655 u80 80) u128 128),Z5476,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),(R Z6460 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R (R Z7644 u34 34) u88 88),(R u65 Z233 65)⟩,⟨Z1146,Z4688,Z1146,Z1146⟩,⟨Z1966,(R Z5710 u100 100),Z1966,Z1966⟩,⟨(R Z2757 u56 56),Z6610,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z371 16),Z3874,Z7810,(R u16 Z371 16)⟩,⟨Z1348,Z4850,Z1348,Z1348⟩,⟨Z2185,Z6018,Z2185,Z2185⟩,⟨(R u124 Z2987 124),(R Z6838 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z601 76),Z4167,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1486 93),Z5176,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6203,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3237 u47 47),(R (R Z7000 u34 34) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,Z7364,(R u65 Z67 65)⟩,⟨Z1018,Z4511,Z1018,Z1018⟩,⟨(R Z1762 u100 100),Z5527,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),(R Z6496 u34 34),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z284,Z3721,(R Z7689 u34 34),Z284⟩,⟨Z1174,Z4761,Z1174,Z1174⟩,⟨(R (R u39 Z1998 39) u47 47),Z5742,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2787,(R Z6652 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z4887,Z1382,Z1382⟩,⟨Z2217,(R Z6064 u34 34),Z2217,Z2217⟩,⟨(R u124 Z3033 124),Z6857,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z688,(R Z4271 u20 20),Z688,Z688⟩,⟨(R u29 Z1502 29),(R Z5331 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6258,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,Z7042,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7531,(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z4547,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6540 u34 34),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R Z7738 u34 34),(R u15 Z308 15)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4800,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),Z5845,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2869 120),Z6694,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4010 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z6911,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4315,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1533 93),(R (R Z5373 u20 20) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2452,Z6366,Z2452,Z2452⟩,⟨Z3366,(R Z7130 u34 34),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R Z7248 u34 34),(R u1 Z18 1)⟩,⟨Z926,Z4380,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3647,Z7600,(R u76 Z175 76)⟩,⟨Z1116,Z4651,Z1116,Z1116⟩,⟨(R Z1946 u34 34),Z5657,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2667 120),Z6580,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z359,Z3843,Z7770,Z359⟩,⟨Z1322,Z4829,Z1322,Z1322⟩,⟨(R Z2161 u34 34),(R Z5992 u34 34),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2964,(R Z6796 u34 34),Z2964,Z2964⟩⟩,⟨⟨(R Z536 u12 12),Z4132,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1456 76),Z5141,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2307 45),Z6164,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3182,(R Z6976 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7336 u88 88),Z35⟩,⟨Z971,Z4452,Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6468 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3684,(R (R Z7649 u34 34) u88 88),Z261⟩,⟨Z1153,Z4704,Z1153,Z1153⟩,⟨Z1972,(R Z5716 u100 100),Z1972,Z1972⟩,⟨Z2769,Z6620,Z2769,Z2769⟩⟩,⟨⟨Z383,Z3878,Z7818,Z383⟩,⟨Z1356,Z4857,Z1356,Z1356⟩,⟨Z2189,(R Z6026 u128 128),Z2189,Z2189⟩,⟨Z2997,(R Z6842 u34 34),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z611 76),Z4183,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1490 93),Z5192,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6218,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),Z7006,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7377,(R u65 Z71 65)⟩,⟨Z1025,Z4519,Z1025,Z1025⟩,⟨(R u39 Z1771 39),Z5536,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2576 49),Z6510,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z288,Z3727,(R (R Z7696 u34 34) u128 128),Z288⟩,⟨(R Z1195 u88 88),Z4767,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5756 u100 100),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u39 Z2806 39),Z6662,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,⟨Z1395,Z4893,Z1395,Z1395⟩,⟨Z2229,Z6074,Z2229,Z2229⟩,⟨Z3038,(R Z6868 u128 128),Z3038,Z3038⟩⟩,⟨⟨(R Z719 u80 80),(R Z4286 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5347 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6270,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z7087,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R Z7538 u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R Z4555 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5602,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R Z6546 u34 34),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3774,(R Z7742 u34 34),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 Z1255 29),Z4806,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5856,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6717,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u76 Z497 76),Z4016,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5103,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6124 u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6947 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4327,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,(R Z5398 u20 20),Z1552,Z1552⟩,⟨(R Z2456 u47 47),Z6374,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3376,Z7137,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7258,(R u65 Z22 65)⟩,⟨Z932,Z4395,Z932,Z932⟩,⟨Z1621,Z5458,Z1621,Z1621⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3653,(R Z7617 u128 128),(R u76 Z184 76)⟩,⟨Z1127,Z4667,Z1127,Z1127⟩,⟨(R Z1950 u34 34),(R Z5667 u100 100),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z3854,(R Z7781 u128 128),Z363⟩,⟨Z1328,Z4837,Z1328,Z1328⟩,⟨Z2173,Z6000,Z2173,Z2173⟩,⟨(R u124 Z2973 124),(R Z6817 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4143,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1469 29),Z5147,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),Z6983,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R Z7352 u128 128),(R u1 Z40 1)⟩,⟨Z981,Z4470,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6478 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3707,(R Z7658 u88 88),Z268⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u120 Z2773 120),Z6630,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3882,(R Z7831 u128 128),(R Z401 u80 80)⟩,⟨Z1360,(R Z4862 u100 100),Z1360,Z1360⟩,⟨Z2204,Z6036,Z2204,Z2204⟩,⟨(R Z3021 u60 60),(R Z6846 u34 34),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4256 u20 20),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1494 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6238,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3280,Z7017,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,Z7493,(R u1 Z90 1)⟩,⟨Z1035,Z4530,Z1035,Z1035⟩,⟨Z1811,(R Z5546 u100 100),Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z3735,(R Z7717 u128 128),Z293⟩,⟨(R Z1199 u88 88),(R Z4787 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2034 39),(R Z5782 u100 100),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2817 120),(R Z6672 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z478,Z3994,Z478,Z478⟩,⟨Z1406,(R Z5073 u20 20),Z1406,Z1406⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨Z3051,(R Z6880 u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4294 u20 20),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1510 29),(R Z5358 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6278,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3337,(R (R Z7108 u34 34) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,Z7542,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z4571 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u34 34),(R Z5611 u100 100),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2626,(R Z6554 u34 34),Z2626,Z2626⟩⟩,⟨⟨Z332,Z3797,(R Z7750 u34 34),Z332⟩,⟨(R u93 Z1292 93),Z4813,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5935,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6722,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),Z4028,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1444,(R Z5117 u100 100),Z1444,Z1444⟩,⟨(R u124 Z2271 124),(R Z6131 u34 34),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6953,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4332 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5417 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2483 u80 80),Z6390,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3422,(R Z7151 u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7285,(R u65 Z26 65)⟩,⟨(R Z957 u20 20),Z4417,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1626 16),(R Z5464 u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2514 113),(R Z6451 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7634 u88 88),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z4674,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨Z2731,Z6602,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z367 16),Z3861,(R Z7793 u128 128),(R u16 Z367 16)⟩,⟨Z1333,Z4842,Z1333,Z1333⟩,⟨Z2180,Z6008,Z2180,Z2180⟩,⟨(R u124 Z2983 124),(R Z6821 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4151 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1479 29),Z5158,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2319 109),(R Z6196 u34 34),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R Z6993 u34 34),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R Z7359 u34 34),(R u65 Z63 65)⟩,⟨Z985,Z4495,Z985,Z985⟩,⟨Z1756,Z5519,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6490 u88 88) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3715,(R (R Z7672 u88 88) u128 128),Z276⟩,⟨Z1167,Z4756,Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z5736,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2777,Z6638,Z2777,Z2777⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3886,(R Z7848 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨Z1374,Z4869,Z1374,Z1374⟩,⟨(R Z2211 u47 47),(R Z6054 u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3029 124),Z6850,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4265 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5325 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6252,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3290 u56 56) u60 60),(R Z7026 u128 128),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R Z7522 u34 34),(R u1 Z101 1)⟩,⟨Z1039,Z4534,Z1039,Z1039⟩,⟨(R Z1815 u100 100),Z5579,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2590 49),(R Z6534 u34 34),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z297,Z3741,(R Z7731 u128 128),Z297⟩,⟨Z1209,(R Z4792 u20 20),Z1209,Z1209⟩,⟨Z2041,Z5805,Z2041,Z2041⟩,⟨Z2828,Z6682,Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),Z4005,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1410,(R (R Z5078 u20 20) u100 100),Z1410,Z1410⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨(R u124 Z3086 124),Z6894,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4310 u20 20),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1529 93),(R Z5367 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,Z7119,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3601,Z7546,(R (R Z162 u12 12) u20 20)⟩,⟨Z1098,(R Z4588 u100 100),Z1098,Z1098⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5638,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6564 u34 34),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3811,(R (R Z7758 u34 34) u128 128),(R (R Z350 u79 79) u103 103)⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6726,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,Z4043,Z510,Z510⟩,⟨(R u124 Z1448 124),Z5129,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6138,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6964,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z905 u20 20),Z4347,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6410 u34 34),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3452,(R Z7157 u128 128),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37828 ok37828)
