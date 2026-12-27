import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 810734797835190288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 828739305504964620) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 139646433132560) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 7896125293534955274286) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8855504637150434525356) (lf 1130531062167699512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 900819987475267638) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 8560172030501967134728) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832607389) (lf 1135017070347386952) (lf 14832607389) (lf 14832607389)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 8855401037858544992332) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 918828887084204048) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 109962706092076) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 1130537656821645332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 107213926793232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 756690505747988508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630351) (lf 9298239972726016966702) (lf 1630351) (lf 1630351)) (node (lf 140203907735727) (lf 1130522267014070342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 963877534184423468) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 774706003769131038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 12214599734) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 108861046964236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12886196380) (lf 688195) (lf 12886196380) (lf 12886196380)) (node (lf 16980091061) (lf 810740297540993064) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 786516) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 7969876236634862157862) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 819754091852234768) (lf 3154485291) (lf 3154485291)) (node (lf 12101460469257547055112) (lf 1080958476085887020) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 1130504672546062372) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 878294296783290396) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 9371729701549977747484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 9298023803242437673012) (lf 7718215763) (lf 7718215763)) (node (lf 16175194349) (lf 1130538762373087342) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870385950048390) (lf 107214464090164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 9371756724247253647390) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 112163071557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549869) (lf 134149948997646) (lf 16980549869) (lf 16980549869))) (node (node (lf 88255274414891845003001860) (lf 138546787385411) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 139652339056726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 11068532857727317475340) (lf 1080969471201902608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638012041) (lf 7084369475098456277038) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 12349300792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480967) (lf 10469531676) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 112160655638556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 8855401024664405458996) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933621256) (lf 963875879145463872) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1007679) (lf 86867861733406) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 918844280784126024) (lf 8389402717) (lf 8389402717)) (node (lf 17114734785) (lf 101165136543766) (lf 17114734785) (lf 17114734785))) (node (node (lf 30239724216359) (lf 756690501989793808) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 1144006672785342504) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 16845438984) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 8707908139066776682552) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1144001175226662928) (lf 31338833174565) (lf 31338833174565)) (node (lf 918844288368394372) (lf 8855247897879028072492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 1130531059214909452) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3441021) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 16107044880) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906480325) (lf 11677630510) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 900812289282998307) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091735) (lf 9372080982320913285148) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 918834385984782390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 8560262102494514708488) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960965571011592206) (lf 112156629106755) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 774711501327269928) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1080976068271931468) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 7231952429390097743908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 11543085072) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 16845553686) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42332338626571) (lf 13086916624) (lf 42332338626571) (lf 42332338626571)) (node (lf 12282405043) (lf 774704904257503260) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 9372080992216517935150) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 1130538759688732742) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9371720695450234617886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777878) (lf 9372026953419035902006) (lf 1777878) (lf 1777878)) (node (lf 1040507) (lf 134149814779916) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 138551552344148) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9371756729744811786280) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1144046255204073556) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 118759604551736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 1080962874132037648) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 131952938975276) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1130537657895387172) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 819740898585133084) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 7527091322972686172188) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9298059832039456702516) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 5534689829625983565832) (lf 16175177961) (lf 16175177961))) (node (node (lf 5972877333) (lf 13087703092) (lf 5972877333) (lf 5972877333)) (node (lf 105565532897460) (lf 9297978755151535980574) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 12885590080) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 6789077440436839301140) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063557) (lf 16107724912) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 112161460944936) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 16912449632) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 129756868477016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 109956800512016) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 8855256906177794457646) (lf 5167996939) (lf 5167996939)) (node (lf 130307900154029) (lf 16845946950) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 85768350105628) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1135006070466150452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798484) (lf 101164197019656) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286299) (lf 1080969471201902627) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 1144001175227105310) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1080973869248577608) (lf 6241820701) (lf 6241820701)) (node (lf 139654890127552) (lf 135249997512726) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 100617059377319) (lf 819740897712504848) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 138549740404776) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 891787497707888648) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8560262135479863541828) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 1080956277062172688) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1130493676355878932) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 3359103) (lf 109962438189188) (lf 109962438189188)) (node (lf 131403384971431) (lf 17046683664) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 117659421818926) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 972885279906660420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626131) (lf 107213658783784) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 8855193846986918133790) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 12214501430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 8707529812508821061644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12819095703) (lf 13691805772) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 131955086458956) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 819750793317302288) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 11543412780) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 1130522263792844822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42333143965709) (lf 131954482479120) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 9371720694350722990108) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 100067638165556) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 1130537661385048152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145171) (lf 1144021519279570988) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 8855220868584682405918) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 7527172407557188288576) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 8707836057283482812428) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 100066832859176) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1080981565830070358) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 918834384642424848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 139649520484396) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25839664226315) (lf 918841536836894748) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573461) (lf 864776896805077020) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 112162266251316) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 82472499068936) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825377289) (lf 918834384642424867) (lf 3825377289) (lf 3825377289)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 101165002326036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 16912449603) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1134999473396285480) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 139654083887216) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 130857453863016) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 112155823800336) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 864786792409727022) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 16846225512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149534722342920) (lf 963857187447791646) (lf 149534722342920) (lf 149534722342920)) (node (lf 65424767508503) (lf 963856088607408156) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 9372026952319524274228) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 127552476479496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 9298122870339612098590) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 13422559304) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 85767544340496) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 783720898799976492) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1130531058946473992) (lf 7986815079) (lf 7986815079)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 783720896249823248) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 864785692092792876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 1130511268542185492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 711654508668895260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958091) (lf 11677728814) (lf 1958091) (lf 1958091)) (node (lf 132507192090799) (lf 1130534361507938372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966516703378) (lf 900827139401121836) (lf 98966516703378) (lf 98966516703378)) (node (lf 105015642742935) (lf 6641602572536254922782) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 8855401025763917086774) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 91268860657676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 6443139139) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 95668786282536) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818524) (lf 14362001492) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457297) (lf 135251071254566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 1080959575597105168) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 8855401020266358947884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 1130537656955863062) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112710479093899) (lf 138551552344080) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 783712103512260636) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174915785) (lf 864790090139303988) (lf 16174915785) (lf 16174915785)) (node (lf 202317723713644) (lf 1130537662458789992) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 118209782145159) (lf 11678277678) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 7527082316872943042590) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 9371846814931498893376) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 7969741115451901263886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 131954482479200) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 900812290088566824) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 131955757547606) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 127556503011396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 1135007169977434128) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 7896017207143898185774) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162339885) (lf 1130534359494672422) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 96217938911371) (lf 85768349966364) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 918820091528314908) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 12080283700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 7231862342004387381256) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683465875464) (lf 900825483422752832) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1007677) (lf 918821191845249054) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 9372026958916594040896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114718431) (lf 7969822183543728963604) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412490009117514285188) (lf 17047249022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9371909852132142661672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130484879457419272) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1140924421) (lf 3252619) (lf 1140924421) (lf 1140924421)) (node (lf 1062952877763674252) (lf 117653516222480) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 9371810776238875213870) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 16846340214) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1080949679992864796) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 7527136373262611120182) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 7969822176946659196936) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10478164998020038606860) (lf 963880284506996808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 1144001175227203614) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 112156629172300) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 107763145932836) (lf 3293443) (lf 3293443))) (node (node (lf 127005338427527) (lf 1144000075715018768) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 95669054717996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130538755527983112) (lf 7449927751) (lf 7449927751)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 1080950779503951888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 810742496564248620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130504670935449612) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049777679) (lf 14362001424) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 112161863598126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368015970476) (lf 1130533261190987832) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9298239962830412316700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 109963377180726) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 7969885227341442498568) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8117414155484147122316) (lf 1144024269602144328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 139648580960286) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 117661435084876) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 94563637493776) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 7896125292435443646508) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 1130538756333289492) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 107214061027344) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 92369446043676) (lf 1466419) (lf 1466419)) (node (lf 1958111) (lf 9372026949020989390894) (lf 1958111) (lf 1958111)) (node (lf 16175194287) (lf 1130531063107223622) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 107213927219244) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1135007169977778230) (lf 5973385289) (lf 5973385289)) (node (lf 1144050110474928310) (lf 118756651761676) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12886196380) (lf 1597524) (lf 12886196380) (lf 12886196380)) (node (lf 12684992669) (lf 7896017203845363302440) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 139646433230932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 8560262118987189125158) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 864790088797028368) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 11543511084) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 891802896575283236) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 810733701276532764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 7896107282434980642868) (lf 7718232147) (lf 7718232147)) (node (lf 16175194345) (lf 76974940848136) (lf 16175194345) (lf 16175194345))) (node (node (lf 963870386419851398) (lf 12080021539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 7527091324072197799966) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 9298077853035035983936) (lf 1827037) (lf 1827037)) (node (lf 16980549853) (lf 135249460641806) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413531813) (lf 139646433230915) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 16107044960) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 12885426192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906121) (lf 7527091332868290822190) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 12349038648) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 9298077833243826683932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 117659824472116) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 7231871349203642138632) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 105564055797824) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 1080950779504394270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 918844281589432392) (lf 6510321693) (lf 6510321693)) (node (lf 16980517057) (lf 108861718052886) (lf 16980517057) (lf 16980517057))) (node (node (lf 88859811084653856798556166) (lf 774704900767711248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581245) (lf 131952670539816) (lf 1581245) (lf 1581245)) (node (lf 15906676901) (lf 1130504670667014152) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 9003074058645175894072) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 819747494782369808) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 98967589650476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 16845488142) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3473789) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594852366) (lf 1135039055815114768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 1135002771931168814) (lf 13758931085) (lf 13758931085)) (node (lf 62129856929839) (lf 891820483057057819) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5704491029) (lf 918826693899681832) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 6420223629252828135454) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 8855355989767643299894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 9002983960264349253640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399830) (lf 112163273048140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 94569274638376) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 13690994764) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 7969822192339821985828) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 1135001672419213328) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 1130504671606538262) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559941) (lf 6442999824) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148170899) (lf 8855211860285916020764) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 7379517383576880857140) (lf 16040681615) (lf 16040681615)) (node (lf 140203773452463) (lf 1130531064315183192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 138550679928886) (lf 14564376776) (lf 14564376776)) (node (lf 1007731) (lf 135249326424076) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 139646433132611) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 16912449620) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 127555697705016) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 12080021520) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 9298239971626505338924) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 1130538757407031332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828892453707914) (lf 878301993364799516) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025331) (lf 819740899725983772) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 9371846808334429126708) (lf 16309182611) (lf 16309182611)) (node (lf 1974509) (lf 81372987424776) (lf 1974509) (lf 1974509))) (node (node (lf 3825393673) (lf 1135006070465912884) (lf 3825393673) (lf 3825393673)) (node (lf 101717040857256) (lf 7527136360068471586846) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827027) (lf 1144019866924777536) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 7969669061156398088212) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1135039060579942512) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 963862685006069800) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 17046683744) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 130856380121176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 109957605818384) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328511995280900106) (lf 100067235512366) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091621) (lf 14496235547) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1224988445433233416) (lf 900827138461597726) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 10469670940) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1144013269855109172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798452) (lf 107761266884616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302683) (lf 1080971125838446656) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 963857188119035934) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 13422461000) (lf 8389369933) (lf 8389369933)) (node (lf 17047617728) (lf 7969822184643240591382) (lf 17047617728) (lf 17047617728))) (node (node (lf 96218610196615) (lf 864776894657298448) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 139649252048936) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1130512367248523272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 8560262136579375169606) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 11274616848) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 819749696624312364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 16845537300) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 1144052852273938448) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 9298122879135705120814) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291503) (lf 1130522266879852612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 11275624488) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 92369580261406) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1135007169977679926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 82472767504396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579351) (lf 1135019269370642508) (lf 14966579351) (lf 14966579351)) (node (lf 8389107741) (lf 7379481348182792060968) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 138552156323916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 118758396592166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 864786790262095888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 1135001672419541036) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461608) (lf 1130531059885998102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217707533) (lf 1335312) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 6641611578635998052380) (lf 16308920467) (lf 16308920467)) (node (lf 1679561) (lf 9297978767246163886132) (lf 1679561) (lf 1679561)) (node (lf 1974385) (lf 1130538760896692312) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488007) (lf 918841538044854318) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 95668115193886) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 900825484228100160) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 82472901722126) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 14362083414) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 135252279214136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 100061195714576) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 9372080991117006307372) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930637) (lf 1130512369261789222) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25839664226311) (lf 89620667334684) (lf 25839664226311) (lf 25839664226311)) (node (lf 103916265447573) (lf 105563585773596) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 9298077846437966217268) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395719213236274) (lf 6789077433839769534472) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5972860937) (lf 12215148598) (lf 5972860937) (lf 5972860937)) (node (lf 499763) (lf 9298059819944828796958) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 12885688384) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 118757188632596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565637) (lf 16913031292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 1144006672785244200) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 9372081028500401651824) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 135255903092846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 1080976068271767568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 8855301942174068244526) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 16846258284) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149534722326536) (lf 107212987695134) (lf 149534722326536) (lf 149534722326536)) (node (lf 30239992635415) (lf 8855401011470265925660) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 138550545711156) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908754148) (lf 130851011411976) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10478020865789331144716) (lf 1135012667535679552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 1080950779504492574) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 138551887888456) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139))) (node (node (lf 127004935774343) (lf 1080949679992307728) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130533257969762312) (lf 7047274567) (lf 7047274567)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 810742494416699408) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504384708614) (lf 864785692898099244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040712) (lf 1130512368053829652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 711654509474201628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663119) (lf 1135002771931267118) (lf 1663119) (lf 1663119)) (node (lf 16175194343) (lf 1130537660042870852) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 918828892922937388) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322663) (lf 7527046288075924013086) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 117659958689846) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 7969741114352389636108) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12953313437) (lf 13087014996) (lf 12953313437) (lf 12953313437)) (node (lf 16980123837) (lf 9371729708147047514152) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 1135024762163740756) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490065) (lf 7231952430489609371686) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 11677319184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1130538756467507222) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 139651063988240) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 8855220867485170778140) (lf 64325255864357) (lf 64325255864357)) (node (lf 16107798728) (lf 864790090944610356) (lf 16107798728) (lf 16107798728)) (node (lf 202317723713640) (lf 1130538761970434152) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 819742003734659206) (lf 13087653934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 810734800788160542) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 918839882737614912) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675216444) (lf 101164599672846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078370853) (lf 1335392) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 7896107275837910876200) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 130855037943876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 1144014369366392848) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 98967723868206) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1130537658029604902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480971) (lf 107212853477404) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 7896125283639350624284) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1135006070466052148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 7969732104954111623176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056275651919880) (lf 918839882200670272) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516147) (lf 8855355976573503766558) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 138551351017536) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 8707691946493453205524) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 1144052852273938467) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 1080956277062631464) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 1130485978969063432) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 8707755016679445807160) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751602697) (lf 3277175) (lf 2751602697) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 131948912214032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 900815588623450158) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1130511270958104632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 1134993975838007326) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 10469769244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 864791190456238134) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 9002839845076273135624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312397) (lf 1080973874818842696) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 131951999451166) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 13690896460) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 108862657576996) (lf 3326211) (lf 3326211))) (node (node (lf 127005875298439) (lf 756691601501437968) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 9297942734051098345516) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 1130485979237498892) (lf 7986798663) (lf 7986798663)) (lf 3547567))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 10603446288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 7896017206044386557996) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 972862741059141644) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142112669538808283150) (lf 786448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980237) (lf 963865983540953134) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 1130534360702631992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 918834385179476022) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975162455) (lf 8560181037701221892104) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302559) (lf 112155823800387) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 9372080983420424912926) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 9298122895628379537484) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 94564442800144) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503909063) (lf 918828888426643500) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960214593576) (lf 1130493676490096662) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 15944059559947) (lf 105557613084688) (lf 15944059559947) (lf 15944059559947)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 1826959) (lf 138550143057966) (lf 1826959) (lf 1826959)) (node (lf 17114718443) (lf 1130534361642156102) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 1080958476085461027) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1144014369366736950) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 127552744914956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1573022) (lf 138549404860500) (lf 1573022) (lf 1573022)) (node (lf 16980091053) (lf 810740298346299432) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 16107044948) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 107764488110136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 900818886352863248) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1135001672419639340) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 1130512369127571492) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 98966515908636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 900818887963639860) (lf 5839151123) (lf 5839151123)) (node (lf 16175194345) (lf 78074452492296) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675913) (lf 12080930868) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719529) (lf 819742000042917918) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 9371864829330008408128) (lf 1810643) (lf 1810643)) (node (lf 16980484317) (lf 7969822180245194080270) (lf 16980484317) (lf 16980484317))) (node (node (lf 95119098552453) (lf 139651063988320) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 918826688598081576) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1135039055815114848) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 1144019866924613648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262138234951729288) (lf 819750795330633774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 16845832248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745353871) (lf 1135014318951071772) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9371864809538799108124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 9371909858729212428340) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 7969741112153366380552) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253979) (lf 105559559266368) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 10603888670) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 112163608428616) (lf 6241820749) (lf 6241820749)) (node (lf 17047716080) (lf 118757322850326) (lf 17047716080) (lf 17047716080))) (node (node (lf 88859811120682653817520134) (lf 783712100156669968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 9298239969427482083368) (lf 1581241) (lf 1581241)) (node (lf 16443547845) (lf 882780298318929928) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 7969885260326791331908) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 900812289282998288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 9297969755648862617644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1144046255204073488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906611405) (lf 1144009971320127534) (lf 15906611405) (lf 15906611405)) (node (lf 62129856897071) (lf 1130512371275055172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5704687637) (lf 92369916166184) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 7527028273677414498334) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 112162400469046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 81373255860236) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399822) (lf 1080976073842098252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 9297933724652820332584) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 1135019264605683788) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 9002839860469435924516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 1144008871808172048) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 94564443127852) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 882787994900324374) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740152582149) (lf 13087014928) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308936883) (lf 94568469331996) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 819754093865517108) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1130533263338471512) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 1135014320024813612) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777864) (lf 139650191573046) (lf 1777864) (lf 1777864)) (node (lf 2072827) (lf 7969822179145682452492) (lf 2072827) (lf 2072827))) (node (node (lf 352291) (lf 139651063988308) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 7527091329569755938856) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 17046683732) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 129754720993336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 1135006070465789968) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 9372026947921477763116) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 16845684774) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828892453707908) (lf 900827138327379996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771729391762) (lf 7896125296833490157620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974505) (lf 6789068426640514777096) (lf 1974505) (lf 1974505))) (node (node (lf 5972877321) (lf 1144021519816441908) (lf 5972877321) (lf 5972877321)) (node (lf 105565532897448) (lf 864777996316704798) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 963875879816708160) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 90169885884436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905424130181) (lf 1144046259834699888) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 92365419872296) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1144052852273938528) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 134154915053656) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 1080973869248479248) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 7527136368864564609070) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 14496522328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1224988445433233416) (lf 918841536971112478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 1134992876326518812) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 131953475846196) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 108860778528776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1135017065582329928) (lf 6241755165) (lf 6241755165)) (node (lf 16913400000) (lf 8707691947592964833302) (lf 16913400000) (lf 16913400000))) (node (node (lf 127005338443943) (lf 900805692213133328) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 972852292208517128) (lf 1892455) (lf 1892455)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 1134999473395925008) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664485213765386246) (lf 100067101294636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 1130504671472320532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 6198817663272125448220) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 1130531062973005892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733704834072708) (lf 1144006675268616232) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 9371702681051725103134) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1144014369366638646) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 8707538819708075819020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 1144026468625399884) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 783718699776720936) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 139651667968076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 127554489745446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 95663149137936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 1144008871808499756) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855486620552901755048) (lf 1130533258909286422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217805837) (lf 548880) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 783712102706954268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1974477) (lf 9371765743541136310324) (lf 1974477) (lf 1974477)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532423) (lf 107214061338670) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 9297942726354516951070) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 109964048269376) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 1135024766928781398) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 864783493874843688) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1135024762163822678) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 108864805060676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 1080963973643681808) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 7084360467899201519662) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1130522264866586662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 107212853379100) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 109961632350236) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 98962489638964) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 7969669054559328321544) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155861) (lf 12214362166) (lf 5973155861) (lf 5973155861)) (node (lf 499755) (lf 918821191039942686) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1144019866924875840) (lf 1728667) (lf 1728667)) (node (lf 17114783983) (lf 129752305074196) (lf 17114783983) (lf 17114783983))) (node (node (lf 6641602578041397330052) (lf 17046986878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 963862685677174824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 139654889193596) (lf 6778560549) (lf 6778560549)) (node (lf 3522861) (lf 7969876246530466807864) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 13690830864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 105564793733166) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 16846274670) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 139650057355316) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 134149546344456) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164980977407000588) (lf 1135014321366990912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466523) (lf 10603986974) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 139651399532616) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 10469212176) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 783720899605282860) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 10920724715757726105608) (lf 819749693805658128) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430052551) (lf 105564659515436) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960349040680) (lf 1130522263658627092) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 107212852920336) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 86871887822876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827015) (lf 1144009971320225838) (lf 1827015) (lf 1827015)) (node (lf 132507192058031) (lf 1130538759554515012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733704834072708) (lf 918841537910636588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 774706002963824670) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 9371909859828724056118) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 101164465455116) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12886196380) (lf 131954482479188) (lf 12886196380) (lf 12886196380)) (node (lf 12685058221) (lf 6715425583125804515368) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802136) (lf 1144031961552699476) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522833) (lf 7969822193439333613606) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 1135002771930857488) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 11007123492) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 878288799225069596) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 8855301945472603127860) (lf 1728595) (lf 1728595)) (node (lf 202317723697256) (lf 1130537662727225452) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 963857191810515078) (lf 1135014320159031342) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 8855247890182446678046) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 7896125303430559924288) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 118756785979406) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608610) (lf 786499) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 900812290893873192) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 9372026971011221946454) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 118760544075846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 900825483422728208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638143177) (lf 9297969756748374245422) (lf 15638143177) (lf 15638143177)) (node (lf 110016382146554406048989228) (lf 1130538757541249062) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 918820092333621276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1144013269855010868) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933637652) (lf 918841539252813888) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 139650862661696) (lf 6510321749) (lf 6510321749)) (node (lf 17114833137) (lf 90170020102166) (lf 17114833137) (lf 17114833137))) (node (node (lf 8412526040113556504708) (lf 1144052852273938499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 11275075624) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 1130493675550572552) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8707836081472738623544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899086345) (lf 3449251) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763625100) (lf 688144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 109962840309806) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 1130512370469748792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 1135014319085289502) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1134992876326617116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 105565330604086) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908639412) (lf 7305793433487435923464) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14832345237) (lf 13423108168) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 9298239963929923944478) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1135019264605585484) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935))) (node (node (lf 6715398561535624495238) (lf 774706000279355408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 9371729710346070769708) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 16845471756) (lf 7986798631) (lf 7986798631)) (lf 3178821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1134993975837704208) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 810742497369554988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1130522263121756172) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3416479) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142328850567594852390) (lf 138546787385360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 95663954755630) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1130537659237564472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1946329107) (lf 864783498371137576) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 139648446742556) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 7896125297933001785398) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162423) (lf 9002902895471056437256) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551816850382935736334) (lf 112163272949836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 6641602578033813061672) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 9371909871923351961676) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1080958476085461008) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 112161729380396) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 1130494776001740822) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740152582155) (lf 112163272884240) (lf 24740152582155) (lf 24740152582155)) (node (lf 7717969971) (lf 774704903452196892) (lf 7717969971) (lf 7717969971)) (node (lf 1958031) (lf 139649654702126) (lf 1958031) (lf 1958031)) (node (lf 16040943791) (lf 1130537660177088582) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 1080971124496269356) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 9297933719155262193694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376776) (lf 131953610063926) (lf 14564376776) (lf 14564376776)) (node (lf 1024123) (lf 129751768203276) (lf 1024123) (lf 1024123))) (node (node (lf 1573020) (lf 138546787287107) (lf 1573020) (lf 1573020)) (node (lf 16980091037) (lf 98967321215016) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1135039055815114836) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 108863999754296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 98961684070416) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1144008871808598060) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1130522264732368932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 810733699330375708) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 109963242962996) (lf 16309215443) (lf 16309215443)) (node (lf 1974511) (lf 6789041405042750504968) (lf 1974511) (lf 1974511))) (node (node (lf 3825393685) (lf 12080144436) (lf 3825393685) (lf 3825393685)) (node (lf 106115288703145) (lf 100066161770526) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 1080969471202066496) (lf 1810635) (lf 1810635)) (node (lf 139104127525053) (lf 82473304375316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692598437) (lf 16107462768) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 918826689403387944) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1144046255204073568) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 127557845188696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 918844280247222288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 819750796135940142) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 16845930564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 1144021518205829148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 963856087936303132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 12080382004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 9002758780282980319240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 107215269396544) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 1134993975838146590) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 9298077857433082495048) (lf 8389369941) (lf 8389369941)) (node (lf 17047716032) (lf 129752439291926) (lf 17047716032) (lf 17047716032))) (node (node (lf 88859811120685952352403462) (lf 810733698323546128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 9372026945722454507560) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130511267736879112) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 92364614205456) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026932878448541828) (lf 9371756731943835041836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1130485979774369812) (lf 16577781959) (lf 16577781959))) (node (node (lf 109962438189190) (lf 3539325) (lf 109962438189190) (lf 109962438189190)) (node (lf 96218744414351) (lf 16912449552) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 963865984212058158) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574767) (lf 972885277557686299) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 92369916264488) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 756691605259616286) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 9298077847537477845046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 7969660049559096819724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546511) (lf 13691543628) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 9371720700947792756776) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 1144026463994642508) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 8560262117887677497380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 810743593928343568) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 1080958476085788716) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 1130511268676403222) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957921293) (lf 131948912074768) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 819754094670823476) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 1130534362850115672) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 1144008871808172067) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 783713203023888414) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 9372080996614564446262) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 8707691942095406694412) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 14362632278) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 819747497601056808) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1144052852273938516) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 130854232637496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 1144013269854748688) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 138550008840236) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 1130504672680280102) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 918823944650850332) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 864776895999770652) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 8855355988668131672116) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 7969660047360073564168) (lf 1990771) (lf 1990771))) (node (node (lf 5973155863) (lf 900827140072210486) (lf 5973155863) (lf 5973155863)) (node (lf 105565532881064) (lf 900806792530427934) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 117660629778496) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 16912769148) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 11274977320) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 138554572243056) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 135254426697816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 13422362640) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 864786791604420654) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 16846094424) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 149534722342924) (lf 107212987596830) (lf 149534722342924) (lf 149534722342924)) (node (lf 65424767508519) (lf 1144000075715477532) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 9298239976024551850036) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 118756383326216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 117658348077086) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 117661166649416) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371))) (node (node (lf 100616656707719) (lf 918820090991050768) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130522262853320712) (lf 7449944167) (lf 7449944167)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 1144006672784883728) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 9371765739143089799212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 882786895388696596) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663175) (lf 1080959575597514798) (lf 1663175) (lf 1663175)) (node (lf 16175194347) (lf 1130533261996294212) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771907383428) (lf 878297596391964716) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418967) (lf 6420241643651337650206) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 963870382258569270) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 90169349013516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579343) (lf 117653516222531) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 783718700582027304) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 117654187327572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440913) (lf 129753513033766) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 963865983540641808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 963864884700430380) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110232232) (lf 1130534358420930582) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95118293049483) (lf 1597456) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 1974473) (lf 7379562419573154644020) (lf 1974473) (lf 1974473)) (node (lf 1657386792662171752) (lf 1130534363923857512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782210711) (lf 107214061436974) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 6715425577628246376478) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 9298059838636526469184) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 91268994875406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 131952334995552) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 105564391079976) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1144031961552781398) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 118760409858116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 12214255632) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 810743596075876398) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 1130531060959739942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448974183116652550) (lf 89620667432988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 9298059818845317169180) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1080962874132299828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 90169080578056) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155849) (lf 13087719478) (lf 5973155849) (lf 5973155849)) (node (lf 499739) (lf 7896125284738862252062) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 131954281152576) (lf 2056395) (lf 2056395)) (node (lf 17114783967) (lf 134150351650836) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526040113757855906) (lf 17046683715) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 117659019165736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 1130480481410842632) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 8707746009480191049784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3162487) (lf 1140924423) (lf 1140924423)) (node (lf 1062944631225090188) (lf 1135019264605519888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 16846323828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 10603749406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 9371909845535072895004) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 7379562420672666271798) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754100) (lf 7231952413996934955016) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10478164998020038606868) (lf 109956800512067) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 1134993975838244894) (lf 2056371) (lf 2056371)) (node (lf 138553297830044) (lf 963882476215369804) (lf 138553297830044) (lf 138553297830044)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 1134992876326060048) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1130537656016338952) (lf 7986864231) (lf 7986864231)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 900814488306286608) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 9371810775139363586092) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 1130531059751780372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 107212987154448) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 756690504942682140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958087) (lf 131953073193006) (lf 1958087) (lf 1958087)) (node (lf 17114734831) (lf 972886377069330459) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966516703364) (lf 94563637682220) (lf 98966516703364) (lf 98966516703364)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1080963973644025910) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280234678) (lf 107761535320076) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1294492) (lf 1335380) (lf 1294492) (lf 1294492)) (node (lf 12685058205) (lf 7379508369780556333096) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 131948912312404) (lf 843877) (lf 843877)) (node (lf 3358995) (lf 9002839861568947552294) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1144009971319816208) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9371909854331165917228) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 16845668388) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 756694358065217564) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 9297942725255005323292) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 105565196386356) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1130537662861443182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851410) (lf 98962489499700) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11511056563710617616424) (lf 98966650126366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 680011) (lf 918839883542921280) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 127552879132686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 1597536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 109962437656616) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 138552827412566) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 127556637229126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 918839882200645648) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14564270217) (lf 9371756733043346669614) (lf 14564270217) (lf 14564270217)) (node (lf 110016824868412175078228012) (lf 12348489755) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 96217938911367) (lf 10940022812) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 8855355975473992138780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 963869282746941492) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 91268592222216) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933637640) (lf 105558753960000) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516123) (lf 9298077834343338311710) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 9372081002112122585152) (lf 6510321741) (lf 6510321741)) (node (lf 17114833089) (lf 91269531746326) (lf 17114833089) (lf 17114833089))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 1134999473396383784) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 1130494775062216712) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9076770962947600744504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 138546787287056) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 918829987132964910) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368016167084) (lf 1130522266074546232) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1144000075715575836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 9371810780636921724982) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 13423370312) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150015983770) (lf 9372026940224896368670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 963882476886474828) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707362447522) (lf 783713199668314128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 7084360466799689891884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 828739301008433164) (lf 6912794663) (lf 6912794663)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b543a086f2a29309341bf5147805a44828a2c5d90df1450e0d585ff03c9089e3038226a283203c89c81e2a27f05ec02080cca27b005408b513b8012005416c811aa27320ec3e45137900e1ff289ac6090eaa437c899c5b70d6144c62e2862089eb13d42788558a25f44ac310512d882e44ae85a8852a25306441bf512782f6045a892c67f224716dc379512187ce17442678402a17b1fb44088416882b0fa420a451187e2111c85e450f8a1e152c288511f8daa17942e0511d89a2100a88dc52d083a14a2425c3ef10954466020817b21a90b9e17c82e6a22f17ec27284188f1f20ec3c7511580c20232193c60f00ca10a2192c32506da0c9a889c03921d542b60d490aca2231bcc156868685cf06ac173510f807a0194046487982820034044479390f21e4a886c00d001204ea885c00902790b9e2fa805903c90b8e173836705c541062c3841d0a11330603890408dfb1bf4660839117fd1bf61c38381070630320a1c039010e004c064413f8286005409f4337866e1bf2884c3af0afe427237ec33d197d1bde07c81148d0f1bf42d486f68d071a1c2d38682a20f1c9c2b580b3214a196c131910591161f4e43687d28fab1fec3ea51038be61882880c241051543fe2f481dca1fb0c741888234a1f7025c06250f9825a03fc172834886170c2c183837e840b0f241e68204a1ef0f1c18f50f581f204f2879c5a521e3169c3584add81662b7242dc7ed10b5201e43f8807082d06fe0d4802f04b606fa877c0f9023543b604b80e6a1d7025c06447238e5e1cb43b3471f8e3e16c439150e98366439e3088204a1cb0f0482450e38992162c28450e185fa225644a87e390fa1f8a86fc6090eaa1c7286ec3ef0bd2103a86dc27504fa091c06350d98e3a1c6c18e850aa1af0c4428550d5812e031a869c16f02d2031a439c88110e543460da824700491e2e029878aa19f0bbc0f250cd802e1702865c5ff082f0fa420b50c987d2017420c487590ca21d2863c2a906fd43160d9860d0b811efe02f90a88f1b02043df88810f19430e3e288528f170fa420b8081100e21fc3c550c1848a0a5a710ce870572388285fc4d7111220a643e882890d31c9c43450bd807e103285dc5c10e621b6c2ac50b98c0218ca442c8850eff1dfc41f859688030f9c20050b787d2104a85ac87f100d42ce0d481be8e731c9c39c50b180c2022239bc7270e6d42be39886d70ab142b615c85cb00660702855c5c908721882854c245013a039a066c0f9022d032e065800b0199427684e8596a14f05941da8125031542161d69084a14b0e4432d873ca1470e1c2b090a18af6427e2cc909d87b6426e42288470fed047e3c087b482330464006811e812306c401e85e705ae08ac0ed408f812200240475099809210223bac4c90942142a3b9c0070eea1dca242c09b090a032284bc5010ab142562cc875321273ff441e509190821e8e43e87a2a11f0f3c3ad508d8bb6101a113c1b3061a089c101506b87e241aa845c31d20d92aae04e828f01cd0016002800115554226158837ea10f0aa41905081831e42040735085870e0f6a841c0490235420600d813ca0ff02cc556507d81f205023adc72f0eb51f9643287e4a0f70fbc20784b3081941e683a862090c31a54429887f10c141de24b849d09fe156283ad06f10a941ce2f4804b081541c60c7813b0036039a837c8810f7d41b636a8720a0d713e42248428a0d303ec1bf506781f21f0e02382db02351df63be87c2814305bc0504aab8b92188481a8402906302c40598aaa8f6320c43d84fd38bde17c47e95065838a0092830c4a120c1413682687b0a0c71a2414e47898f621e2441e8598a0c3127c14e505f87ca3d8282ec72f040a1834308875aa0b7184410150598366081282bc0ff0275415607c813aa0a70914828c6af209f039414e504d912620f2825c0e52093091414e5047a07a1662822c1b30c26081242fc87910bd410e36a86f28fff22043ff50418c26080a415c893105540fe3d3883e8fa3221c3e8503da00a20fa418c893110520be423883090071d746ad47818f0220ba3e0c80310761f0281dc571092940e61cb9024a06f1f7c43e87a8a06b1ffc440885490d721ac35c50338fbe21f44445031848a0a62817c6030c6140b61228679038e09d231cc5a50e3918de31b85a50c7140ae3d6888ca053028c32490249123182438e486b9122224c43347838f0621aa80ac38f2029409e0da81b706fd40961228278a0471cb41d2867b0e91226e393889aa0170eac80550218fe21e9e44387a6a03f40341eb479b8fee03bc3c2c7850f3540760e1839d04e51f7644387dca0370fcc1fa8558a03312fc27550178caa098a80ac56f0caa1cf2809c2a9202309141ce837ea01f058c2b78176a01b40143f8500b854a0bf244dc56f0e75212e2f2840c8f8b21fc3e247f991360f5c3c3c7870ff11dc63b8884b0b4540261458897912e1f6643687d88faf224c3eb500781f20092434c6b90e7a21a4802c8871109400e3f7900191261ec27ffc8990f73211c3dc4ffd912622427fdc0a304f13fe61ce82749fef224444987ee9feb0d741314ff3875a3fc61c2816307b602bc3fb81790f5b1e143d64fef82c602bc0bc80ef0b3b1e9c443879487bf0f7c61380b114510f7e05780b514e90f761ef835107b9166e2ce852f0b353fb619983ab07b9) (ReplayFast.packedGroup 6 0x440a402c39d2049134601b85d509a20ae43bec8050efa0702268c4d10805481601e91cea40705ec0cf51418c024502900c03d011147fe01e81d483cb0bb40f251fd8b0e14228fdc03d010d47e622f808e83c717d410981e2a3ef0a548fac60d20b1429614a90a4a3e70f2419151f189961b74081518b80b6462a845c611211547be13691db8c82476a8f6c597102e20fa8f5c491081d47a615482dca3cf184410051e582f60b8a8f1c24d0b81081610291dea3c340d42cf51df8b1e06628eec64323b7026412851d9a06a186a8ebc3e50349475630085d70d7e18ca8e9c3c9034947461e5837ea39f018404351cd8fe60f7253cc51b14f1472e2f0840e94f3148453c51c982e2069a8aac05922a9471e0bd8118a38b1b6c266512f8be6105c2e4912ea387171c31051c18daa46528dfc5d1080546ee2c783c9033146b601f85db0815468e15482dea33308d4047517d80ca022287cc2ed21f145e61558102a2831b0c31851378452447e031808aa187180c8be4625a1863dda311c5f3226d167e312859f0c454476429861aa22f16440cc4e4588e20282721ce431c8a1562883c5c90c3d43e686590dda272450a86cc5d70c611f2e86588110f96078a861cf7f04223dba852c60d040142063098428a0e31814214505d81f243e280bd01b2331405630890d8a01701b4861487980ce21e27f7c38f1fdd224e02091ba910f17d48d145f98bf2450243fc391220d21f602590dc90f7019c838487180ce4202436c1b320b921961c8901690a30fbc8df484f80da46b2423c3ef223d21161f49116907701748bc433787a60cda41cc7272149200e3b0880282ef058c0bb418782ca061a0c6c16503191cfe393873e837b06a40de41c1835207020bcc16302f105ce0b1817282eb058c0ba43ff87ce0ffa41bc32d2015062e0b2818a831305940c441e78356079a20cc3e90831078e0d581e28e9f1ca43a747518e521d423a6c7290e9920d639390148e771c9c39d441b87d2106a39ec7270e791d4e39487528ff710e488e47bb8ff61eea3d7c7fb0f5d1e763fd879c9047211c42247ed908e208a3bdc7ed0ef51e463f687908f3f20ec3cf477990761de2407c83b101d20864368820902b21b440a47cd90da1f323ccc86d0f31204e43e88128fbf21f43ef4817910e205a3bbc8870eed207e443881e9033224c40c40f7912603da3f0c8930fc12076432887a8fd321fc3f4476f90fe1dba369c8710da5168e42885a29037213c2d145419072150240cc8350a81205e41b854088d7207423547eb903211aa3f4c81708d51e7e40d846a86c71fac1b147778fd20d8a07bc79f01ed001e3bb80068edf1dbc00347798ef2001a3bdc77b000d44963a085df2249450e02e9142840b06cc10250ff836243fa0dfc5cf037d432e02e90caa15b085c856509987de4262846c3ef211941ae037906a955701a4555410382da040a370c7310dc109460da8250840306cc10041ff836607fa0c1c169030507760d881dc83b706c40ed41d78362075a0ecc1b103b107f60d981fc88130fbc204440f87de103a323c7330c8d10a61f88428856b06dc15a44cd87ea13320eac1b103a906660b581988e931cb43a4489b8726226a205c3ef0815101e1f78406a0b701b482d48818b1a2202426c60f1099089e0368226a08b01c4822507387de41ca811c571204546fe245840aa34b0dcc1b78320a18706cc0fe813701cd104e2f983e9225e104a836c439234909f6188906c83cb17d40d590c303c909de13b836904f946f635a861aa23b00d488e51bb82f6045400d80c4864f113c1f884f7064d46e631e867ca36f06140d251b5832204ea809c3c7202546b607c91aca367137429451b180c608948a747cb8fda1f2a8aac21122a946be1e681a4a35b0c740a051ab807642c28d4c05f011146563049194a32f18243aa9196a17b17cc85e51a78282003404351a5806a42ac81a911ca34708442fe90c3a186188282dc1b3063a416a8d0c5510a25467e0d9830f0c2207fa8a7c1b3229d467641f8827910e209a88ec3e70b9244728c5c3e92315466e308830f20d946668578559020213328cbd1330e35100e1f38402a2cf06ac0f25155835617d48b35141835645541419140a32b1d5438d519381d20202873c06d03660c74873514b8bbe452a8c8c5f3082d463e0bd8114998306cc660518d81ba00928c5c4e1083146261f2834e99830c34660409b813615623bfc77f104d45662f9912ca29f18448a7485b8f22216c30f48818d5e423a281c50322b112b62568558909b0fc4037850708511a5634a85a310c6220442650958afa42528c3c46d0ab1461601d808ca307063c09e5181807e02228bfc58d20351f9e44987e706c545f636a871aa2f7175c31e86bf0d0145e61769142a2ef06cc6605175807602222d0c5a10e1510361f7840ca2e700ec04351718bb245be3018632a2db15442a68508a2d700e40435169807202228b3c2ed03c945962a88508a2c70c441a6516184fe1a528afc2d305920dfa2fec1ab0bf9197631d865ca2bb1b7438e515b8b6616d40125139a272203a8acc4fd0ab1455e2c38558a2ab17e420b515382f6010406350bda17a1f2a18dc31506360dfa8a8c881109a168a101c1b3040521de43f8876a19f0b6437c45fd8bfa433a8a7c30f040545361f3802d0805448e891867ca297)) (q (ReplayFast.packedGroup 6 0xf648109314a7330ef43a8525d872615bc3d3900502ee497444d53978ace042c1c98176a72b07a487b52498b0249229c9c38307a94bae203857325d54e462b492e0a71f16148008ffd03160bc43a853678ada4d9a9c6c3cd01ca06629c5c57d0b2d4e1e9c385c10e620ab480853898556496a9c3c1ed0d3a40c2703c57b0ac6165a702ce071c0a15629c2c137237514f67fe87530e9e14f417a87e6a707063491d80f0a703160c093818aa6ff146c2cd537d8afe1ca42cc9095107a1a2480090e5019e06329bdc46d204619ec81d82770bca012c83d53798b2e4dde8498750a6eb145c80c523d878e48f29b9c37306ce070c13a525b85320a7404b925aa6e30e7492682de82f315bc0bc536f82f24db63d7888f0e794dae03490e8a6d31e240c65367816205e29b2c2dd0222434288bc3d1222d0bae1758284a6c7010c13881dca29f087c8a753618bbe4caa9afc5f30b92440c016885510a61ffc85a84030603146499742ff86020d6c17f535d81f648aa0f1c05103c54d6e2e491d9228d4d66024840ea37b17148de53578bb614429aac0370baa100a9a9c06120f94d4679a8f3704163b129a7c12702522d1a891c5df22454d363a08764a697122433e5349885618c29a3c32320891f2e02e87ca8bf301742fc50cd803243329a2c27104651f2e2ff87caa3d7043408589e6a387178402291eaa25b44b48e153438b921002823d0470e794cfe021933ea683181c319533f8bc609c40ec478d8baa00dc3c690b2a67b01b418681fca67716140c653398b8a084c30f53378ade0e4c39e5335a0060f62904c0712411299e3e987f4943f11ec40c440b8bc200fc22b840a93db299c4f680b5143d4cce0b4816b0341495e2c29256a607011c9815331816a2862279c05309e54cbe0298418a65b05b40b48047022d4cae31e90c4a6530fbc1f88464a2b717c431047c98bc2114c205c489081505be0b6816f22b5106e3e4880f08354c9e1778b9c8c3b1ad430e532582d205ac0cf532388fa10f420053218ac24b9e2bf92e6a63f181c100531d89ee0c8a98dc3f10961201e2158806a6330ebc1ec478b88621e2a98bc12703114c5605a8178a627147c537531187ea0fc428543d78ac20f5a987c3d90fc61fca986c1b503660a5a985c563249d4c26097813500494c1e2be872902c6158c40b53058a5a143a981c2db259d4c06125829ca5ff1bbc37885c0a5fb01ec0794d518af615f46a852fb8b62169437c52f98ac64b8297bc56325c24bd681f8596a5e7158c97092f1a07e1662977d04d0b354bb62cd80ef0f3b1e7442452eb8bca212c20692e9817e060a2a6c5510a9a1432973c18d04cf41342cb426184ce0d5413052e59ffa40041de92ad031a1a24971c0cf096146862c391a109614b861c780af02f14b7e1e183d10ed54b762368494a5b73e947d4843b1dd14b660f4829aa5af13bc2ac52d5897e146426d52d38ad6491494852d187064a4a967c5e703b94b3637184daa597161c21384b0853f1abc14dc29f06de0a6a41cc55f110a20e2964d2bd04654b1e0f48324a58b42bc26652c38dfe0c82960c1e9257f469414c52bd8bba07720ebcfb103ae3dda95dc7cf25731f5c14252b78c2207fa95ac24110fd4ace2648102a5631f5c3e7528980d207f2444d28911114abe34792ad877a16143a952ab9f5a1d047d852a988ea0282953c5e303b14976082925ca54b03ec08d51338b6244ca951c56b0e794a86186806d20a94a7e36e91f6a0c7033c831529d8f721f6a94dc1e905314a663aa8320a52f179c2f18748a52b104425852938482098a948c65b0ad61cfa947c56b10714a360f58024a517041426c52899052136a943c74104ed4a160fa90f6a5071de42d152818e1e1c5493fc66d0cc6170293ec3b10ea149ee1c686e70e7520be41784eaa4f31a3c3a95277838608ca93ac5e1081949ce0f7831e87af0f5c938d00d0e791fb63f6847e912b22543a85033871a40cc39d526f8c1a07fa936cffd0ea549ae1058f94a4d309cc933c5e303b549961c9856f0c921cf2931c1c324be49863a08274a4bf070c16f525d8dc60b8292dc06900494966329873690d721ac3a95257877a1d447ff818ca4ab42bc37c52538c9209e2928c7091b71493e0848176a06740cc162524d86e609d2581c65b1605492e1e0829ca4931c243a85247890220843d5482f905e22623f6c7ed1119075e2f381d6a48b222c4108482a48709cc920c2490cf9075602381d4a47f048437f8322a47b07a414b523b8f321eda91cc5dd007a07623e0c037241a1f04890523780ce401a8fbc0fb05691b1603491f68c6b1b1431a52358c021b1431951bf89aa46fa919c5e908a62142852c069214948c62fa90aaa45f010c0ec522d86fe48ae36c82b4a45308048098202a44f01b41868202a44b011c2f382db03b513ce2f984370056172c279522384a20dfa910c64304a1487e2db85a70df1464e014804f2325487607c82d50235486e2f4921a90b717a442d521b88a6216e025840c89e7216c04044ed89e613b42ac52198f1e216431052178506078a90ac26906fd212e024884a90a3011442844ad895212b2909c17b21f5484616a81daa41b0aec906520f8bb218c2906c5d30381105e2188416a41711bc32340d785520c8a049c0930506035a904c6130401481e2f381daa0eb00dc21781c120ea) (q (ReplayFast.packedGroup 6 0x1d2c12294c9834a413e1e6904ea98f02f413950198a324062a02c137064535e609282fc8e971d2c6e44bbda03a0dcc16e474b8e96069c5de83871af2223c3c39085193135e61a182a923061b8c39d87390ad6159c3248d79018652825ded40527ee50f41c383d90fe61e8c3fa87991ae201f4a62815f02421d9c0d29117019e03c23a5c74b177953162918da0a983017c8ef4bbda80a023c5ee8bbd00f635c4a608dcb2963161c1e587172961530e3618ef0a98314ac6d9851d1ddd44762c290a68e0f1c0c3838771223952fe03691a08e971d2c3b354bda56e41140fe806d0a1d2ef6a0294b9069a023c774807b00fa2ef21eac3ab07a95036807889b020a5032a5dc03b05b952e619e8333175d52de2c883d10d8952d615580f905b952ce38b875aa9631a7c3ad54af867a2f72a56c383293d52ae12283a10ce21d2416b8274a953077c19254a782d24ebc1bf504f8d46413aa52cb2127222d82a51c67126e551d62b89474a8a7514c12e54a1838609daa3ac46d092a12cc42d52d1a5a20e0c3e89474a93f0b741bf81b9047e0972a4ec74925fe526e12686468a774e4c53392d085e7400406a82f30a760632a4ccc9916ea4f3c6d954978e86406c97f54959102500c3088298a927072416e549183920b8aa47c3a11f5a1d2497f86ab1f5e4f5c35a86031f5552360dc82dea9170f3c35582990c224f5aa18c6ff1101367e62093911b3d1b16a1886c527ad52263a082e2a90f372ca42c75d1b91520e1c29366a9032e5c06a8b0ea8df51bc0c1538986da0dcc9c4547fa4f651f67ff818aa47f49ec91f818aa8f7216ca3cc5450aa21252a3bc1b905c551d63f883daa8e706dca0b5063a55a418c99d536f81464dbaa0cc6af283151c6399824906fd0bce0b290010fae0bcc3f3546f8ae6362a9f9c58527e514f629e8286a8db501c078546b80be022aa34c6550482097aa08c0c32821519e1ce837f05ba51960e790d0a8670384a1954638d9a08eaa30c1c30469517e02f8232a8bb0a8c3f3545b877206328c6c0e3231951660b682ab2021508e2b7839328a205da06fc0df2845515e38b8322a3e30e7c155811105c247c437952e982264ba2a2acf3b25123e42a29c1b905b94f3e06a83b9279d5146815889aa89f1f4c3d5544d817a0092a25c0b31e4d512637982dea88f1bcca1b53af873a09a49d7544580da0802a21c5191b41510637982e0a87f04440898024a7f712d49fd543d86663482a1dc373053150e61ce8373059a09caa1bc39d05be0b840e8817d20361702a1ac4cd0ab150ce06d8024a863439c436942f80d2445aa16c1df210d1b16362886d00da0662996c2e105be4cb41bf542b847e0dfaa14cdc318864ee457d542786e60da41bc91e2a84b0dcc1b482dea8470364012531b87e64c6aa10c84f05c1507e68b8127168950762b3873c93730b7c170804703b126de4db89b90b81506e32a8c24a8330f3c825464788e6191aa0bc2ab004950561ce9011204e0ab42e042f3850a0bcc0c3536d872215bc9b693baa8271cf42b38da0a82315cc0c1540fa67e0b92a06c6e305c94f4e38a93d2a817092c012540983d6037c14d54078f0a1fdaa02c4b70ed9500e14c93f905394ffe1cf816905524ffa237c46f08e20942847c3d103491b6e397908f0ab2183c36d84fd0e41500612582a0a7ff0f3c39787150e1e478e81391e306fd4ff664c8c431b1609049d853f7875a4fda17fd117053604840ef82fea7f7310c9e38d8aa7f301a41015021a0420f72940c69f0b1a0f2c940875aa7ef0eac63353f5855a0dfa9f9c0d503194fc664c80d516e94fbe2d485a50e414ed69da82e4a7db0dfc81382490b814f661ce93d8a7d701b443653e983a209da99ad335214d4f9e80d90d0a7cb006c0a053e38db617029f0c05f222d4f7e2c881a4a7bb018c0fe53db813a09429ecc275058e0dfa9ebc59107a21d6a9eac17b05c94f4e38785c0a763196c9d853d18492482a9e7c58303194f363d39366a7971a2435c53c98746030c13c53c7870e4a3c43f888f06ba4f163c383daa7870f241bf53c183864dcc16e53bf8256160c0c552a38ca64a8a9dec1cb04794eee2b792e0a77320d42b7902b25c14eae9d5873ca76f0cf41ee53b586e609ea9d9c2cd04f54ec60598262a75f05ec16e53ad8d2e1a6c2e051f3855247ca9d5c5671b454ea60e1823ca7330e740e89375848a09d29afc0b325f91a7620e850e8d331a6434e85c087ab0ccc1ea50958e5242529adc42f26bd4ce621f935aa26f118489b53178bea4ce21ebc38707ad41d62ea9074a25f10bc89752eb8bca4baa93cc3bb24f1497e2bd9374a37b17bc8de515b8b8e456a20bc053082d493e2c19316a4630e2c9275217842248c28c1c39d24bd13ce10c84f28e57019c8c1416780a2485a07bc16701ed1b4e39586d288d70fac235479f87d61e7a3f4c3eb0fd11fae1f587eaa71b0e3c98a527b8b0a4e62924c3b7249105e61c98178a37f159c93d51478876451a01ac035237d4a4603090f4908b0e44948405b80b621129b1c58f27194d762f19362a6b30b449ae52398bca4d628d6c22f2471116e22d91aca10301c484050ff809643fa9d3c72d02d20e9c3a486750cca4e962ac84c70b814e8e1de90011ffa16149cc818b0dfe048428653a1879e1aac9cfc1ed20614e762af8598a62b15b498a539b8ada) (ReplayFast.packedGroup 6 0xaa418f4bdb80c24f820ffc74b03fe354a5dec3730556480a3d8c393281907fe1f281fe8eaf42a41bf450584d60dfa228cffd249107fe3a5839d08a2259c4b1875703fe070c28282a903de0b740d381130f61141622881a50e9611443ab81ff03862ef45ed41ff957207fc0d291970552258c4b382010c2253ec19141ff98e22ed40ff81fd2512181c036850501aa477c5a647578e9611443ab8cfb034a0aa418f896312ce54023abc4510eae070c11981a5177b2ef43a5896312ce069ca9087b183860e749b247578e96114463881e1176915e6a1991de88a337241ce84510eae070c779936f055207bc8c182dd0dc6067c0b494f902f605f4088901d04ee0dec8688649229624dc479901b13360c8c06a85790ace04840c487b10e6d4dbe0e1839d28aa08f4303819f02d252048c182dd26de51c40bd82770d9219f4259920ea903070ca2a823d033e0dcc9b9901d0d92030c0bd912305c551560e181b3073a018c5de90590b66067c9b2d44d203a0dcc9b24ef39b921d5c3ca819b15f52f6e11e8607232e41623abc4511de62ae435b82a90eae181c9b794368eaf3bcc2288c99033e2ae435b82a917b601a403683230eae50ae9f8850497b7067c1ce8ab90d6e0aa4a7c8169241208042d986110c1a0c8c5ed8f43294e0dfc55590d10222060c799c5430a8e12c25edc121033e05a40ef9481161e0ee40c387b70fb22f6c705942b05092f6e587819f02d22aaca95837f0d961cbc5ed950717c11ade0ef81ff256e07f4944860700da1adc5cb8c67165e01ec19a81251da51ade79986b701aa54a45a25447a6de18caa1bc6cd0c654dbe1ce95188a0b3b142828f3a9e873784732821b1ce13cce5d794811e6651541788f42a32f01a4a7e4ef388a253fc154950308a20e74a7f82a902d64824036818f032604b410085b10b6616943068ef306fe43440e794489e6f11b42584ef38aae12c255cc0632a3d235e03d868f1de51ade76294550a0b086c79f4451873a372428281c3046608d435b819f02d61e5446d88d7157211441548321230651c430186d50bb217023cac1c3073a0e4c3ca918305ba1b8c082889b2056403a3cac56f07260dcc9b9901d0c924dba35bcbbd03860e743ca918305ba17640bd8111203a09dc37981b5048e1b242d885bd0d6d1e565de81b706e60aac9b9901d0bae1b2406180b70cfa16e42d786b7804a020c318449380c204ea228c505038608cc5de8235073a066c79b849323060b7489e81050bb21b8c1ce816b0926185c03a81c31b920224228862f08c61d943978591222e0dfc37980cf047e1b5436b875b0a1e1a2425585590ab61adc3248277014654340758ae915e254143ca46b78e6e220c44587d70f060a2c35b83b31a3d124e0b581b706e60ddc1559373203a1b243b28591222e017c04b90d5004a124c80d4f37838608cc5de8e61846a0184488c4610111141664c952505520c7ca5d8321073a54bc0cf87571222529c282806702723cdc8cb8ee91cc203a478e5197aa6650dc8cb4f379dbe3cdc0748f18a86f083c10894c32a652446a988e648a0b0e74154816928e253e4813837f12221c4438c81310a0a43442d5944692230e7409e90f5296a0b840e890428eaf0e74154816928e21bfc488890f29022c3c92b8be10e5e4f4c38a870f0eae529c0e89527286d54ce1078ec505063bcaa98ce4d041e3782a97c2a9063e05ac0c7812d026652ec5ee82a9073a54bc7748e651f223cec10580e906fe3ddc1348f1caa5f0aa4a3255278bbe09daa32c39d137e01ec76f8de104120dfca328ed6aa4b5494a93552d8c061d6aa95d0a921da09e2a93d527172e319ca94c07b066a3ba2a93cd2103c22f72a92d5232a3e018402f93f11a423cec79982ed1e6d548ea8f952180c253020f0c1e1066a3e42a8fc39d22e645ac04381cf05ba54761b98272977b070c1ce803b00722ef2a8dc58b0e3d54660e885d905bd545e1bf85570141545630880690401544e02f950f010d5446301871caa1f002c0735509aa12319aa86c1790b3a03aaa85c1e12a1104ae2c183bd249204aca3e55099a3e2d14692950787725352a82c82725a952ee1ce80612976021aa81c3230c22080403491deaa0304cca7dc12d29f6069aa5dc1cf297553fe0fe928929fb01b48ef54fb82d60e74a7c90d1004a0dfc05b8557031e0282a7cc39d039e044c16e4ee183c20cd4770544d817a5132a7bd4b529eb01840a054f3807209caa78d325202539867308f3b06fe53be03390a8a9db4ab444c87b922393ffe12282972062033c3448fff267553ae0e89370a9d353546e251a780c2469aa73c00d0281519e1548ee91cca519c18f832300c6479aa33c2a902d604cc0969466a9cb018c10154e3848a413c3b25467a2e6519aa70c731282951361ce817b016e505c16e5203a03a02dca264fd381aa3cea7e8c2dd240640727e0cf231dde03a479e4fbb9f963f1c35a8fc8837b081c11a904500c647d4a6c8fc11fa23e0c7e990750b963eec0de803f20de022442a94df885618829c3c5291f51198e9cc8663270d53760669362a9b708f411a94d980c643a28fac06323e9535e07290e4a9ab1a3c9f98fff9ffe4ab2a69c1f1064149ce09992728e970f4c3a554d18b0249e23a5c74b0ed9148e2918160a99f44348e754cd848a413aa65c3cd20214e6633693988e97)))) (q (q (ReplayFast.packedGroup 6 0x1d2433386710cee05a40f081c3037a1cb48c182e3036e0db415682a905560414089876b28ca50f41ee87f30f4606942c894b720361704a43823900ea056409085788d7707840e181ff073a1aec3a093748d7707fc37886ef290215d40b481e1038606f4396839d0d760cac1a182d90596060c0d280a328ca4ebc1e885910d8a409ca38901b0b820f743fa879901e601d403e82370c5235c29d7d3af037a1daa35dd3af037a1aec3b581ff290215d40b481e1037a1cb41ce83cb204e50bc9efd3df20351aee0ff874128ca07fca1e93af290215d40b481e1037a1cb43b583dd0fea1e0c0d286bb0b22406a35dc76b0de21bbc0b481c30e5a0e740d292df0b221b1481394a306e609eca268bdb0472185c35d8dc2a85f0aa41ce947f079651c235dc6bb0d1250baa51c59107a205a40e1839d05ba53e41bf9471022217048688bdb0472521e300952ca75f07fca40857502d207840e181bd0e5a1cd41ce86712946528413a80bd016e0dbc0da9465275e0cac1a182d9034a0f743f78ffd1a420874a4392491b664c249598578a75f07840e181ff0ce20e7413a94a129464ebca40c1bd034d4b8e40f8799090603bc23392e2a8ff0f2c15486f125fe4f4ca6953d58d4a4f52a17d3d70c06191c97f53718c2e08e2935c56926e11416876800921a907860ff81bd034e15d40d2932503c21cb41ce947f0cee19c4333834d05520f241bf90270a0a1d043b582e50b22044c088901b28ce4f4c868942f0651480e9018f7f24d63bc2a3fc1bd03fe51940d3857503c20e743a489b717ba0cac1ee87f50f32028c97e547d819e03ba901d203042608647b75467832604cc09693e6a8cb06f46a954558ad20e149b8c10b02ed498e0c98c70a0a7017c0318296843b163c80d41e1843a06f40ff872d264a069c2ba81e10e820e744db94a71fa30dcc1678274936f0e7413b82db030507862ba872d073a1d244db837303c2414c17141e1873a0b340f049b7873a0dfc13582de926f52bc6a9421d837a474c1b781bd034a087496f47cd81d23ba210ec1bd03fe0e743388d5304ea09e4a1e81b901462f741ee87f50f9a24dc0ef807b043924de1ee87f50f323e4407986cd04263eaa0f0c271030506f60ff839d03c20d1c0e181bd07820914931901d04ea0ab433b867b0e820b8c88c9153053a0a5c00f932a837b0e740ff81e1068e070c3b1872d1fa21d7c0de82a923060b7493186ef0de21d0c3a08379036a092413b913f18e20c8c0f885c1136e1c6c49b89c520360eec2c594d511e506f60ff839d03c20d1c7e8875f03861d8c3968253056e4c9481393710cee199c33d87412306509417182ad203a01048a98013003e06f29b8c1ff0e5a0e740f08fd1068e4c94813875f03861d8c12982b726e609d49b8827705ba51c437786f1275e010408b8023002a06f62e0942b0c0e370c6e5823d19321a3c0de542b846a08cc31480889fa3070c1a3839d06da0dbc1e18fd083c30f940f053e1a39e53040434505873a0b1c28252039dae083476f4fff82164b520f0c1ff0e5a078499290131ffd44f609093629fff07fc1ce81e107821d7c122872d227a06dc1568fff27c2066ca1582950c1a080c00c806d24060664995854328aa09d2a15c39d07821cb4a2c824521ca500c2d9942aa7c307841e081ff073a1d7c7ff872d227a0ab40db9459048a067c2ba944727c21834101801928aa09d433b932aa8ab0ab41ce81d1059e4cac3a45447873a073ca634fff848a0a5c0728ffea857037c0e7827304ea030488c9488a7c309141e090e5280616cc8c65361873a073ca794fff9b963ffc5ba513d848a0e7455cd32506fd07860ff875f03c22f7246bd173007644f235bc3351a4107860ff839d0d6e05ac1e1876303c20aa4a388c9926c22ae49ee8dcb11ae370a9eec60d0d614d860f082a918e252ec099812d02d626fca32807b28cd078664c8d2129fe078235bc1ff0e5a0e741f08763033e05a435b82a906fe4f7455c8aab26c250aa9eecdcb232e2dd235bd509066a3264a858f9127ba1ada9eac6a925fd4d96a3886b0a6c3181ca2351978b0a0ef4154832118e2403e37f812128fd2ef6058817492cf02dc050496387264d9a331c689255907fe0ff8663078a423a46dc393201d198e33187668f2b49fc3a5c6470b81198e1f081ff83fe198c0d241ff8f2a465c3a5866312c6259c0ff8245073a05ac9b2860d27c2236c9b185a903a2489c03681a704ea09cc5de936127a94d9682581fe8f2b1d2c6e481ff0cc6465ca2a81a50e5e258c4b3816b26ca40440f58bbd0f2a2b42a2ac663034a07fc122904f0cc61da2a06c3bd0b0a51f495653f9855a1c729f0c73327c1198e1f28662a7c318f49ec4663a32e06cc0ff82450cc64f840e1901d03d6067c4df944ca7c3198c0ff91970366067c0b493f903ee404c3978765273226fc9f053f983fe198c8cb8ab9048a4dbc3b28bdd0d464394a0180690c0e2dd46908335024a01ec7698f4328b204ea9f0d4f10e621ccc2e0536f8d5e22043089402a0a705ec13948dba9c24312331c39d03fe465c0d982451b9205ac0cd936f03861e5413a88db0cc6414c3b2536f83fe465ca71936582d60914397948b202648a49fc806d222d465e0ff91972061480e0048013073a074413a82730cf2031a8cbc6af0d461d927ffc3bd1ffd3bce257850e98e3) (ReplayFast.packedGroup 6 0xe7c0c6872d14ce0f4429781bd0aea310c12b87490c92354c1c193f7193650f43f88e5f1cc61f443a782a30eee090464c4257837a14cc0c68a6716e6310c1e8872d073e05a43718b6107064fdc64d943d0fe24aac6ff823f04ae0dfc1678f7696c314bc6a94a678a5e2dcc299818d0aea1cb41cf8169193251dc5b092630e9219246a983ad0706326c5338dc6a4c714cc0b4839f031a1cb45b98b610792409c154837f193215d429781bd28ee09046a983ad0706326c3f887d128a6060c08981111bfe1bbc1e482a90e5a24dc4df9273004a0274127809f25864bfc26681f124c6156294ec4c90ab138061cf811329252d8664c8533073e0634297947704821dac57c8d530706326ca1e87f11c0219bc5b0922f8166362a8f2c10502c138067008dca9bff398c6ff4e018a5e06f4299818d193251dc1208af91aa60e0ca1e8c9b0fe21ca46ffc6e30fa215d41cf8e5f25561ddc151945303063c74981825b1eed371e15491e48a5f14bc5b9cb730349326e1c183da96e732640de818d0ec61d7ca0a824116e5325e2c38f3696e707fc94e8b74831b2dcc0c6876c990f1ed43d1815c831b06346e44bf582f60bce17094b5215e1bca0c6c533033651dc1c88c9904821c9c0c683c516e6370c32a82f31106504a179cb75077205949f8900105e61f9c0c394991a420a8c090945696e70634a60948496c31f4412e81b91bfe0b8c0bd8e0093171d840d248678dc6041496a473f82d2406c2b9898a8a5f066c29942f5a96a48bc16e418d8a6606340f0c19b0ecd0636299839f037a530c3b48bf50a5e07fc433839105ea0aa41df81e116f2371c6d186550ace1cf4441888b20021f4c0c694690dc652320f0c2f5072209040ff81e116e62d8432a868f0ace1cfc441873c85eb0bd4a84486783fe50ba17ac24103fe0e4417a8b791b8e519432a888327550bd61c8872704820bd45b9868f0a7a219a17ac16501aa4fcc92b87b30f6e1ddc3ec82f5050914be0de94c317ea1da464d8b2f193a325c1c886550a5e0aa41df923f190e220ca0e452fa986325c0de8bf5193619541c8852f165e327488e8c6683c303540f0523f8b0a0ef491f54c39b9253060de8c431932090443f94bb896a362a91fd0011ffa48faa5ac2dd0bce0b82a57c6ff0a25529e25b852ca85b11d425851e587921d3a6ffc7d1073e50b412e8dff03724792a52c06f0281514e1cf80a302f6514aa28c5e70de549ce1e49272a7870aa49e1542d8fa251443bb53b186c64fca94ec0d51b964ec494e93f2a5734004927474f85be0dfc0dc823f04bd1cfe0ff87271ffa1f5c29e874f050e542437f942c8a5f1ecc802873d0ace321a0c6c39101aa09049f9818d030e371c29781210caa31c439f81df2572220a5fad41517e90d8e3dc8362a75f0b7c2f189b8a65b1e8c0ac4865846a08f4031905888df11bc1bf47cfa47603aa299c53315f51eb616f932d03961904340466f8ae219ba299c533034d19be33787488a67058c43283a10f5a529464c875f28ee0e3c05782410f9e4ebc15182a915f21f9c39485331b8e4b843d587d32526192432b87490ae2363a08bc01b022d52963b18864a947077c19048678caa219c35c453d87761f5c29e486590ca2beaa4fc3d3034d50161d883da90cb069c6e48c99280a0e543d69477015e090443282a9275d5206033813aa80b52046e447cf871e1e943e78173280a09729d7c38f05be0b840dc8105275d520664c839502c61eb4393839328ee02bc12093bb0f4a1eac3e9825d03720b7c15182a90fce1d8457c5477837a310aa28c2a3291a0972432c241015e0e3c0b1872727761e943d587d304ba21940dc8d1f05be0ecca2e53afa75e05caa02c10528ed4b7602f8086a013162c0cc4a9b80f605623d6c1a715361d7c3d64a9b95362bea6cfc2a928092a6e3d68a9b037a326496e8c4304821d8ca28939125c2367c6d1852f0d1e0eec8049278a8a309043d287d72763372c6e183bb0d1e0a2a96ec3c3072a06f40678c430ec605ac8ef80af071e09040b1872d1b96370c6d0872907764e443d287ab0fce1f4c1518263293e192432b80cd227e362c024857125b94bf697e8bdc8f5b1eb457d48458722211488293b0a587162c09b81988f5b1eb437193df1b911eb637181bd188a226c44687ad272e30b257cc3b30776349254dd451193209040de81ff0ec6520415483bf15f22a6c5bc94a516e61e943478ffd0fae0a1c3a781df25852be657c80d52946368c2b48feea9474fcc3d987a72a0e367aa40c1ff16ea2be4120838f28ca1e949c88d9f2a0e368aa32d00105e64fcc6925451837a2c845fa87631882541c3af8c4695ff184438e4af995fe541c57c542f9b9a53a45bb5415988e2c84a838c4083c3465c9f981df03c14f7ea2893baa75f513c12e42eb8f661edc3bb87d905d54e8610b8f948d770aa46389515064507fe1dc83bb16f1078694e8284837b0e740ff872d037a0784a4081690aea1aec3a486770ce2199c9d7876b079e4e849ef9414a75f07fc1ce94810aea1aec3a486670ce219dc324816903c2070c0de872d275e0cac1a1876b28ca0f743fa8783285e1644a5b92df2036409ca5182e506fe044c08890d117b608dc30b86bd1b85528e2c881c3073a0ab415582c90b82060ca4380bd016e08dc5ed8024a85f06f40d253af83fe0e74a4085750d76)) (q (ReplayFast.packedGroup 6 0x6c423881cb25fa092c01281eb0cc7463414d447185c204140de8c43072206345ee86b71b9634843318b7484cb0634351852f03360e7c4df81bd188606341e08265036e0dcc15682ab05a20b3c14e829926da01a482b932d08e24eac88885df1e5e3c440a38f14a757496c01c823d0c561bca238c373053a0a6403482ab036e26fc324865b1b1615cc5b9920b271211c2996c29d053201a45ee94030d6e181c78e8f771f5645ac39cc2191dd1099629789bf037a310c0c683c10e72380413281112606441499693ab0b7e16b437953ab873e05a48a4802504960dfc97e85df1ce54cb632d94ba88e30094125847125fa179424a510583d6517c14d4739837a0e7c621818d078205a45ee86b71cca0dfc11f887f1b162dcc0ec817b26063c747bb825b0d963eb20ecc2dd296a0762132c52f073e06f4621936d05ba06e40d894b5031a0f040b491490dc60e4497e932d047e1ce48828264a6db028c059946ea65b063429783c1073e05a48a494b505ba06c497e824b1c0206f4621865b1b1615cc0c184b501914bf61cf81690e060a640f685c0a5d304947b3528da31a0a5c954928c8cc701ec09286630f420562968cee9299e3d82961d2c306e60aac14e918d02265242961c39f02d238048a482e105be04440e5918d0b82476e0f6829a8a5f069c2978dc8a2931ccc8a44bc78eca1cbc3aa837f0f370a44190452f978e063435194770f3614bc103818d07820e540cf82a9037a4b0c37182e105be26e40d880470b56476a961d2c328ed43de14790f68f371e6c6e452bb828a3d82958c6a70d5a17023cdc79b178f06f4a14479b9b9206343519477033e2f1c9588afb031a1e6c06792ba8f37081c3b0816b0f354ac69689476978f51dc0c683c1037a4b449588afb015e4db478e865b0d6e12d45e352d18dc64b0e9ef8afa8cc73ff43318729076a05948008ffd26760bdc06787e7047e0a7295dc56f1fdd4ac63698644a45f2bfc14d522185c20b7c02394dca3b703949b1930123ab04cc0968024a1f70dcc6ffc0e526c6309631c806d052d2b761b9829c8a5f0e540c683c10552067c29782e105be011c56e8bdc97130a6c98081f500492b7606693948a5f1b8c29781e9272a2b74190813723812be60f4919695bb4e540c792d8955303949b1930126110bde1db858524f60bdc0c5479b87820e54986829d05364c041b9837b284a0b840238bdd281207b40e589bf004a478c07c80fd0332546c37047719b960edc69047038e624fd2369c04100860b8a297c52f17bd18e631c829c8c8b43ec062801304964c0431cc2970b9f1834101453b95ba2aa40588c248a67027491042c980f62a8212ec07b171106360c681bd0c721cb41d092b10a6605a42ba81a504ba16441e882c905520d0c1bf853b03060b6416a87490c820944009809d22e6445c8b1830d0eb647549018bdc8a7718e439692b1034a09741e883a10a6605a416482a906fe06340de85910656028c8ee875b0622445c0678d5309831e6c1ee42c98c7209741d08533256206940b4872d07a21d742c88c990aea06f40c6832b1bfe0eb41ee87ef0fea1f5c3c184c10306041416c82c90e920dfc324823f0c820944009809d013e445c2ac812120fa14043ad8689051614f4074853b0d72310229ec3dd265a1fca260c18d065618e41d085332562069412e81690e5a0f440de8dff07ba1fd43c18c99075a0d34a5b875d0aea028c29e807509821d2432491db0a760dfc62082c7046e185c35e44c18146063419586390a664ac40d2825d02d20f440de8dff07ba1fd43cc85750b221304a3e91168a7b028c0c6832b0c720e8429992b1034a09740b483d1037a37fc1ee87f50f3232641d685910aea03ac067911709821d24324853b188513061d0872d0dde0b2c1bf809923ba09443ad85af0c8a425c390425da56218e4299857507421dac12e82a78d961d2212ec18d04ba4ac431c853307420d0c2ba832b05b2060c0518d5307ba1fd43cc92fc84bb4ac43b58c9928ee4ac457c86390a6615d41d08d53245e51dc64c8af9031a0cac31c92b10a664aec6a993930fe21f441c18241069a081c2ba83a1056e1b8c16c818301464b4412e81a90b9e00ac0e087bd1b964e4c3f787870706090469087290a7a1a4434989bd1b421dc42608703054e1b4a95dd47719322be495886390a6615d41d0876b1aa64aec917c7490cde192491792d0a57751dc64c8af9031a0cac31c92b10a66354c9c987f50f3215d41d082d90306028c07952b187ca063256ec0af15b918e66e481bd0a6618e40cd818d06561db46ff838707ba1fc43e884b527f9498e1cf8dc7022600e40c14dff8c7214cc0cd8d529b8f2f6c0444b738ae60e7c9744a67820615e249bd17322d6060a31cd1d7031914ce0c683e5034d14be9ef8aa084af1b5431c86f2831b14bc0de818d14ce2dcc1e885330aea1cb41cf816904ae0aa41bf823f188624dc6a9838307ba1fc43e88c99075a37fc3a486490e9d24de154872d07a20e7c0b4837f047e409c2ba8591203624dc6e3874905be192432081cb27a61d6c190868903be354c64c8383075a0a1c958874e9b8f0aa449b8e0124e62d8439683d1073e05a41bf823f204e15d42c8901b28fe19141279017004a445c6388111019e077c0c180a31aa63264a5683ad25752d861e8813728ad095e2998b7302d2) (q (ReplayFast.packedGroup 6 0xaa42ba8645031a0f04238464587424ebc3a4447184ca0e842ba81830222044c154818d137e009497f81f515f21824190425d819a076212cc2a9033e304c1d083c1264a4524396902704ba11c412c939503d24a12238c3a100224bfc1b1c2e1008e0b7a12ec2a903ee31c4190818f0c120a6a12cc3a1055253740ec414386c60aac1b9825904ca15d40a1818d07820e843969325204e26fc12e818302264a3212ec26504b226fc1b182ab055a0dcc1d0825d028606341e0872d264a409c0bd86d324b60b8c0e592b086c709941d082590aea09743a486490336050c0c683c10e5a4c94813932d06fe0b84700824b0222370c4df802503d60d8c344866286c70d8c5a28d250b0a0ef4435436396ea53b46e5425d84ca09640a1818d07820e843969325204e0974132857506e61d040c689bf275509761328741037a09640cd8c430aea050c0c683c107421cb4992902722920dfc700824b04ba0bd406484b30a5a4b447d4425d84ca1bc42ba83a1031a06f44df92ff03da09740c19303285608d411991050106450212ec0a302f6099437886ef031a26fc958818d04ca26fc97f81ed0536033c6908b751b961dc492b812505de1cfc0a88f4e84b3050c1329325265a06341e081bd033e096412e8373055a0aac1b1874508e114ee0cb901b01bd11c61d0872d204e03942c78297053a406c99586750396175c06582e3047a00ec946436387421d242b880cb0a76370c6218f270cae362a12ec25904ca06341d0922084b309940c683c10e821d0c12c837307421cb4813858f20364eaa12cc2650e861bc437783a10e5a063412ad02701ca163c80d91db23c5050e132818d07820e843969325204e06f435b8e631cbe09742ba819b08e2050c3a493af05460dcc15682ab11ae060c78e82cd022602cc7bb825904aa0d8c33a864486c72d646848d8f076a0d8c88e48d782f64cfc1714143837a099435b825d033611c42ba818d07820e843969325204e1bbc378874105ea05ec1648f5106e60aac0a18b730c8b4fd414e863900324ac20a1c14327e23ba409d92ba85eb060c9818f10859305ec17a425d833e06f413286b7031a0f041d090fb11ae3ba412e82c9015e3c74322804105e94fd64df918ca7e3004c00480c891af235c97453df86e64eae1d087490de21bbc958829903da5272206c46d0966103481d51dba562476a9c7c585077a062a9b6c3bd271d4cee1de933aa65b1d8c13252e983b200f416e52d1a98a35c2961d43d1aa54a6688690b08d6f1adc5ee4bb5a97233ec19a8bb4a50b0c840c78137025a4a142df85b50e354a1691d871b0b7a502c381523b8b661824a008024a35f04840c44d898cb6362278ac59101ca4d8c35788811e6e12cc4264d3f849602e47224c1b8bba176417142ffa7ae1bfc17f42659b9209940c6876d037a306c0de93fa9837069460d84b5209e34fc11f887e96431a2414d484581ca211256ec111256509961f28264924704a40928b6a908b1a8c14d473f81d616be91d81868a5f16dc2d7872084cb3724297826515ba06341e382a9073e05a40de81a51e2a1b8c3b3872f0b220dfc11f8b211246211439f4b21834a1db41e38f150d422c8278acf150552304c1e3839f02d20b84089811102fa05ec88885ab13724e540c78193247a0dec80d5111804a037c12595169e2b0f1c0d9930d031e31c2609c13325092b7656e82650ed92b7656e837304ca53240c64bc78c221c8256ecadd04ca14bc1cf8169031a2f1c39786a1204e0dfc12581a50b22304c1708113022205f480d80df004a445c036829a9827063435093d70b220e7c0b4872f06fe092c81386d5208616ac2d294b50e42044c088930901be06625e3c2650ecd1fe63fc87529713347c089811101be4c0414d81f900492b7613291af03191e6e3aa879a84cb09946e4474f84964aa2132c18d0a5e0e7c1e0816904ca0aa45c482e105be044c08881b10e9e1d94397837f049626fc01281f525322be23a7c39f05520b840888113031a0f040cd81bd0ec22b7436382a905be06c43a74b8984ca0aa40c683c10a5e0e7c0b48b89178e1b1c5c44b219a3e0aa41cf888127fe52d40898b20971306341e08d1f18262e2268fc1b503660a62609c5bd0b561bca5c4c52f031a09941e0947705520e7c0b4818d037a2c840898b73296a1bcc381823f10fe362a590c2a9073e1d3c08894b503b21bcc0f486d506412be60fa928500ce0a6a56ec2a90b5623cc4e28af913711d3e8c68b8884cb37240c682650eca1abc2978265031a0f041cf8765164251dc0b4872f03360e440c68d211b862dd46d08655076a04942b3873d1106222c80087d3030e1d3c0678adc9643063413287650d5e06341e0852f04ca066ca3b8b21031a0dcc14e829900d2415c0de91251e2a3482590d477031a0f04297839f02d209943b2872f204e066c0de914906fe092c6098b210cfe1bcc68f86d51e5f16243ad4b218b562c8268fc13f1e2a2d1468f8d170caa049c7b34f159b862dd432a92e8982744946094f119f5a3ddc12d8f1c9827370c5ee86550d6e3eb2590ce01073e52d42f38111220a0092238cb211826049412e92d084cb063429782650d46066c4df818d078211c40db8373055a0a7414c806920ae4b0c5ee86b71ec234840928b7488e3066c1cf8761137e06341e0816922920b8416f81130222) (ReplayFast.packedGroup 6 0x52ee66a851919bd52e636e82b4912f225c14454118746504287dc12521f552ce0369056a95b060c9128272a7e703549c14c4587764fca146c10905192ba61e38ae897132e246225477a8ee45caa51d173048700eca3b40a78486029c131549d808e09caa4cc3810706301aa4ac3d30349524e09b9362a92304d42138072a91f0e041ed548d8992040c1bb8558a177183c85d4d79821a4b523f1c7b50fc635e2a42c3b5077a3492a3fc673279135e615283311af151de00a811aa8df16942f188648ee3161c3b8541b86620b12807c00b0036046a6e2c15125a936361e381e9077a16149ca900f064136263d987b70eee1f6415194a3050931066208d8d188a195c6e24c419882194ca0d4c419b123102a0ac1c5282951a61d2837e906f0cb441b5465838e08d2a2fc06921d9515e139863d28a7178c33e544f803a005c073542987961634a1486a50eb550f6333867727a550ee3579400a85f0cc417e542b8c9209da29dc38b021214ec91854298b1a17049e986a90eb52d661c98b58a83b010408a5415818209caa09c6df09920ad2a07c3a50cf606f4811540b85620c82a00c1e9078e40c23fcc3b10ff1132e26586e09aff35fc0588af0a7ff1cc4159837ea7fb006c00680c6976b40047fe8bb4a0671b9c2b3810d20654fee344874ca7ef0cc416053f5848a039491e5253847e494a9efc7a71b1d4efe1c692a2a757363c81591bea6e306c40d98234a65b129c8ef531587ca3eba987c1c5018209da97ec039018d4b3e2d286b0a05304a481452c3855e0c8a95fc0e902b14a4e8008ffd26764ab40679292a57701d40dc9370a0c708d4831823aa5271a24150528d87ca3c72942c6d50e3940de81b8172a4b70f2ca5952218c0a1702903cffd24f147fe949944f2629476e36a92fb0e39465e0f4923d05361e6e1b9879aa2230f1c0f4834522221ee444c927b255a1bfc34492bea2230d141de85852676062c067812121c3438491e51058312048496393950eaa50ea87dc3b50fc2400417d818703be033c14b50e186e64e52299c3ab27250a4e1498532a0c700f4967428783be0a1a828c1e9234a4b1c0c7923ca0530edc38490e12491397e0dd8e5e9e9f0c4c14b4ae9a0023ff491f837317690a360868ae885130a341ae82889cc7177413b4e5f9dd247fc7bb4837a61e20da6ffc56f2461363e1c58569021e05da684d36320b62112616c3ab07b123ce1c9856f0f4e401447949c5878227125dac3bd20c52e268df8c2c938b09144e24b5992c640ac9514b45876a4efa4e2d36f0d5e40c2479c17920521cf246bc24510d70f346ff47cd81fe0ad2330c7a702ed14ee3d487df058111c691580ff26c50bd62ec86f484cb003400a8086837b09e413a8043240d064e021804105b906366908dcb0e1236ca0a1c26507421cb40c6814308e205a42ba81a5079a409c17a81bd05520d0c939939506fe38040c9812d0496406c01242558706097a0dec265074211c42ba82550e9219240a1866105ea05a4396818d034a0f3481381bd0306044c088853b0ed6164480d87cd222200941b992a88f9b4b0ca0486891aa60f743fa87830d72370a360cf1d0f9a3cea0dec26508e209540de81430cc20bd40c681a50ed61b041b987ad879a4142360c72d07420f3478a886a84ab198412a466f97b608e2335d3f129ce032212ac47102d209943968575028606943b5859120361d0437886ef05ea0e840c683cd204e09541e693de84ab11c40b482650e5a15d40a181a505ea06341e683a104a9198617a847102d209941d0872d031a050c0d283cd204e15d40de87ad0cde1d2433586610d82502446b886b0306044c08891110b7a1d0a435c16902f621aa46bc3cd02d20dcc155829d25fa004429d486b86fe0b9412581c901911eb60a18265031a0bd423881690e5a06942ba86ef0de21d0a355c62f04790bd6238816904ca0e84396818d028606941e690270aea1eb417a82a90ed6164480d86630e9221ac0c18113022214ec8888133222d198e0b4872d0aea164480d83a1079a0aa48a490270de24bfc9ff86ab27ad0bd60a181bd0f5a11c40b4826507421cb40c681a5079a409c2ba8bb505ea060c08981110a761dac1a691171e3a3cec8e787cc85eb0e842ba82f50e9206941e690fb10d50bd65da816907421cb40d283cd204e15d43a0876b069a164480d866303060bd41688c412292523a331c1690e5a15d42c8901b07420f34813866290d705eca0747ad84ca11c42ba83a1054e11c40b482650e5a15d40a181a50b1e406c0c686a3037a0e841e690270e8252743d681f710891eb635183cd069a413c1b982c91712060a3b8c4b1083a12ea3a1c58f2036096239fc38304c51ade31f84b08cc715d41d082c90cc6235c3a44663855a0dcc1b686f10ed64ac4a4a44718286069a12cc3cd209e21140f6942682870f94132875f031a0f0413283a10e5a4c94813932d037a050c154914906fe092c12c8575033611c49ca81e91c020c84331873f0306044435b802505be1d2457c806103961eb411d84b322811cfe0c681e90cc60aa41908e01264a09941d0872d06fe092c8a49027037a05ec06482e125fe1adc3018015047612cc04446b78552009497f860915f111c60a182a904ca06f40c6825907824c941d0872d06fe092c8a49027059211c2331c8f3232e2712238c265037a))))) (q (q (q (ReplayFast.packedGroup 6 0x84477454b58426083c7d5546d8b82347ca27544d8a4214946b5544980ce01a4638425984b250b63b081a696bf15842af8b5ea82f02dc1cf8169204e4c4c134944ca81315842af8d42a7cf30f425f8c32a6270e7c0b492dba04e505c1bf52d390461662806d00d07b9498e9898a7ca3e30e7c11e823b039241142588547090a060a8b1c2831f95453e2d885a50de541760d881b720b9452e2908b64a0bb16fc2d694489e633f24791825b1ef935f67e38eef086e3ef256ec39f02d216dc9ed870294cf14846a44a0b87724b9a4c5c8ed11d24a3c47e46c5a51e281a342c0b325d917ae2b0855f0aba35f217fc183004a1514081425984b2262a163c5510961096612c82c705fe17ac3b0868529f616341e894190d8a49dc2c6869f27ae0e7c397816907a2409c98d9117285a04845338105096e0f5c2cd88410f4605740ad8add14c60cf41998a0a95bb01ec03e8bbe94cf14a41eb887fa8c63bbc0a88f52908f0b8436a88028d0b096416382ff0bd616341e8869f27ae0e7c3978169204e1d740c7868514ce529c9884685a7de47c4a7894328bd716341e894190d8a1d841a681c315b90bfe1638259073e1cbc0b483d1204e1a7c9eb875d0b1a0aa43878f3106fe03842f582ff100517ae2c694b10e5e0e7c0b483d1204e0964154869f27ae0dfc1638f3101c20c441a1808705fe14a41eb83f99eca3bbc0a28f5285ff05a4088817d27cd0b2e411859a858f096434f93d7073e044c0e780bd04e60dcc172914b04ed09661cf872f02d20f44813869f27ae1d842c682c701ca4d8c98d82cb285a3cc49f782ff0b1a1a7c072931b26c64f5c1e8872f108a342414e884f04b20dcc36a82e087af146c2908d9885ff4d8c8b18259108a502415686d5229e213c17242cb8b1a1a7c16380e526c63c5434293d707a20e7c3ae800d0012044c165814120ba12dc28384fb065612c414e8547047e060c93180a3008a0bfc9698a570bd630b217fc3d707060f743f787f10fc21f4417f82631a1a196c69543d79862309c610852100fa0fe477f42cb85521c3c1888846858f1a141cf872f02d20f44813869f27ae1d7416582a906fe0f5c798887f096a0b1a798c69f27ae163498d8f3090ff036c9ed85b90b4e50cc8ea91f0858f05a41cf872f07a20aa41bf870f204e0c4488b93db21d616e42d382c70af21bcc08882e487af0aa434f93d70e1e52c45b9884706560d0c1889117019e0f5c9698a3b075a0f642f5c7f1200a21fa1ebc3dd0fee208c8d8937f00f62f5a165c4b50d0a1d741658333182a34ac6358a57256a3432165c58d07a21a7c9eb839f0e5e05a481383d72636445c165942d27de4f9433594fd29f614a420784b70d824b6a165c3d10b1a445c34f931b27ae0e7c3978169204e002c006800902260504389870d0a0e13ec258854708e612dc36586cd030609442e09263008a010c1bf85eb0596518e7d48ee902a63d421ebc58d07a21b141eb90eb28da518a96dcfa925b614845345463896e371c070868507ba1fdc4119463010e3ba40c78f61029a166aa36c58d07a21b143978761069a0b1c56ec4b71b8e1b3411b4a67a8660aac56e42c7873e05a481382c705aa0dfc0c193db031e15142dc8a66a5a70e0c1c38a2a87af0f5c0898f51031e3d840a481451f523ba4846c45f0a590f5e08980cf0b1a0f4436286850eba1d841a681c9211a2a3c52b8a7514520eac32d83d6a11b423403a91b0a11b4b4c026908d046d5106292807d08814236317908ca5a7028c26051b1a8da0f7243fca8f14ea4a3c5144685873e1cbc0b483d1204e1a7c9eb875d0b1a1a14154870f06fe21fc072936304964c6c188884723a93cc688b91d508ea12c425b884c908f0e7c0898803a96a5102342c69f27ae0e7c397816907a2409c3ae87610b1a21fc78a80e526c64c6c423832b20ba50b49f7852f27ca19ac34285292336298c3b08803183a3504059865b1e61211e2c6869f10fe039498d93631e2a0e7c397816907a2409c9eb875d0ec2211c82e942d27de14bc9f2866b0d0a53ec294840f23363f747968fd51e8a11f452f519b8a36353a7a2cf451df203a4796505da6c6039434f93d7073e163400680090226050425b85070962151c366818324c63424021823c908f163434f887f01ca4c6c9b1839f0e5e05a41e8902727ae1d841a6829d04962114a04914f108e2aa4012919b20b9211e34f876110fe3c54072834d27ae21148d886112812453c1e8829d049a0dcc9b1839f0e5e05a4813858d001a044c0a082e50a0e1b8c42384b1009a119c0518803183a4b4c6a0487f896a1d845318761100631d460e824110fe3502a16c507285a4c22a7ec761069a53f49f2c01327c953f634f93d70a5e16341e886c5073e05a439794fb04a21c0c1bf8721058e521c11b54fb896e371a969c65b07224b4aa78c5bd0b661c82140c3b902ca0a028ffc0b50cae47faa71c16b29c60662878c1f70d5a0a6a17dd0b90c0243c2140d0010fc21f9c0c3828105f5507e10083249247248ca0f47e3876a1f8aa76c5e70de95316555831aa89f513ca6285c0a9d3017ca878088a9cf178c0ee54e3a9820dfaa40d4c9290153862eb8234a98f0714a6354dd86220d22a60c317298120de1d58836a9a700e486a54c98036005407353e3a0364f8c2ac54c5a19a007c07354c3856a0dfaa60c0ff2971) (ReplayFast.packedGroup 6 0x4e3453b4a71a00a1e9c2f58a7118a22ab492e93e7260d29c69708a709a13477c036858f263605ac3a184b10aae11cc23a825125b512164f68205013a096424281a68e8741149c29080890b1d9c1d087230d9a08f40e493bd0d8e12d42c7816b0aea1d2437782db0e86060c8f893c3090a4e1496249ed896a081425b8add0d9a1b1c04e930d033614b4a0b8d09053651b41eb89eca8db163c9c2917722cb459425854178a5a2b74a0189ed81963c8c7e38eef1f6e3f0421e89eca61b1b3436384b7096a08142968add261a069aa02c57d07620e0c84f530d84b21d9c1d087230b1e05ac04e85751726413c14d9363079a4c341b9824b00da5524164818297272e4ca01d4f107ae3e549c294bc97273f1c7d48eef1f6e086c21e8bbe840b0f9410281a694df3f046be8a6e8d8715f41d8909e8d370a6c7e58eef1f6e3f1c79e8f93087a0a0c1098b928d2f166c84d83dc840b0e7c12c858f03361d9c2ba874905ae1bbc378816b0e46406c10286c30d361a5ca4b90c5036a08dc323834c840b02742c784b5073e05ac12c819b0ece1c8c2ba87490de21bbc16c82d703064fc436684b70a5a4f0c10284b10aa211cc23a84852a66500c1a682370e8643a428483d702820fe2a01d0f104a2191a102c58f092e5494962842504094f0e00d800d01910816214938509fe0d341028236813b1b1c04e44f3836213ca926c5750e9141ce1d89094941b01a45064feb818e073c926819293fb0ef45cd49ef80fa057a369c9e313de27e4a9f89f6883f107c30a464782d64f0a179c5631fdd040e08980bd0099027625a82f3096e040c1f283e10ec6191c1ce852d264a067c25286cb0d9a128404e80e301ba09149cc8805288e1c0c379911902fe549c1708377203502761ce952b00d208ec04e42f38c8e0e74081876307ca417425b816b0b1e036c0cd85770a5a1b2c24d82f304ee073c4fe42f3873a446406386d31fa20bca7f4c57d0b313f967f28fe908623faa081c103034913ce0da82748207038406d858f02d612dc296864704b21d9c3388723073a033c35981a7032a063c2ba90270e92406c839943f1fa2028c05e941728660b5c08184c92a1e1b3425084f2a6233f9477f8f03885e3c0a7f2c437087a3f9295cc55f0aba34ea63fc55f0aba31fa279cf7d1dde4bb47e384f31f7943e67d48eef042a3df24d4c5610aba26a284cc38728090bfe1cf943f28e60bfa538cae1251e2c12506d28923ce035a3e5c55f0aba29c2323ca0d096e096425a84a50d961b343e59505047608f403481c921d64c94323876320e70e8439681a7034a15d406d95490305191e11e81c92a0a1284252852d0ece191c4fec9fd07ae12941f0819f031e1dd4988857893fb14b40cf818f2a5926e60a58f648c8f1d9c1ca85eb047608f499281cb15ba14b406783e103362aac381864713720f5c8a5951f0242143c988861128d926e611e81c921d626e2362c6c513f926e67db8f231f9235f423e8d648f97126c25086cd0d96129425a8a0d096e14b412c87cb0ec6069c0d2952901ca03840c7850f23ce41ca3e5c52d0ece0e541f087cb033e0394070818f137241ceaa290f8937308042d889b895bb41cc20390990bca0b8a3e5c3950bd64c9429680cf03362b7407180dd0f962aac95c83d72296547c090850f0a1618442a994c504054ae6aa382a920ae500c308850f257235f45a847cba0ba14b414c837306f60b24aa48183108e1514284950f04fe14b43e5554982fa406ca1f47cb9f2a3e4c6be87cb1f792b762968add13720276aa2809c937301a410092890b4a0aa437989b8813b4c9404e948121f33ea47b28f951f2635f487c8fbc813b0aa4a2480e7013a551e737837eaa8b3e54a7855438c4e4162aa0c5d90bba0b7a506c259141a12dc29684b5094a1b2c36684a109360d1c3b383a10686069c0d2818f0aea54a407280e10e92143c16b90e9046d35862908d60941b0f94506553f8afa20e2506c4b70a5a09643b3953f096a1b2c36684a1034e0e8406785750e920b6416b8183034a063c05193f101ca143c8f3920329e235f4506553f84b212d425286cb0936069ca94c767074215d4962800d022254a244ac7091a9d0c0e44a8302aa7b15f41d8909caa7714846464d9b8a42146c6cd55398a42352aa9bc5211b5d3f7e7b58fdf05f23e7256cc5630abe157456c54b5809652d27e8c39d1fa14e6e1c7939aaa6b267c28b89aeaa67003c008953187424bfc3a4552fa86a0bca9bcc57d26f150d61558377055a50d2a96cf651dde052c7d45529a1d6060aa93c39f28e60b8416f81b1287d4b160b487672a4a15d49628748a57315fc9738597077a0ed441e92b91a3954960b487670e4615d42ac5521a1ce1422a82c1b12a09547e2bf87890311546e2bf8267031128de5188b45146d54660c980c6aa2f15842b1855f15c5543e28d85251add5436005800901cd4fb61ce93ecaa1715842b1855d15d92b4e6a08c1d271a2b4a4bec97d0a3e267aa84c34d05c554160d98232aa070ee463655018bc2101aa7fc3cb0e1e502a826d04d031553f62bf8267031553ee9e9875aa3a31cbc15491d080b301640f24f8f831e040a506d2ed141908667c794fb041a086477254fb9db6084c7b94f8f9f1e3c241058fa2a9e314945df54b5873a011402493b49f2b52d47c88f9504363b7aa5ad4b51de2)) (q (ReplayFast.packedGroup 6 0x1c9427b94ea83cb079471d54eb8e62153c39785530e3a1432a5ac14b1c65526e398872f29363aec74a8725087613dc755549b8e621cbc21f843d1d3a3a4c27b87249d5310dc21e8e8c9cbb216c7514e53885e216c6f3461d8b8a18724bcc14b1be10156000823b00aa17f6313894e80ab06c41bb8371063e000411d85dd00aa1ccc39894970b8208ec1f8837706e20c7c4bc85fd1ca639746fc8ea908623a7272ec95705de0be47154e539bbe394c2188e5092f318bc4a7c72d0e5e1d922fec54f0aa60fc4289837706e20c7c397894f12f2260c3848e891cba0bb471d4327864e37bc75084311d250c9e1938de7086a3a32193c42d087637aa02ac7310e5e5442000c0010bfa0154193949b0c1e525ca55ce6f0872399aa4dc3271cd210cc73748799cfe10cc73e432788560c9c42d8e69085e399a02ac8790bfa00042a7855300aa144ca4d842b0a55526e215885b293521e643c8000a937526c21784331d25526e75084391d19432e42d8e8c90f310ac01e90b08bfb08bc738405580ca00042159200800308bc73894ab0456088410387c506e20ddc7268e650bea4554714949b10aa1ffc86583211cf20bbc2fe914300aa39a47058001089e13e443c40019cde000473385e90a210006000803d20da44847098e7705b643ba865c7c51cca455471490b5219639a4226884ca9570884117820710a639c4726949b8bea188489885c91ce6102c73354978e661cc40d883ef0bd21702751cea31d2a10c46f8546d8b92171c74d408b80c600f4110808a94ef194c8234a7394ee2a2c32d8a7294ef195c32a8a76a8b717242179102a82f18043068236a807133c2e886eca3ef0b348fb4f4f86e63d3a9ffc55d27154fc63479094a7cf03549d353c3875e15fc84f53b58722195482353a78afe15849b4527d872e23ca8c2c3c729f53bee08588db207e3bea643c125214e0cc464350c980c246127c6c5ff21913e267c68f89099e3e2a77dc5171c0d29c62be8a7124f93bde77b84cf1df5424e2bf8599212649ea9d2c1bb06763dda4f6c57d13d94bd697a81748eff15742bd877f25a94e2609283b529f94df61ce81c3276940a61529028a6ef0ab49589388a4e30e1c32a927119354d3635c878310854c6e2b1855d13e14c3616587f6a41719949054889a37e1b9c444530b871605da972c069263d0816a8a8204a5b70eec9bc4bd18aba15845e852d3868a41425dec56d17794b16365934ca4db0e2c985474f81ba1d3a265c2b3099547c6353949aa3af0ef49be51bb8aea4e9a8b1c58525c9411e2b0904698c30edc630512b82da4ffa7fdc5d929d51b4e2be86d30b2d10a627c84289e7b146c61d4eeb9e7a458c7c94cf787221cea56ec5610ac62392505c0d5141528de2be857f141127ee815928e8e970ebc9c0469b8f4e05e4051839d04f20dcc92e449da4ba05e41b98ffa849f28dc4ff410381aa516a04ecc5312c62ac2027d4a70206067c04e869b096a12dc36586cd19ee3bac3b186c721ca127456e824f009d12769d4839d093a125c9048f9529e21d2c05b80bd02f605fc1f881692a5e27ec21394728a97161c28542c78a960b1a214c06f0851413682685989fd7184c2e0469b8d8e1a6a50bc3bd21291d2e7e08a128d3733dc34d84b70d961b34127c25917ea040c8a5897d013a0f5c2c384b5263615fc0cf81a5264a0f843b185eb0b3220f441f90052746154496584b1084a093c4fd83730e960a749de82012a89093e1eb8bf52746131c2a98545073e25f450b8183047a4ef416695490b82093c1bf4bf58a4a35d250bd001073e25f42bf83d729e23e547a1917724120aa491f93012a6e55240c182e1108e1514371850d0e7604841a8818a8d3733dc25b84b515ba1b343658103013a09640cf81a507c21d8c34d823b277a285c027c795009d285e1cf905d264a0fc424e84970c2601c4840874b13f621fc0be943f2552093c1bd93a493f70e7c0bf8bf48d37166c41e819f073e1e5456e89fb14263f0416493f106e60a740fe869a93f70e7c15482c91f82285c91f89fa8e970dcc156874a9e07416c2844eeb820606925e2c55f0aba2f1267bd1d702071b1c0814b939dd62e4c21b843d1f692e4e7dc84311f7d29be8958416809f3f1c7db8eef1e7a3ef4027912e8f2b3f1c777821b1f511026a5a8408839317041248794820712dc29684b7013a163c25a81c9073a040c87283e503362e4c25884750d961b347f593a9280629ba5c9c09d096a040c1f281c9096e2b7487287430d9a4ea4a01869a820712dc04e84b50392040c56e86cd275253345c949b78afa427a081c1c904b21d9c3388723096e02742c784b526360e740b5832b136e12c42a384750d9a2aa427986f105ae101c13a836f23be069c081930928ce543c2cd88490f0e33da6beceff1e063c2267bc71f1afa3f3c1ee8cf7112a34e24dbc1c904b21d9c25b809d0b1e4c6c36681a70ce20e742798575155252ac16b89b70e8609d405b80bd046e0dbc1a691d523bd3bae7788eeb085e3bb2684c5a50851072636581c895530e843a44a71a5a622624f6d3770b311b4e936883c890b15f493e4205a0b646ec95b41c9840a163c0b5809d04b212d425b86c70d9a4c6c4f69505047608f40e48485072a1d8c1e191df033615dc0668d09209e2aa41b983d72a5e166c233883f0f4e29c43698a2924ba) (q (ReplayFast.packedGroup 6 0x37c46fb85c90c36215442987ff216a078c02d8dd9045a376a014c94f110e000c2fe85fb0c1601fc00080350f8e0b542e185e307fe29a442a88530ffe42d402d822d023238d4014817b1bf50ffe00087c70bc6170c16a802d00fe3ad41168e3300b620243ff840108fa04640bd8e08806b253c44380030bfa0b5c2fd860b00fe1ba475c8e1f006a1ff485a83fe8dd3014c2fd807f0b92456453445fd80fe0b5c3058e9528da17ec359861b10a642d422f8de707ff46cc9974003910e253c35985fb0c1601fc0008e6f05ae000c74a946d0c36214c85a805b1c5e2e441ff8de680070b5c2fd807f000229bc5c88e990b92000c11685fd1bee29a442990b50dd129a6359887380fe186a374c5fb07fd17f62e486b30bf6135430d8853216a37641ffd32f09ba14aa001ce990b921acc537800117220b5c2fd83e900fe000c3e38a691bee37648ec80348007172403f80010b4a178c91380031bee3af472d914d206a4c5a001c5c90da2186c42a87ff10e617f420183ff0dd2000c6f94e998c1629bc0008b9105ae01fc75c8df11d3229a65dc807b14d13a6626a822d1c3d29be2a786ff0aa61044289852a910f253c35985fb0dfe182c20883e900fe00042a785531cce29bc75585091cfe1724443861b1caa214c85a805b1c623a6474e821b011637ba74eceab0d66186c42a872f12122f0c5dd870122a21b2c3638ead0c763aba74cc0011d2f48142324a6f94de39463058e7094df399c4a7860b14de172435985fb00fe3994443861b10a642d402d8e511e8529be35985fb00fe00048838853216a016c5378e2b1722105c6f14a6f8bf61acc03f910710a642d402d85c9110e39445378de09ca300045c88e5094df17ec3598a6f220d397622f808a9ca71cb439783e50ed139463c78e269c17086c897488780ba221a048c03d1d2617242fd807f01223ac430d885510a61ffc85a81e300b6387490e8e30972300f422f91148f8f011c908478f807a117c88f408d88be0232305c78f08ba17743e3950f0aa6153c20886ff0a12399c737860b1ced216e0ab8e6e8f8f17740008e790c0650da3c7c0010c6b1b3431b460b899e137c6cc44f78c0218d203fc07f064f1cb439786cd0ec901fe30584f700fe0c9a3b9cea91bd610bc6f3460b80fe13dc215860b1ca637aa305c07f085610f421b90ca89ef10ac000808e80ff01fc215885b1ccd10a6a3692c51d2d01fe03f843d08563784000910e85430004046407f8002087c03f8df10856443a10fc1b10bba488203fc43b08560004755821f085238cc0b38ebb22ee395c17c837b06e2127c2508eb705423834141807f172110a60b3800106f60dc41bb832904474184904421f89f214aa02ad177263a4202000c37b06e20ddc00080550446087c305842b0ee6184c840949709ee1e3c6f8843b08523aaa3c7c42b2102184c1bd837106ee10f421c84291bdd13de21590810c260dec1b883771bce3a5421f8e930853418421484f7268d182e3058e690362015439281cb039a179c2f186130f1e54bc10f8223040e39c47328e771ce63944705906b0f8d394635a849f1ce9382e2cf88550ffe00d4014814b1c1e471c6fd47c7805a1f1c7438e7f23c244823e3d0ef2a211e3e3c7952f0c16015410f8e8d1cf6184c0a581571c5e41ac749478faa5e182c02a821f036217a43928e7d243653ea3b9c60b1cd11c96399873107e23faa305c0010c163782001c64f00064542305c055044639c410385f3086e182c2f4952d2262167c35987330e5a4d2c739460b80aa087c7328053040e44bc30546fb89f60df2305c60b1d3605440a58e1920ce38ba18ec7310e5e184418e87248c17081c21b85f300a644b21bec7310e5e184438d405580aa3932116c0472439059e398872f02cd078e217803480ab000402a8de082cf183c27b871a80ab08b40b38055086e014485e405582ce1f1c3ff805503c60df416b8e671cde451c73b45fd8b9210f48a6437d90b6110c73441e38a5a11247344167845a01540b3843f087a39bc0f183470e45078e0f18e6685cf127c74c41e3a1fe012c1bd836b0bf9059e1038055045a059c054c5f500a2078c0d58e670b920b5c73b8621005a0f9c42a88590ffe1e3c9a18035010211dc709804705aa046c07a877301a202a470591191bf90b5e398872d0f91059e1168055040e059c2fa82e705ae39da173c72d0e5e171c991861e85af17a4398872d05ae1bea0b3d49700a2214c85a81671cea182c8c88e6882cf059c7058853216a17a41f785f500a2459c17481e304fe1ccc2ab837d0a9e15240d8887b1c520b9c0948e79265e42ec73447c985ae53b2317c3e50e4517f691987c904f108b602a822d1ce110c6398872f0e361c7426e82e91ca10c9e2158e5c81270144074809280ab0154000823a80ab17f40d885dd244254bc732805500021ccc39894970b8239a41938431129e18bc4bf4e51a1ba3e32193c2070e621cbc72885ff2a663a7438d871d09ba13ec1748327228644e499755339ca20dc41bb86ff05de0c844ab552f80023782910c7330e620fc4910552d886e014c8ac55298bce543aa88c15702a23872a87c7310e5a1bcaa7dc1571d4153ae302823aa96b1cb439793238d661d92014c0290b8a4c8aa4dc051110d38ee24f8df483cb01441f887330e621cbc0d894970b82170ca4d94b503ca) (ReplayFast.packedGroup 6 0x146c09394fc8f9310ac3e4491d896e1f244bf4909a1360f62456c8e3110f078c4e948778a42165481f926a90e715842af899290c7043464348618b2a40fc936485b82d215cc80d453b866a06ec152853a9077158c2af88d090530ee49f947ed8e5e45fa3e4c52d08511f1e08d81828f1f163437447778ce24dd2383c42b0a591bee1d381828c9f0e5432746eb871a407c8df46e98e5a05a42ba901a8d6b4dcc8c1464f85520d0417043d5870e0f5231dc2a906820efc18f4623a71a187e81f859a8313033c0c4461b87761b4a307c3b126f1182e08592f481db04840a28199019e03b2117c22f03b517f60f188e68beb265494789308be326040f188cc8bd317a44c6865b124d17a632986551239045e08b8fbc8b8b22740f188b889a70f0486044318796465a214c0110856006404483ef07e210a421886cd09a50b2e165888c89a70fbc1f8842909a610c228fd19d09b1112643a86ea886b2534473810f261510c67f28435087e10ec7f3442988621b34214844889cb16242ac442987e20fbc214842d08663c02224c3f107de35f2218c42b0b660fc41f7844908624c449078f0888630fc422485b3085610c42168439241e3c12224c44907de0fc49888f0909a716ac2d9934888930fc4218842d1e0e10c4267844889130fc41fa91fc889314944cd44318b5616cc21583ef1dfe0fc477e84330c623c02214cefd08723c1220bc57f076a4132203c9fb2719078e0f189a28447088c4b1422d8032004404441af907e166a0d6c1ad035e1dda0f1c22d03c6147c2cd83ff907e1e9c9cb430f87724f9a180c56f0fda4cda0f1d3ab03c50b9e1ca82d785520d0492e42d5854a50ba150c717027508b61168991096625fa116c97f096e27245ac88b6844702c4923421f91524d9c4c342138f5220a426c41e587620f620f1c8ad028625020d5c51b1365059e29089a2822f3f3c054c4e51ec9023608b915280ff0e4432a85610e790156589861916f5012e24485df080d00a631e92cf0cf90006000804b0bd241ea001c22d1c990006150821f1ce2000c046800105ce3a32000c08d0002000c73481e31c750006046800100063a94363894e80030234014807f0002015416b849f1d7e02a43598e52815300b41f385c50e5a1cbc0548e59035617d41098051262e4ce442a88531d5e1ffc3e2844902ce4d0c8b38bc117863b043278706815345dc174830f1d8217c4368861b2672214c757887708921c2c26e908080ab023401485c50446127c224861700fe00041b883771d0a086c054906b00aa0c7c71b8e5917560bc40f24223811a127c75781571d0902a6309860f1cb2526c760408d8052171430b807f000218ec2f78223054202347338de11cca3d0c1f380a9029638a442d872f089213e45e18909109a2eec8a887011cf102a62f786b50c76171403f800110aa218c30f9317043602a4727408d8542088c2f780290d6a0b5442987c5011902a68b09208811b01fc6f0808d1c9a084c05442d58052171443942a1800639a2111c0031cd2078e01e8065089a0a82014c0031cd2087c738849f005102468909035215500a6000837b06e200a411180011c9a084c6f0844d221d00a673380290b9201fc73a85ef0c4100a603f800110aa1ffc739933f1bfa00c49a184770d9600a2046c00100b70dec1b88222806b018c04340298e661cb4a29400580c645ca001d5291ca217cc01480030c16104403f946d000a188442990b5231638bc01a80910602379a01ac51500fe000474b8bb8800b3944014800326b617cc03f8005099e37dc04890ab1c72214c85a918a800b3944014807f0be6001489740299cce182c01487310e5a3d0c3e480030a2a182c014841108ca01fc73b84cf1ad500a6a9480030c1600d4014805b012238ca02dc14f1d0100a60148e1f012205247194035806a39da014c001005100d600185150aa610442a7805b011a0484270850b006a000c0f1822d842239920f1c14f1c9d023602d803d000202348e78e27042238aa046c03d000601fc000808d0122389c02e80291c1e188c3fd4091807a00048e7408da39e38ba02dc063007a000404340358e5a36fc6cc86e7099e134c67182d51c31000e737800308be00d402d862f0c1601fc2e3872d0e5e1d943598f430be6187c42990b51cce078c6f0400380b6000c03f872d0e5e35c46ba8d730be615842be8593107a20fc7fe90050ea21d341a883bb0e7a1ad431d88612379016e001860b1d763aac31780010e620dc4397837700b6169438d871d09f638cc18f808d0f1e37c2046c14b1d01016e001860b1d7618bc7408eab006a0004399873100b6011c04886110df64334719808d12f10246740807f0002395c04891f91be1024610784310c123adc2fc8e0d029638cc27d80f90e55016e7408e950dc60004399873106d60ddc0d882e11c3e076c15e84d5002200f45d085c11be218441078e56806b182c398872d006a514475c40358e5e00d42e485c5085100d63178001006a214c3e290b5012254a47438e9b00b6078c6fb8b911c7220ec3c78e5a83c717cc20b4035806a0246a948eb0806b17cc31787310e5a514403f8e87006a016e10d82111bee397472d4035a96a187a014c03d05aa51da001c60b0822253c3598887000600a4755809108c900a60018887129e1acc2fd860b00fe0b5c22f85fd0052)))) (q (q (ReplayFast.packedGroup 6 0xfcc2de848d0b1a008ca2784b0832f065c3af819b1159065e4ec84290356066c3838181032e535c15041978356066c4df857d02d60604396857111c6406c2b181970b32439441e920712751c1e48e89c8885326fc2be891d085226342af8599107e1e9c383819b11b91c1e48e8bbd02162672214c9bf0afa1c1c214868f12664e7441f87a7033623145de810b126910a638389bf0b1e10a484a83bb12751c1e0d5818129ad0a864df8add054222a44bc448d937e24740d589c911c623e42b1870713b2475c1de93f112750c0e1528302840701ec0784023830206ac450824521ca0f040b4891d072e16cc01180190b7a1cbc2c6888106fe406c37494c5056a12349b98202891b16e42d5848d0cf9087e1df821e919b0d0484348bd8afa49e2454c3bb27e122861e09030835722f43b181aa910f1e742ca41ab910e06ac4714887937e158c466883f0f4e221c450838f24d622a2443c9bf0356158c466883f0f4e20f480092e1110e23542c8819e91ab24c42c3858f124223444744887937e158c466883f0f4e4b8441e88bd0ebe24c4443818107e20fcc4bd80e5096123364df88bd0b32166c290875f11dd22f60d588ac8cff0e3c935421f8682035a0d5c21f137e1ba401180190336161c294813d035623347b2421f923a066c49589bf135222f43e4883f200a16e42d5867f0022007c46a88b9130212cc10f80c92896264a46ac07f139123461de9380919b23e409389b291970f947bf8ef1042a3eaa312c3e504790836312820d04124e82460c0d5264122de0b28729077a4ec2443c57d0b3220f441f8ffd0f4e4be44939279122d21ce06792ec90c3221439e478d80a61e3221ac37b0869216e2b384bf021a222241dd32520360dac1bd800104e508367c8820d1f551d362be874c8ee70edc84a47538c3e49b2305c0b10bd3148430543f58afa21820c0c91d0301087e2f489cb125a195c4c941818ea61dcc0cd8181043e1d4c397858d10b626fc37484290d5e0fc41fa87550a52144c090883b127a23f445c80d52a3d20ee45b893b061e23e23b9c21f17761d4e3a981a68eb30eb41ed4753843e1c1e471875f110d17f612285b90b560e5c13c875f0cf917d632485f1a69a166a244c35d06a2098a21ac00104e908b61de86d2843f0604383822d137e128c0c08515043e12ec42d85f10b3615c441e901b02d610d210fc22d0b7216cc25384a30d62060434484b3091212cc4df85150b7216ac2cd883d107e3ff4802821f0cfa17f40b4819b0732406c2fa817f204917f615085fd0afa1d4c46e88d111ca0d44951421f8a2a26fc2cd883f0f4e20f47fe86e9033e1d642be875306a20edc3b9821f11a91dce28a89bf0b3620fc3d3926b11964e1429447599176265447389ad02162ef2244c9bf0946060428a86890b3620f442188491ffa1e0c3c384890dd2069a244c9bf085225d4244857d0ea642641a8896b14ee2572244c9cd132a194c35c422d89460604344872d0ed20fc41f783270eb210ac11684888eb326fc19383e50e5a1d6425d89190be11d66396800108be12cc7a1823d0eb217f446047598e5a16e42d5867d131512263b98ea2886b0fc41f9898322c623aa214c99b0e5a21ca0c0c4290302069a214c181085210d424484b31199122621a842903c612242598980891326fc2b184350ebe15c439689bf08521a2425184b32036260c0b59095077a23aa21ac181137e1a2441d84350eb212244778599107a20fc7fe87a7043e0d443a989ac91df26fc2be89ac8bfb078c41d82a1132615f484a859906a222e49e6883e891316cc2dc87590d620f040c084290d12233447385fd09124cb2476c38f23fd1d663af8181115910d60c0843511da15dc3978759264a406a476c75f086922f62cc857f11f110d60c089bf10761a242dc85b30032004400f86b10946129c477872d117a17f447f88bb11ce031c2bf8599107a20fc3d3843525f225ec2698245264a407491448bd8b6616e435883c1030226fc3448011003e4cb406684bb018e122445d899511ce02c44764489937e20ec2d985ab00460064008857d0b3220f47fe874d0dfe122445e814091df16cc2dc86b1078206044df883b0d1216ac011801900220a842be8599107a3ff43a686ff091217f49968141097622f696980870c664ca22fec8bd137d0a862fe89de830326fc21486890b7216cc2d5816905421ac425186e9123219f44398bc1203605fc0c08bc3033623bc290859b204a17d2477c9ad142e23ba5e1c2a109461ba43b44bc1937e0a8425186e90d1210a42dc89190b5619f44c5876892eb25d483989de931721cc0cd89b50bea16642be857f11fd17d641e883f1ffa40144c592ad0bea277a4dac00106f60dac13a497b87e20fcc498916311d1246637484b310b625ec4c0898306d60dec000857d276a2464061827285432eec0cd89bf0e5e0fc4011801907ea128c357885b0dd2266c47c857f0b3220f480089b5054212224dac8b7178226d49e7893c978326fc187893a97771d64374876c91db14840858f0e917b20ec2be90950b320d441de883f113e22f49e688ec85430a842854bab82a23d2a5d0c38721392e462b1886094df1d2c801931894d30eb485049fb8a364e224cdc55b107605a480d49878e5e4f0c2ad917e92f323140f1893c929b1654410884284cf146c133874a9283) (ReplayFast.packedGroup 6 0xc3988553202a0df4904936316a24e8c44191bf1ad5016e008804b0c5e00ac000837706d60b7c66382bd009204143968d730e5e35d40198207000606cc193854f06e2154c009801b00b615e45a880710e9e06fc1be93a30f4a236c0bd8ad4837f0dc4015854f0e5e35d431783770aa614341918d6f0256340a038d1e7064607f202dc2070c2e43247a14033809618bc00181b300661c942f2802b00020ddc1b582df00b6331c15e80490aa642042a790ef0a19016e317804b000606cc01987250bca00041bb836b05be39bc0158cc7109a06cc39285e500e20af4024805b037e38e415d8e2a837f053c0a680891bc5016e00087ed1c8100ce0018e6f0066154c2ab80010a9e1524721805b005606fc37f85091add06fe00880031cde00cc2a985570002153c2a48e4300b60c9c01581b30e661cc472586110b82170c209405b8002137426f84e11c960c747124033802218bc1938003009600ac0d980010e661cc41b5854f0e5e0ddc2a985cb00b6179442585c105ba17b430886210a12215483781bf173e332c66181c103e200cc65587091c4506fe00883270b9618bc001802b0e621ccc0d9804b00b617942e0884b0c2239bc0df830309be104a181ce7d0572386a0dfc5bd1d11016e00883270b9618bc0018e6f009600ac0d981df00021ccc398836b0a9e1cbc1bb855305be016c2f085c10bda1844310850910a635bc5df8d75198e42d42c081f10f1e462c68184df076e0c0a02dc00106ee0dac31782df0056016c7418ebd0576331a02dc00106ee0dac31782df064e172c0018e6f009600ac02d878f057a17cc881804910aa214c83790b5037e462c21b8e031c56134607c918e886f0aec0ab8e39086e37da02dc00106ee0dac31782df0056331a025ce6f0056000c193862f00960cfc2e5805b1cf63a3410b85f322062154429906f216a42b48c581571c3238bc6f3803b086f01b4044405b9cca085c3e0843700b64d6c734405b8e5a37ac6fb805b20e910de031821709a245d4709433f800238fa025c001009638fa02dc2b70d0d012e3178e65064e085c00181b30e4a170c015872d0e5e399c01b804b038241bc42a93230b3d012e015862f00960adc41d8e76809700041b583770dc60aec16f8cc680570c9ca55862f064e000c73784331cd210fc0158071093e46046fa402b83661c942f08071087e00ac8c08df2805710fc6f0802b1cfe21e42fe843900ca460473d402b80020dec30985ef00c6185c1b884a100b6418410388650e86187442b87e522ea00041bb836b05ba0ba410381a507a6227c19f4003864e185c317800106f60dac1bb8003113a08e445184370bfa00ac3e48ddd1bde37dc21c8de70bca212c025885105ba37646f98dd704f61ba23e4c00106f6155c1b5854f0a920ddc2a9843f087a391c7588e930bca212c025885105ba3874756827b1c0a1ba615c825b170d17f673f843f1bc510de6ef843f1ca900ae000837706d61b8c16f86170472000c1b8802b1bba37bc15d84330dd237ac426831f1bb60bb45ce402b80020ddc1b586e305be000c21f84371c8e3a8401587c9241a17f43de884d0f8a455471848a38c5e0c9c00186170002227411c8bbe913f20ec15e489d8c5e00041938617233120ee39686868fdb053c71247c99cfe0aec758478f9d4e0aec73e45fd86ee0dc41908e7f1caa17f475947078e0e1e3c600865318111e3e32d8655199d1c1e6698c0d0cae33ba374cdf9000237746f1837106ee377c19085fd84124c9a15ec0010bfa390472482bd1c2117f671082bb057e38522e2c0011c7e37f412d8e72864f0c9c73845bd8002392c15c8e22848700ec12180888b7302242d9c03b030512360008e4d1c7e082c6f04429867229ba1f9c10b02e90fc6008827904ea025c83243ef878a3cba150c425234108761b9836905b9078e5d38339176d06ae0d58bcd0a362f2a0d5c5210a322f520d4c0110bc64caa0c0c00d2215059e36a940a803f148461a40198352175401b9282802326fc0b3801112e2007c0c0801911c61e3c4ec40198302007c47189d913a605a400c8387130e23e20cbc6ff24bd06062be801f11c605a401189d30e5a1f244d1897f0aba4e2c41e88491ffa1e1c0c08381070625244958fed12ae404c49d9279096e27220c0c9a30aba54f2011c3b10afa15845d0401f8022472200cc91d00221db43b585910dd100460cb8011003222ec3af819b0b8900664df81970032229c2af8011123a22c40d581810afa166441e8ffd24f2535c4514019832e00440cd889d02d6078c45c872d0ae20872008c197113e247445881ab137e004498d889d03c622e43af88bb077a0062008c011032e227c48e88b1035626fc1f983ef02d215cc06187ed092a22ec33d83bd1172158400cd1d727e2228a008c011137e065c453855f113e06ac00c801f0542039c01183f0802326fc0cb88a70abe247444f81ab0032004400f80c70542039c2fe83f1a3ae22ea150c9bf032e229c2af891d116206ac0c083f107e6439425888a30b1a0ee49f888ba832f065c1508429091a05a42b987ec88530a840cb81ab030210a4872819f0ae6030c252883a8853065c48e84288b570ef49c0851b25dd10a64e488f913b2541c49d42a1832e0a8448e81ab137e272447c89d913220ef4a6a855f23ae24ea150c197030216e42d985ab07e2)) (q (ReplayFast.packedGroup 6 0x6cc0d8891b034e069449083a907a2065448a895726a203a476f8ed70412233a48ac90f120e240448589150706157c4db491b86d6069c1b591d31241233e00b811522e6246a461c8cf1185246e1a686c091ff1e9c41f88a291eb3bcc9eb48cf815e02c448d48cb8686232a1adc8cf06b640ca46fc57f214d234e0b5893a90af1db412c87668d3b0a0c7c145b5875a4e6a299c11511650b4e2b08596822b215c1958115123a24e42da82d3020a4c944948953070614cc1d587ef0fe21fcc3fb90010f4e1e8c41188d302f6237c49d869d13a9237e4a98017004204ec47a81251e264afc0c348d391fe05cc46f469d828615f44cf85bf8a4221322dac93910ae247408a932506560dac2da85bf074224a44a9899f0a661fdc41181a51276050c9ff89d48b7f24e442b891d065616b42df81b703621bcc172839f1252408434e45b5923a0454992836b0b691a7634e939111bd1a7646993bb134916d628a85b50b5a16fc0db81b1034e06940a1839f127654d44be82e50e3a1bcc49081910d3924ee39783d1204d24e61b5896c923b045442b836b069104561b5811512d924667a68f0d04b63d52488c921034d045642b8343065624a41c1811512321bfc49d88f5075e4e4c3f7900112220f2c1e389d5188a24e2488c8f5075e40043a589af036606dc1948911024227540c38917123924ee0d981b5036e0f2449083291376273c0c781370ac248f44d78a691271246648c89d5079624844e789bb07ba4f1c3f8898f200a01fc25a89c692330ec49c987ef1ffa12144dd4115928a003c010801d018a23fc46f811502123c32488d00111ea311448c893890af54149b8800f002e244237ac5750df50be637a82ed10ae3d82176c2f905da3e4237acfb305da3da21b5c3e106d616b42df89490e5a1bd449d8e7686d725241b5872d07ca41724a4c3e31291255e0d981b11e323b0c1058f16929306d40db8ab89277273c49d8944927b3ddc774820b1f2124ee373899e926b06d40db8397157124ce482810f117d24c633e84f2925b41dc8b2432d865a0f72495c70905a9249e24f850e919f249c8df452380fa148a461c8c30166233a493c88f0f0e523a490c1690e5a0e9c813491d81aa24e248cc3c7036606d494949178e2e220247fc8df015e24a247cc3c7048a0a740b483a306fe0abc15881a9016e02f401248ef838a08ca475c6a10eb5232e0f490868fcb02cc0588ab086ef29cc5108a270ca628aa019d32500650b7e14e8371052d00ce1bb82df0fca00cc138948880670f041ca87e506ee00cc8099011048a3fe49b98fd10e92010c811857511d51f961bb83c1006640441ca9027048a232c7fc81d100861f92475d0d5002618e2465c2df06ee09c417185df078209141ca87030de50dde0199013078240441228395203a09cc0e783770e4a037431c4805a4fa20fa39cc67b0ec91716078879d0b3110d60a18a6a86ef0e541228273078200cc40285e30e06409c30990e500d2228216fc24500660e541e082df28722ae216fc3c100660104a2c9126842f232c16f82170e710b7e76b821b1eed00ce1ca83770e5a1cc400082df006610d42ef86f280670e541bb800105ba0dec396872f07821714019829d0d8e1d922e2c39506ee000416e82df0e621cb42e2803b0de655042ef8f43047a23ba2e2c39506ee000416e800305be1cc4396872f11f2005408880f9033e1bccaa085df0b8a23fc9de939508be113412b8e6f21c623aa47fc0871e862e2a47cc39506ee000416f87310e5a23e437948fd853a347c06f48f987820e541bb800105be0dec2ab85ad2a82177c2e288f920a6009406e80a091f300047a1823d171523be2e28b8a91d70f5c0a18a248027004c00480c691d319ec9e448e78e4e159c40b48e5849a482a471c7f507b923762ec904291ab1abc87248c58f3a03c245dc51b0b2d22e62bd884c91631324097850c915b006c00a87c0914f1c4c38680709147146c703489f8afe040a44ec46d074e19ec81180c309664bac81d48858afa157444291be911310742a548838762523a0d4c245052e40940d4827290f3091405b80dd25512186a0380f285e31aa4352807084df09ac137837e85db0bc41768f9890af3da41778f5e90ab40849704851a74e0d44823484d8aba165a41dc4bf0af613a238dc72123a21c6a3f6c0452386103c2f287488023004491b47e580224dda3e4c01123091f0600895268f1f00449f641c980220722399c0112a611c96008947285ff004417f46e980224c4a34cc011287d18be008943c8c4300448ea461d802250a2309c011256117f600893d48bdb00449d64579802215e22e0c011231916f6008943281bf004406f459f8022478a2a7c011284d10de00893d286fb0044940437180224caa197c01124fd0c9e00891ba863b004434c430380224c2215ec01125fd08be00890d0837f0044862407180221702012c0110049016e01e822e809715842be88608067010490940038a5a000a015c5671111000e025862f00021cc41b5872d06ee000c2f2884b05ba1bd2001c011009618bc015800106ee0dac16f8cc7057a012400181b300b600cc0369006806700ac000837706d618bc16f8cc70e5e35d4019854f06e2154c038850d064635bc6818709065e3a22038c02b0a9e18bc000837706d60b7c663872d1ae61cbc6ba8033040e) (q (ReplayFast.packedGroup 6 0x20621b0c3ed07d61bec1af836123d9062e1f383eb0abe062a08fc11f1341111664d891e823f047c4de440f874e15d43f686f5009248e420785e1123905160cd876a823f047c2c084dd07ce0fa42ae8541088a3a3c7458527089e05146f24445823e15042ae858109ba0fa422285271d3e14440a28dec888b047c2a0855d0b020fa422281458b2e0f9c1f683e9107a20fc415882709d2051426c4445888a3a7c22c8de8888b11142238dec8a23019468485108a8315742c0872907da0fac8f6418b929a120208fc11f07ce0fb41f4818b11b215ec2ae88b9107a20fc415882709d2136426b8129020a043437188c9118e193c0d3418b8316150447b819b0ace1e5c1f383ed0f021364413883f117224fc0a188aa8f0326f42bd884d0ace1c9c1f683e907d620f4424882b10321e1c274835f06ae051c1ec896e8a830f9c1f689c113ba23ec2bd855d109a20fc41384d9021a252c0cd8938831726f42bd84dd0aba0e9c2ba83e707da0fac4268529107a20fc41384d909ae04143718183123a470c7488e8f1031047e1f683eb02ca047c2c1812712fe20b441987810f761ed40c583610a8215744e189650ebe27024c7d16922ea1bd24c6c427011116be1d981250b5d088e1f383eb0445255e4ab89ee902719249e545af81aa16bc078479787ce0fb48df86e7217d110603e83e707d203cc22088130f2d047e2c1897f023e1d2a180c3e707d60c024c5c129106d084e2b783e707da042c109939691cf192448e47b58b0a0ef49c085190f6920b62c1816507da0fac28c88e710591ed63da878112fd20b6416897e930f131c007498388e617b24c0c653266d0c06329830092ff0fb41f4812709d125f603d833b02c125ee1ca90c692f305eca4e811a92eb071c315823c92e3037c0cc48e38f32238a49ec143150d24e612c876c92630aa41a18e0124e600721b3c24506ce0abc13a90250086007219bc33703c5244e2b58fe88a6f1994012402b8a4246fc015888d0a6e208c2df490986620ccc65f406b80d641c2046cce71b421b9c6e440378082023200bc037002d23e61e383452581234e1df9395258e07a41b986ff27f60a62453c57d0afe2da23e4c5990afa15fc5c1477d9e2a1cce25a876a8d6f4e5c34cc5210c3d18be2af8fe88c430f940194435886a331230ec1551d95184e3098ef904163e2a309c209041e3b6a2fecf73042a3e72178c63d0d6d003e00782f08bdb003c45345d5801e23e21f8c00f07e1004600780108b83003c3e441c9801e07222dec00f0e650bfe00782fe8b77003c9f145b5801e1a622d6c00f0c5d15e600786208a67003c30e44f3801e2422246c00f0c2510de00785fc86fb003c2f6436b801e15e2197c00f0b810c9e00785bc81bf003c06f431d801e10da181c00f06f90af6007832e836f003c19341b5801e0c720d9c00f060501c600782bc804b003c038401d801e009200bd3550baa1df2007c1b7003a081c1b581b3001e005c043834f091a13cc0da81a5034e0e7c32344f3803a06dc103836b069906de00e8207001e005c0db8087127906de00e833d127106c60a481531da100764898533036606d40db81b1003a0e5c27993250b6a0f841f28365046a1b243b2401d834e06c40da89130a660e8c13984f3003a16b4364937107ca069446987668b5b16ec2d683a3018624c24b6c11b0de925ae2be93b492bb15fc9da4869870e158432a886892af1e8c8e648b3824252ba00ec01d1165254e1e68364927b06cc0d8893c9293071c9ba4945a2ee3c0a49dc5710e9124d69e48649208d24ce11d803d04690c6618c831306fd01662e3805892531b2c3a0912292430abc959491d874e493248dc00d0012050248cc391201a1cf247fc8ff24d920ee7ac81451df11e6e1e5879a8ad3145c41d426f800209ba214c38108510fce2b483f2922b05aca65491186da3d3a487c3312051243601d91ce9163162c45848eb879e23aa456c00d115923361df88cc89a30104268454f86de153a02dc5dd00b5242e33493d085d70ecc17549098c2248ea1bcc37928cd241e1d194ac85930e7c164466ba7ca19aa482c3cf26dd1026a808408839317b40e4437586ea50d241bc381106d240e2eb946e9203175c7fd48cf81c252422a7c37b0a9d156e0c281a50aba156c5e888cf0b0e1d7c5e98bc50ac62a7c23681690e5a12cca788bb9011e166c03e883d22c613b477748cf97a215745e581ab024e166c41e9001271e1d7c5e948c385621b8245fd0230cf6030ca08922504ed1dde09091a08e8f0914a3f46fb9212165a2dac1b5036e1cbc1e2837e86cb1cb4a3441a3879e0dfa08ec57d25e100861d28776803b1cb400e83a50042409c49a933280430f8408e80210ed5047600e83a50ce213ca064c381213d008600e83a511a600841e2811c804300741d288d3034900761b58021001e007406484b503450bce027814283470694007801d0042031496f8920804300840d192df06d62442010c4b50041068e1b581a4823b24840cf411587164d9a010c00f002e0454043811506d64c94396800f004206c417985751186068c4ab8901121a24541d08747023a24cc48c42f3822a0dac992872d036606d40d888cf0df6230c0d18f0d1e2e255c48789071202242c45f82f3019e24541b283a1052e241448182b90b69245681388d307522452467c11506d6) (ReplayFast.packedGroup 6 0x259a0e0c2591922338c1d683390dd63662056c56124e20b4c434807f0caa0d7419e8339111622343e9878310461cfc12a86bd0b3602b42e581c10bde149483c43b38fc61db216ac3b305a920b63f18d4e855709141d183cd02d64e643819447036a0a7447e811128b20aac2a98f8e903315e41bc881588ea259a3f1cdb31b7e06a40cd8af50d6e366238dc7030e351a561c68a768ca315f42cc883f0f4e1a5445486508d2b33849368af28ca32adc9368c58835306a40d245f786664cd22f2c11f07220ef42b08599212a20f441f8ffd200a49ec67b873d0da217dc2e686510d290fb6479883e85d7030c81c41a99b660bac992819f1506179440a8dbf16de06a440c85610fc636e468d857f0ac216644218799276a1cbc1e08399187609141bf82b117ae01ec07980f10146033c1f648198afe15841e087e307ca166441e90011a36205e0f48816835315fc2b083c1073236f49da8599187e20f4421824520021e648538d1d10322f6403d80f101e6033c05190e5204a09cc0d482b104dd2066122857f068a48f401980cf19ca21441c68653126a361a40bc431019e441240aca831b7e2dbc1878c908fc7049420b47bba84a0874371817b28561cda3a3c12529f91b5e2908d9c8bcb0bac3b08dc085d736cc1758a830dae179412283c10e8e2dbc5da883d0f751d1e1228b71176a20f46cd859a8bcb17942b087470fc61eee2b08fe88e8f2cb44548b6c8daf0bac0cf86d7048a0f043a38b6f176a1eea3a3c747078209145b88d85176a20f431746d795061b5c40a8b6e8f7720f43dd48158f761f8e41e9001188a32423ddc9130f6b12d46c1479784420b7236bca8316e2324c6229001107a18bc25a8d8485d70bac6da8a830286337c5b586d70f2e345c09f89230662417a3cbc14319be30dc8888bd500f60cec1f28e5e8daf30dc1c88b6b1506050c66f8c8f048222dc1528d17077e0f943c045e596e2324ca838dba85d71b5c175832b16de36fc2b085e51a360f5c9c445e58afa1e5a175ca8316de0ef42f287b51b7e0e440b287291922346c62280d504820baa3dac32b077e36fc1c88c910f030ef40b28729188a035412092570dfe36222f2c5e517e51b5e36b8b6f0f6a04fc3c0905e8f6b15f41f2879795d220f42df8d988daf324436b813f07ca3d845b78781824a346a36bca830776179412083e516de311406a87b724ae3cec3ec86ff10e252a414245e5987a3cf44608b1e8bb30af41b3444f8fc6429a1f5c571204611b433d85590dae51e42f2907b001a13321f4cfa9096614aa1f3c39723a20d0418e81d1284905061e6904a81ff03fc0a0435f870a1b0a180c0ff09a624440a0c06d02810bde1de872902ca40047fe82f70fcd088e15483431b19062e12288e8823f062c8e4811e84270f2c38b851e8317062c227835f0602088c227835f116a26f408f83e707d2084c4c2859b10862054a2084b312ed0c0608f844f06be0fac10989aa8447047c1118761060222ba111c11f137a158c111444f8ebe062c1f5811f137a26ac085844f104e06ba1afc9bd06be26f408f859b107e209c2ec89a68e1f1c5c10f45e1830a52520c5c18b13790fb60d490e487d726f42be811f0ac60fb41f5872902c6062c8f645d98216113a2b2c3630af115061e5870f0eb5149e38b88ea823f047c4de451f8b1a159227cc0a3020a1bd226bc33906b512462c581b30331121e47a911688ff180c22cc4410c6511161d3844525d6150437a4447817202fc00e44418bb2175c48e4361884e152a1afc521134d0b4e32a8918823f047c0c5c5211341047e47082d3137a047c2b087290a4e1784011896e823f0b4c4de8729023e062c1af88f1088e149a1afc11f031626f416988e10afa1ca41f683eb132e15748f6835f06ae066c84e896083170b4c4de88e10316066c47b87290a4e15744d0418b85a626f40c58973076215f439489a707da0fac2ae85bf23da21241ab93c483170b4c4de857d11c2062c08283610882147c44e8780889f0f9c1f6855d09b11116024884b24ea2472220c1050afa1ca41f383ed07d20fac220855f0b2620f441f8819103e11fc324891d24721e5a220c51f13090d860c5810505a626f42be851f12bd062e47082d3137a15f437a80a306c2062c4ad88a5088212cc4ac436191c226f4169836128220ec437a85750e5a15f4394816907ce0fb41f584590b2e47b441f8849104e1e1c227891d0dc6135c222444f87ce0fa424884871d1e13b4745436185a626f4470857d0e520f9c1f683e907d6113c20791ed06c23a3c7458e1709f2051c71647979d1e446c74544598aba1164a088781923e0e0c1d8930d07b5147e1f383ed0aba147c4264581884e46822a0d1c312390b4e4de811f11c20b4c2a089d113ae1d7c4b789a10b0223dc1d7857f0aba0f9c1f694fd06c2213441f8827028e13622c0c75f12de1a5c1958339066616044a34541823e26c2223c55d132d0b4e4d889d70a820b4c223896f0bc3066c47b44478a8223dc2f08947088e26822f0c69706560ccc2c0c9550acf0f4438b8d9e8acb1d6c34f876c8a8322ac0a1893f088e2662293c3ed07d605942bf91ec8a231324097811122f10b4e2bf82d288b3113c4cc85651311113e2ae855f13090b4e0b283eb07da1c9c2b08817107e0b4a223c5670f2d0d861f683eb0b2e0d8441e835906ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c2c086f50d1202dc36983a9092124d62ba872d0b1605a449a84c90dc3126c2ac4485890a1d9a254c4c70dc112160d2858b02d21cb42ba8897090a12a444b81a5128e1dac9c2922b074605a4338894b026a06441b2822f017a1bd44a6c04704ed252e8ef836f0379251e0d28327127f02f437a80470ed619c413b4485912e15d439681a50b1605a424284a9899204bc2ac893f223612a4458938523b524fe2a585130a2a1bfc3074485834a15f483985990d1220f47fe84850dfe24d448f858182361bd405b801d0366160249ac327123f1dac48cc671122702f40e28276920f0e8ca634021848a0f340b4889700420d94915812f26c523de163854a91e7131c82048e1a552007245ac0b7116900861d18169048a0f1c398876b0ce2008448e85e70df123262908dac914b446c2894897923a19c43b548518aba157c5aa4825845e0dfa40dc27304ee175c9204819864e04d440ac1b3045e2052361c68f112e22f2328c1d5033d11c66d98a8303aa1aec0d4875f08e22bd461d856325c21e9c41f92f30afa172a238c6bb07ca194401983e103521d7c0ea839b1506067c9928db3048a1cb41bf84710e622064a0786c2903341448ca940088e31b0c23890228d872bd46e086c311e6360a328c6bb07ca0f840d487630ebe07541cd8a83264a206c40c86511b65206e35d81a903aa1d8c3af8a8310362a0c0ea86bb03521d7c3b188e1104a4c940cf83e507c20e6c39682a912f6091ca8c88a50dfe214410f48a585521d3c7958205063e21462bc81cf250e0d8a412cdb31506075435d81a90ebe1d8c1f2839b07c24c9442888190ca32bd42b186511b812066811867b0e5a050c7e888c106fe4dec051826905c6041440c85630c3e05d240ccaf715e6209440c485183521aec3b1875f03aa2a0c428881b9b66229440d88c911e618bc2e548f3907e1e9c08a8ce290a3075454181a90d76214400983e5073623cc17181c323f614a4460887e91e7075401b42e3843a498417148518ec61d7c6d988e1114a1c7c7958851192222a46e048e19afe229440d80b1119336046c388a919011d3e0e1901d04ee1d04a1241d5835207543b186ba859b0054004811a83ab2a0c0d486bb03aa36cc1f286f5014614a4460859b10861e640798f5302a23ea20eac8e102f606a42ba82cd03aa1d0447b8529244a23220eac2cd0d760f9447081a911e61d3c0ea85291182528c7d48fcd1efa43e415d8ba28e9f06a435d88e107ca0b3448e88f302f60444089852911824a9c3a748f387820e6c01988fa859b0b340d486bb02f623843a0852920724c0c464c8c11e6230ea166c1a90d760f9447988e1078223241cd82cd11f6241c0f48913047608cc220804703b9244e948803b254a0c7a483c8c10a5236cc2cd883d16de3ea46e0936d1a3523ee0b4824512f203ec1b242cd8d76230429481a907ca23cc47083c102f623240b4839b0e5a2a0c08881130e9e0b341bf824b0f8207ac47d9395289201847e048fb827e1c7c17c8d1a8e9f1aec1e08a83284a1d3c19787c120a63f0247bc245120d23ce35d875f0351238635d88c903522a0c3af88c111c2166c41e900116de227c64848f1803603ec91148e9a12225f2470cdb71b62323ca838b6a91b3184c7728f1b01d23ce2464c19b0d7523061eb8db2916f479437a40ff81fe0a5a35dcdb30d7612d445b48b98706427245bc8b91a9e22dc2be88c10c5e231e2df8d7691830ec44248787193630ea45cc1a90d7622dc6a78a8311721b0e31786c30b3522e633883b1108621243cc87871172028ca478ce301e601d402748b98762523c1ee8ce3067a52845eb48b783521aec3ae8dc0916b02f400e48258aba2b9a35dc6bb1b651df61d885631fe11aee0d28d4f0d7622d46dc8a8318761f543be8d828fab0e0c2af80b30cae22e49ce8539090620943c387d5116d22e61c1883f10921f443c388b784c60d7464d48b59a9e1aec6488c3b075a326c3fb882307ae166a457c10d02b9098e059865704c522ae03e8eee914b158c2af8ada8d77069c35d876a902701ec19d815e8d770694a0c86ba8e7f19dc33380248d7736cc3b58d4f035206942ba83a50e5a1cfc40983d102d20aa48e8888d07ae1a5c19594f906f21aec88b488b8686070c154888b0c8d204e4098868911b05ac1a181c305524744445c21d24e653e4123811100391936345864d0d711cfe39f886987ae1a5a42fc3c7253521466de92511a312136818831b0dba2f1a32ec5cd0cb91f4e4b1903f122519763e9865c90971cbc23688810b1a47142ac48338f3e168a3bcc7790b4520b62b08599207a4a3a24ec7a70939206e579881915ed1e262bf8789113d206657888a9156d204e19c8ce28e631cc484447e382d20e8c061941106fe47dc13d47d390be1f4a08fc39d04f1006608f8018800f047c003477b823e1dea3b7c11f0edd1f4e08f881a8b47047c2d14779823e1de23dac23f06151cfe1998d1a8b5f01f407843b380fa03ca1adc07d0b5d070640993d6835306a43f18a831b6a35340a18cdf06720d6c6cb41a99b7e06a441681c107651b0e2908d7683832a0c0e093c70f69070636181c08dd709141e6816b0e5e164447586a129160dfc81886dd06361c82361d4cd187507060e083870ac21b0c64a90850fee208c2e5c6d70b350b4e1e491df04ab20642bc855706f6) (ReplayFast.packedGroup 6 0x1e2e8f589f10212291a0d1c24904f100a639782450345009e3668f948043009c01080290eba096427eca8f14fa00ac5254027804e0692256d4710bd9009e2568021004e13f427791170b121cbc0b4876d0aea1b8227ec3d112e112b60138021222e038401486f30e5e121c3c584ad09fa152c26488b48f1722743b644fd8042121c38b911700521cbc1d184ad0a96151426481830f1610ac25d44ad82d213f425685750ed91e362f88a88804f0694010802709f61cbc0b483d127ae147c2ba8547893213d211cc06720a9009e013841d0856151c07c80290de6008411c8717034a1e2e12983d128322064a5b81130076011c02483490dce3e747c58fd51fb23be4309878c8473009c2a380f90042069482084c7083a0f4440c93d70a3e044c007844112bd009e2a380290de6008401394b10f161c3438982bd034a03e41e88239129a20623c5c69f27ae415412c82cc804f46ac07c81a507a2506409b8819296e1f0c0138113008e012428383490dce3e747ea8fd91df217fc309878a8f870f4428f889d0975151e3e185750a8e00a4a0887cb024200842c488f50a0e1db434f84b1019e547c0c78a0491eb1f0c2ba8021211e147a3e1c3a30f86060a452c57f26d100a60d28029121200844b7851511ea445c9c28239127e1b9c1a488a50d8125ce4c3855891eb15d43978169031e259405e86f5008e23d4386871312e525be48480290aea0084397816912de445c9c28239127e1b9c1a488a51e8a25fe27a897789f612649eb496f805200842ba858902d203840c7896f02f622d424d948c92df24244b7802892e71cfc13b496f8042063c1e8866712de25c699693d692df1c3438985ed0e7e24742f382768ccf199c4aad21f123924260d2802900420f44288889d081e206405e81cf02262294026481990320daa373c955121233f2014c1a500421db41e880290dce5064a58851f296e0d243868713039212dc366946529e2023c7ca49598a4232224aac90912b11b9e0d2802107a21b9c01489551212147c38b8959867232c24aac6970dcd24d66c98cd1005635ea498cc6b07aa32923f1c33318d50db6852836c8ed3095c3f146e7805232fc6ad802b1a910b4665f8d5b0dce3522014c939004300840148a90804300a437981a5126200a43b487cb271621243c3860f0dfe1d9c44b82d125f600844aa8a57270a04dc49a80e1069e507a4aac3b112120f641c08a4a85a324c401487690f964e2c42487870ece14447f68a57270a0f2419380e1017a0b424a3d13d02b924c60148a6291b316c415a48cf808e060a462c913011d22462908a809007148453f47c384720692379c52114f919a61b993b286db0aa419442578cf219a4012419592aa00720c8c5610aba29fa014c1a50b1606542888029018650445b98959032206641b78e450b6a109c12b427b8cf6408c3e1827a84af00a4a088195018606440d2858b0a222dcc4ac819906de39142da938512b60e8c12b81c306da14b404794bd00e50db6259802884af06942c5819906de09ca0c8c19500522dcc0d28511064d00a60d281950a22162c1d18191005205ec05b80bd12b60074193836b084e4e141b68257112e1bbc48f85a78a5a4c142858891058d095e9c284270b161bcc1a681c305ca169c12b93048de7200c42384c70a25169e9c284270b160b9416e8257069a46842898083098e233c37984b70b4e4f7230ac2a90a931c643c7411f8e321852014c191034a0654288896f00520c9c06d81cf023e251c2964409918a166a08fc1cf0746060c2a285110b16142c2868889084a1024026808f12624fe446c40298b1614442a483a303061bd49c2819906da0dbc95488d90a5a446c79984b70052047a46cc3a30306151437a850b0a1a109c12b82ff039e0b922a4c3a30306152437a81690556256c4839013039e236413b496f832206940ca851102260dac1b787670a220e8c44b87c304e510261d192eb0811259e3658278928f117c229804c91b3448ca844191832a06942888239026a0644168876691630ec41dd8c60902b04d40d9822f01410b460b486f50226225c11782d106c908e605b8946832b259c0ca421986720f720cac767032a069440a9363074605a43968575112e4bec10c9385079203844b28935017a0d3c1008183063e011ca8e4219912e23249b1858b0692476c458850d0a1e131c21390450df2121422081d3114a086411c8bea902b04dc09a818f102a23644b3c52d123f12dc3b548d991921d9c05e83490042225c45286f525f63d14023905911b2247c0f14815826a04bc40a4965864e1324256854a92c3151426487c692bf420c01d846492b70f344b8402b821a00aa3cec59b0f3a03ca0cac1950ed3227425a8768892b11b425980030ab2131c2649083092a19e43348025084a3cdc304850e92b304d40c781b312ab08bc7224195832a252e2ae855f1af524fe09a812f045e24fa4a3c0bd036524fe09783a30366046c05b81830a8e0282483c245120d229605e858180761bd2242c11b003a02dc37a43a98e7e24720cac767090a299c0d2858b112e16040ca938523b624fc45283a8832b0d3c44b92fb034a00842ba872d0b1605a40ca818f01c2080449f8327099212b428991db055e0c7a2c0c8970b1624d49c291db0b022296264812f114a22c22c0c897126a4e148ed891f0753)) (q (ReplayFast.packedGroup 6 0x840f789130972117c2268083010a2b54050819503365044264811120aa2a1a489c1ef026200844ec8ad50a5a125433986cd261e52844e5808901420b34a0844958a5a2b5499280030b0e11b448989d5282215cc44e9175092a15643b292cb098e2662489c397216246ac0e2930f282a19ec10e87650d0e12a20f7c131096607ba22ac009038a2bca0f7c131096a04c44ec88c30b0e3cdc53591350c1a29bc0369304826300844ec8455270a0f841cb819f03de244c22f844d0106021455b8acf0d96259c13b8373045e0884098831e959f0e5c4f886f50e9e43bc4b0898c93e3161c1cb876505e22bc4098822e922714b425d86cb0d8e244c04490b100ca0b1c4c641efa70a067c99283e1072e1be435886cb0d9a25d44da8913047607c40f789ab156e259c479c37304920c8c3a1c71100491ac69c2819f264a0e5c2c3841d0d62253c22e862504764ea40e281c703e207bc4d58ab712c22bc428987650e22199c01246b1883a4e140cf932507c21d0c314862d001e1d9439686b1049225ec33346b18d6200943b8871122d9003e2c3925b0e2e23cc007474393e2189237cc4bb0ec61b344ba82f30d0e08ec0f881c9098e1be222acacf211a00844ec84550d9a2b3c36383e1096e272c2c382c70e864a6428549cb889a019482289ca959f115436386cd13b208ec82294a71347161c25882c722da439c2854455a64a00841f089d9072e12ec20e8455129e117c22e862504764ea40e281c70f9a1d9441289d50cce4f748d08aff23b61b74137891c904b0e5c03690590b624bec30688251e66415c13787488f9b12ec20e858710da01b40f989ad0a2644d42f684730ee1115625d841d0b0e4c9401083e113b20e5c588845508c2020c04286d50e5a1f3489f89951346124c82b84c906ca142413494da934704bc1178ace8f9b02843a789a28dab161c99283e1072e1d94397886d046a070c0e386d504d20dfc56790568dab161c1cb80a105e2258412485ed0a11115625d8b11083a161c992802107c227641cb8455227e1f343968af5033e103c23286290c5a265433389ad004a142436a90e7268a247257ac3e1072e04d4579826903862b3a579c625046618a482c47cd883a161c99283e1072e1d9439787cd15e601b411981c304d20dfca6089a88f9b1d9439783e1072e066ca5b8af5047608cc3e6862d038626b222ac4bb1622048420e802107c227641cb8fc116161d3c4d180a10232071431284550099268e0cd89a30de92c2e2c387650bd60bc4585824711de452a588c41d0a1e222489a82c691df23bc2484b0b8f12105c6354add838e18924cac1c305c517f62c483e1072e189411d93a9038e21b44ca81f3264a17f2461d04511852b560608adc927f2b543d3893e95ab1e9c0bc8ad495eb1d9404d88efa96e23ba579d05710da0dfc134823295e3162438b8513043e258256ec0bb0186274a56bc2b103912b3ea7189b10a1102861f0839713a6067c12380a10b1640742ab94e322d92ade9c2819f116a05ec54fc13112412a1e287850b0b121d948ed9022914f229c6444a73838a285c86c82768f9b16c411d82330c06070c99282690a1e1f341bf4a6fa0b225c2461d4eb12e11be638888c2811709dc3a481c70116059c37c463d920618f433e875f0d6125c611d8971046529ae11d82330bba4502534cd2b27122e0233ccc5b14162cfa254c39704ee09cc33c8373132a12a400783ee9393132411789b0813715dc06390d3013525bea4088888c2740e44b782748bfb26b4289420f9dde3ea41078f9289ab3ea47e382111f25085626a8fcc8417272430985fc8413082c10a89c914d2082477184cf1dcd29a676e84cf1db1085610a820f1eea3dcc2678f7084173e24534861304163bda534cf9f1f3a133c7cd4a258aaa26b246bd49311ad2886034805f0475285e0e2823490ff44ac012461d90fe518c0ab861c93fb011420289d0904b0e5c1e191df025e0ad441249f1883a12cc43e846493bf15544d849c7938e1e244fe88a493bb3bbc0a78ed093b30f9401049d7a97248524eac19f07c240220b6c16d20d1274e0cf83e1092127469218276939f070ca12901c939b4114874850e8e87162c0cc81350e8608ec4e5c235038a02223a1c58b21ce1d0c28441fda08a4a2493781fd256e52fa4e4c6131dc90bc64df827905e219f24e3cb15161622a458849c3a1da019c213850e93835324a86811a937f09e42f1827285eb42bc17a49bd8236267c96149bb8e62095a4d9d1330d62095c0d149a99362161c82089a900060dfa4d8c55328260dfa4d7c01d116a02824c6c889131a152a4d6c4c7282651c401249ab826208bc18c49a9a8261424286842720ad229e4538599107a400444f8b6911522d8a315c62b28c9269ea3e9384934b0a94084941a91d3043429088e90b2921de2b1887693470b3482a43ff87fe16fa4d0c7c3065d267e09c8131032926769cb8a8093370e749e049958eaa26524ccc6a9001e095c9f449978ae216f24cac90b0bd9264e38b83248a4f162429349918ac61574567498999ea36b46c78b06890f1c5c24344d59ea613547db4985a8f609da4b8c5dd0c61254e122895292df010c86a494d94fa363c4fa493f9ace2b5c08a8cc8921314845a748f5950229ec4548a3490330c9c0ca47c382da4a72010c021034d06560ca80bb0039) (q (ReplayFast.packedGroup 6 0x38406d83ef0f86156400e95150e2613bc1068f950c6623740e9820909e1156e25984b7222e4e14090855a841b11848fd820c8ab701ec27885210b3621043d1815b02be042c19a8acc89e32bac6bd8dab16b23692171c5630bd1011601384b300b60b8c022802107ca016c1cb80e103362b3c278916b22e647ec4d1827289e3016c0138021033613c425b84b315b22fac5f188a91731151e39f827889e3016c0138045159e12dc010894f03364c9424d84a7096610742c380cf072e1d7c1f78577032a1c4c2ac84ef0eea1192022c0270966016c171804500420f841f2805b072e066c9f0803d007200ec139821d1615011601384b300b60114171c55b0ead01169928027096612dc2c3802107c2016c0cd91df270a24a4022894f09e22b641718491013611d43af87710d122fac3b98bb085c7145489f83e5129e0e5c02185470eca0b8c54a404580420f848ef8135025e4e142c3819b264a10741f28397008a124411784750ee244d4820854513621fb4232890121711fb63f68194808b0f941cb8041008a010c2328b0d0eca0b8c5854b0d87c20f94a43863312022c2e5678a94925300841f0819b004e12cc1f2805b072e20545858515152a073c13b8273125250922a3c4fb0ebe0fbc2bb85469617016c5678fc095eb0b1c8204815a3be04bc248847510292b3e2908bce942f175c73144238846180c28749fda39e533c4e3c2a929f1156e2af855b161926b62c4925a9347087454a487d831e268a3bac6330b36175c2ee884304ee1e6405180ee832b21f44fe91cb21b5009e010805b032a023c06780030b0e126c01387630ebe18dc25d889d26f615c404b80c10f860c9c00e806907ca3e544e34027832a1284010805b011e0e5c1f287750eca0bcc3658a172a5626b40348026942f1d941f2819b031e4c14a8a8027159d1dd601083e5032a129c2c3805b011e1d8492d83ef0c6e12ec0fe870d0e263e5412b8bd10eae12842c3818f0a5a1dd42858327018226124e3ca17138d268ea86839710f653bc033897b2a5643b4934419580b6023c02d802107ca06543b182f30d8e2bd401392090a5a268a57acbd10eae066c567d4f1152b2a8c3a98ba6942f158c2ad8a94832b065425d49ad97a21d5e5cc87891625169e8749059097318348d0437d80ca161c4c684c70b4d0d862c3808900ca4c1425d91351e6d0c5e0e294f2823f2e0c3c48ca6814326c41b0405b814212e402f802107c227641cb9325135a5434a7494c9033e1efca9590ed0b0e10744df901d04e6088402d826f0eae1cc42428317057a0df408f4317872e0c5a3abc87b13621d5a4d6c0a1097200841f089d9031e2b3c50b84b700be02240e2803904ee19b44d64a17959e02840c784b900be276425b8a1695e3166c41f8a738f4e262250bc089038a00e413b86c9142e536c5394acf8142063c01084b900be0f844ec8397159e2b5c543ca8701112b7638c8324950f2a1c56bc1c5007209cc13b837316c20c7c3b281f10cee23ca567c4b900422764050818f137a02141f08a8786d6132422f898c937b017c04481c5007209dc48189bd29b229ce8229304937b29cc50b8425205e4c124d6c9ad0e221c640e449ada60a0c8c2128ad69333166c2cc85250afa35d24b6c8c313324c1225cc0a1004227644b684b892eb532453790ed215216c480e94c292db12d437c4921898e1c7237cd32507c20e5c37c896d12ea067c44e841d062f0c5c490876492eb25b430a86f892db1be499283e1072e14b44ba950d033e0c5c4b64975800604dc24387650ae219ec98789648df312cc37c450d8a1a1be629689bc897312e425b93250972028401083e113b20e5c37c86152a1a53240cf841d062e253c490876512ea26b431488f30e6225ec333944e935b28849d4848492eb110456e4921aa1a1c5c578945f06490c5ea64950d00ce53bc876952b0e6226fc139901d04de121418b85330ec9185699281370336162c1f0841d01c200341b584c91242144c08c894f0e224ea44808614801b04dc2c583e1072e00340e28625046618a431688f307e21cc439f837124b61d9237cd3250972028401083e113b20e5c43d84550df2067c25681c3046601a457944ad929e10742c394c9138212b48768069144208cc314862d04d226b41bf8757a972144a256c9610dea144c3b2936b0e2608ec31684ac8df300844ec84b90142143643d850c895b1d944e881c3135a144ca5c84ac8a1b162c22a83e1083a0dac264854b0a264dac22e823a8973276401086f9004212ec3b1852d264a000c05083e113b20e5c43d84b90a1a066c2bb89648a1b25d4a6482f306c226b44d88627144242a21b0c5870a1a0d84a5c875692db14b44de819b2992272c3b28a870e9e25b2543d0ed138601a438c89709397161c92d87171de526f6461887b0a1e26669b5823b0c0625c24b3c7170ec9249e01c8009038a21b413b94e113a1244e09c8ab6897300240e286252a8608ca24ac009038a29bc31286070465090ea4389708263002c477910c814327640108397026202849c2891315aa067c3a19411048600ec25c844d133e2bc43b2424395aa125433994a10485244e09884b312251d0e33d930f20464e141f08ad5033e50443a7866704ee4bec4de81c70e85244e0ca813083df161c92d8717124d06560108ad50a5a51347e040a18262) (ReplayFast.packedGroup 6 0x4c9480e85b1056a0f8413740a1801a0054a648021072e08a402f87bf21da1ce4992901d000212eca40845f07c20282114c00d002a276401082330476070c25d862908ba1074a40822912de143c1e2892084535204a868397264a12b40cf401593b2003400a8269208a47d4110822929b2018c43285a508aa02140b785778b0e3ccc3b891a108be155c496445580c600841cb8089007200ec0cf86f513a109a600a84bb13b200340108083010a0e5c1f09325033e115422f8461046a00040e189c9208222243e494c106fe09a437a876488ab107404180850ebe117c23086d5162101162208630802b12ec20e858713b20034010839707c211540229325033e253c2bb8b110b4e117400a81f30c4a1c7408d81c70f9a28943b2851313ae1bd22bbc45507c210742c3806d27d62bcc3b281c31049011601089d9097611541f0800d072e08cc11d8001038e070c3148a2508ba4c940cf80451622410487794c1242a060a286c75f09f90d8677a81319f6205447ab4037a5320d82006c021072e0f0c01b8131068a04dc006850d00be2a1a286c02102620d1401b861509750036098813700420d1401b83c302d60e5c0048ad7001a12ea098c03700420f0c2c5816b072e27640cd818f0262435428687ed04f209cc4df901d1362000413785770e8a1b822bbc67d0b6e18fc15a85770f851fb602f808906e608bc26492b3083a144c4c6811926d6118ca30450d804200dc4ec850c826304c404289bc826311544b6409b838a1d94a5b8927046500de01087ed0b16066c9c283e50262274c1e18199025e05ac1cb809b0ebe0d9440a84750ee244cc01b8995056904c61cb831710ed026e1e1858b0332066c1f2938502d60e5c3b2872f06fe04c44e9881508ea1dc4354863d26e626c404d4131862e04c23f6c0210786162c0cc8135025e0f949c28397049208bc40c875f0fd921de22a84948fdb071443b90e7208a41649ee87ed0c0e189243bc1c50466021425d48198b1606640978135045e091c9c28765124e23ba3f6c2c70a12117c25d47c98106117c82a898c8eeb36546ea8963160d1da6490850e8eaf1074102845f0a1d1d3621186328e7342a4876827287eb2c1467983f51ba91c761a393a88dbb14846bd4613877e1cc2308ceed01d23c822f5cf3f1de203a479245e98a1e142488689608bb30914816941503da21fc19741f583ea176455c45d5922e1d922adc4d303ea17522aac1f715b911fe12283970c2505fe1e083ef136a091499293d9072e0dfc23f89b1083a05fa23fc37f27b211fa1f7c6730e7105fe2c385eb01c6415c28986dd21be156c450402782fe00840138245072e152446b936307de04d40979415103115261f28033264a067c2aa841d096e1d941e08245072e1cb41b2857511f61bd405e85490b0e0f041228397136215642f580e309560cbc2f488a08bd7161c87284d30d5a52cc8ae85128aab21e41f28033078209141cb800306fe15543b286a321ca228407185d908ff14b423f45e9a256156a2ecc2b103ee17622aac0330aa9156e82b8aff0a2515561cb83c1048a000c1bf88fb0a5a1bd405e847f0a930abc19788b509cb07d4269447f8b0e26a44d886dd29821c74212850a87df009c01083e500664c940bf8587078209141cb819b299a0394a4981410eca26c4344872d29c60fbc820851515b2166c41f87a7131215f4369877306a2344443b8acc87df009ca6684ba82ff009c44087130e1a008446a80e3019e245c12287ad0ebe1d84397858707820e5c1f29325033e00cc1bf87691362415ca5c83ef111217ac28a859b107e401424d87c302fe40e43248a690e7a0d441c692e7167d0fbe010891711021cbc1e082450f5a067c389870d0ed212ea107c717119908262c3850f0a1623dc18a86110aaa4d920f7c1ef162106565f18be915462d645e4405b8e5e1392022c41d0a8a3ccc89a9040804f009c25b81950eca12cc022802107c20f9402d820f019e08244a585e884130084396932510fa033c1cb819b01c208241f785150ab50fbe25b841d0a96143c2a284c72a2a1c64106873f1f2a45c43a4420989660822107c05b004e00841f28045096e06543b2932507c2083c0cf83ef0aea1cb4259841d072e252c08f81d308fe15f422f845d1f2a085c30588a711d219e4154821f03a21c442a4460b922604e446789aa88ff067c01083970f92047c0e9883d1ffa11fc4898139126e3f0223fc50f11ee1bfc344874c87df15d439684b70b0e07f41f794cf1f2a117423f8441217224b2107c4b30042066c8ef9385026a08260fe820d1f2a117456c8209190632246538abd0afa182a104c07b1dc2083c2908d10832b00843af8027096601141f2805b0bd6065410480cf0bd3074c2adc07b081113c625984b7083a161c27889130e2e496c09c82f10d5208048d244f1896e161c0fe94cf1f2a1174a4386330bba082a104c05b004e00841f283e1008a1d7c0ca84b30bd6074c2cd88410f4601ec10483ef03de1c5c22f80d70cf225f419d810d1d8e2d9406a8c8887df12dc0fe8b1108be11747ca4209808a009c25985eb00f6074c2cd88410f46067c25b841d00420f94090815f066a0cec33c820907de244c09c89f087df31ac3c48b468413271c88641d3a2961e244ac4195a64a1cbc25984b70b0e00841cb819b0aee06542ad84a70936)))) (q (q (ReplayFast.packedGroup 6 0x504391800d0ed61db496f94b7034e05ac2c3818f0aea103c0f99487088218cc0ee823308c607f44b241f38aea0e9c07081f3040305ac20e858708ca129c24d92d727ad015e0a08057222e247a02bc141001a12dc09a812f02d60d2420e842b0e46161c26e876b0eda4b7ca5b81a700ae521c220863303ba118411941dd83ba011c02186f480af15d41d3834900ae07ce49b81fd20c608d4a73891c80af0d243738f951e763eac7d38ee91f22015c20a85f91022203c7d7879110b244d48c98fb31e3a456c44991dd245a0d820a0c1a5097607cc0a08259009e1d9c10080e1011207f40d34201834e14b40fe837d011107f601c858083eb161c92a414189761b340fa81f3097605043b384a10d964c148ed891d034d050607083490dce52dc0a0808f1f2a14b4a788fa883eb12ec36681f3222e1d9c0d3834909761b2c48e81f523b64c120fad045084e10940a09285011e0be47ca8bb083e721ec09a84bb03e609640278767011246ac01c86f5034d07ce09784bb0e46161c00681f30ece1b1c36581fd03ea12c20fec58709fe125ca9281a683eb11d42398251034e05ac1d3891d245644a20f9c3490dce04d42c3869f07a252dc3ad84fb0d9a050404795451f510726a43804482ff34cc69b802b196d050611a92010475022e12281f4804f26c402d400d804200341228027028200cc1a08347138a21ac0bf87cb03e6022a0a0c021001a07240a0854883e7475c5024141804e1bcc0e48021001a066ca49814126362a44344859b0ee620fc5208a5327be27a20e4c021004e1432073d00501cd018e9c48a5a801b018c00681c9096e023a0e4c1f3009e0032045c08b1411018e0e48021001a1d8c1cb83e5033e07cc03186c903f752840bd899a80c7070c0cf93a9046a018c39c803b229e21941548ab705ba407412385b48077070c9d4803b046a018c3e080b7139d07ce013800d00421d8c27e41c9801a529c0108763004e0f9427e81c3009e072403184b7011200ee01d821d26c1072601380210ec6066c27e804f07ca07cc31586c90c4e072426394a1133600e4066898c83e70f9411a81c309f900de00a8037077a0ee451f41efa412467c186850e83b71a3c369416f94aa4e2450140e7a4ca1272006c1f3264a003420e81ef0eca082c0b7806323ce0804043916b0c1a002c9bd857720161d5c073416f8416077c0f787650e5a07cc20e8221004e1bcc992802107c20f940068397041205bc067887d00d24b9450684b30402085c3e585a511ea166c0ed883f2a1a1e9c0cd89f51b1e292451786c3149d05be0fe872d083a4c941f083e5072e4e1422e819f042e05bc106800903f608a418a831b04de23cc2f3891c8453468410f90f303b508368f384b9040108260fe879525ca4c7c0368208841707bc3b2822103e6009c379932500420f841f2800d041647e4010800d07ca0f8499280270de607cc11081ef0eca082c23084d484171cb47ca82fb08ba3e5420e820b0bba18cc211860310fa2bd20f7c587004e0084006875f03de07f492d87170c1a511410f84fc83df00843af8587044207cc01386f307c20f94006822923f21d7c1f083e5072e07bc5ed820c83df544c27881ee84533e54a438633120213f2110c027001a284a0f9c0270de600841f2800d0c6e023c29687951425068e347861a82df48240fe81690c1651143068f328117296c4489388806f229400aca0313fe22a4504400d802a12cc0064015806e00340108015011654348d483450df1022e1cb83bf068a063c37c805f15ae022200ac037002a00841f2887b137900560018037001a00841cb83e507c2230c24a801500d24dac537816f0c0e25d438e858b031e2724289401587c20f9400a823312e21d940e192fb204500de00684b3001a008401b808b068a07c40d187430ec9068e9c2932515aa067c236857300b6131c12b8984811700dc0069045011647d464b408b811600dc822800d0042325c1cb860d15aa26ca045c02107c2276401b9045001a16249f5886d0bfa07cc3188ad5142d00de0068021072e00dc1df8345270a068c15a8ad5033e1c6438b89b30ae60fbc3b2890b0b7a022a0d1c2330476071c0e2902f133e0c9201eca8b140e4abc54940158b12005201bc58713b2003401083970442068c01e81c3006e109479b86092162144c2a284c915aa1f1c4ea4037804200344ec8221034600f401b846d072e2b5404489b3259500de11081a3007a371c01b41a38b0e08d40d1920f20461d949078ad5095108862c3823b12e2068e21286011e6d0056121823a801b00841cb800d002a0efc1a282210976068c0f88069155654ac8769325137e1cc41b8873f135a1d920d1d4c92a1a068c02f87bf21da26fc80e819f014212143b241a384d208cc11d81c7038618a405080250eca068c3338504844300841cb8015068a0efc11484bb010a020c9928ab7049207c4110827304ee0dcc1bd89ab11e60c8c33b896684930e5c1a283bf01062adc0428269062e071c20e82490e320c848d282af11c109262c382690346009412482f0862f08d413b881b0c521cfa15ad1a5064a0c5c85842698e22502a050c5870142496a114c021002a08a425d41a384d21c44012873f034509a6a0591a50a8d08a61a286b081431d54a7f8532802b00340108397002a53240508069155654ac876873920b2) (ReplayFast.packedGroup 6 0x157c01045818b4a074c0068015002e160451e45a583a600345fc41d38abe005c00a81d30b4a1e242d392b50b6e066c5c045b7802e00540e985a50b4e4ad46e788ed1609169e2d2800d0b4e313a2d8c5211861169e2d3819b0abe1e2459245a7955a2d6462445a5801a12e45478581905a15fc502819b080d12e60068a2883a7074c0068015002e16043b0953b059612e22c0c1d3001a00542af857d0b3220fc8028577994a4a3c5fc454b87e630ca289c59b107e1e9c2894533943a20e452c41d3801a005400b876103a614cc37988c90abe18bc41f87a7096e066c2a58525184114ce0e980170ec2005429941d38abe15dc0e986f28aef005c3b0800d002a157c2cd88430f3215dc3c484b7164a4ad405983b316a515de0068015146e28a441c8a8e8a67066c2cd883f0f4e00342af85330aee027497092b5161115de2cd883f0f4e157c29e854ba5c2152695a8b048a8f1e9c4b18aac8a7b2ab43e98c4e8a6700342034513a71a20e44fb450d951e4a3c50e44fd95264a3c516440794522a3c20389f489e32df49478b22897332a49478bfc895b10740a040d7878a035a229d28f17c9083e3298657164d035e107834101ae1aa4a224015802e1d8c00a404d8a4a148463d4015802a12ea01bd5210a95005600a8763002d005620e85130abe15f42cc883d028201348a5855f083a144c2be8599107a050425c8015001a00dc2298b30809b003400b819b095a01320a0cffd2002161c8b1938f028249ea229c55f0afa16642c382cf0a7a2c5a167c57d0b3220f4800858722c6424c9c781418aa222ca01bc55f0a26107425c83bb11524b6c84a86ff0d1200dc3c48b7a806f15f42cc883d200200dc00a80cf0eee4e3a026c55f0a2615f42cc883f0f4e003420e8587002e066c02684f1028213f428686570a65013600680170336032c1e1855f0a2615f42cc883f103e1e9c20e839b077622a496d90950dfe1a242a388310a92117c229887302d61cb49c291df0ee23ccc097813508ce11cc23a801d09060944324837f0e924d6491582cf0099152620e90410a1e063c163454793e64e34513451389722324006841d0b0e12e42af859b0a2628fc6518bfd0a7b195c05985338a6617c2289c4b90a26166c006841d0b0e157c29e8a0b152114f642187830a79122632b80b3091114f65048b7f1652083432b80b30a671a2410545138b3620fc3d3800d0972157c00b819b016a1414065851317fa4b8456045138b36210c3cc841d01de1e7406780d300ea0f9436086111e46114c22e8f1f1c1617aa286caa507e62fc20a0c14113c914164fc8a2d1122188a27ec4fd016202cc55244fda662279205ac7e513f202d451644f194722aec97b8bf684df09bc64444d596624e2463444b98ebe005a256c52119122bac61888ed1b4912a62b08d92893b0e0c1c38c28892f14946b04495845e26ba243c3a3111511561ce888c85db1bfc176421787ca085a0f7c1ef2979108e09b8486882f0e2c4d24413873a19a219bc3d3066d08461df897a80b3084402c43fd8a32216a1b0c3b706c10c4e18994b287f7003423843ef80be45aa1bec24524790dee1e388ca86f3146c3bf437186f60de21b0c12912550d361e688fc84cf160c13340918872024218dc55d11710c5e1998d0c862b158c1c286fa85f70ff41fd877885f304942ae8416802f005c0d242498fee208c2cd82438a4236a20f9c5211b550086416928f0cb614e49224017802e090c3b340178492090c010872d001a329c1d8857d002e0f249c281a70ed607cc0278c7f0b3221243c3948f18b50bc63fb88231122166a124c00d0486008439682490afa005c1e49385034e07cc3b5804f05e21fdc411894b0b310bc61d68221291e302a124c00d0486008462882211b2a1fd43fb87991046166c124889084df36944548dac8043090c1378c6d18f2157c2be859910861e640108bef14660926124801684df090c0108017026e4e1495c876b019e09bc6a28a5f0afa171403e84b71a6109be067826f077627b437f84b7056b1284982426faa72307c3428a6484d3166c41f87a715a5092605989a684870f442c58017026e4cb492d422b873a039a114c3d51a4d08861d68c9a843b028c1f9420d8cae1ae2105c83f25c6210a104cc51184e18bc42487871fda30520a0d38d1431015e0fe917c802f069402b800d002e036c070814104b2013c3b39113034e072e2da86f48283005c02b81410e461dac3b692df296e072c0d34201983618ca0e5c0e101b6033c2c3800d031e15d428881f3081e16d419382010dea521c22080a3008618cc119832b08ba072c37983f88397130453392ec802f050425b816b00ae050420e87230b0e00343b5876d25be52dc0d39117074215d420781350416005c1048465126e07f411a81b3039611d44b98770841715d42c394870882082c3b8898327ad082e352917b0b79005e391876b222e1db40d385750b0e050420e805702d60d3410482070656048420782b7085613742328075010a08ac0d984750ee2156434486a50d5210dc26385bd004a19242e180170146082c379878c84171e7407988e314cd005e37a8105002e082c2098fc6841714f453340179f7a3ed47bd8fc3099e005a104c16b12fd015e0d28141096e015a0f9c575074e05ac2c381fd22260c9c37a87c308e623c202bc0570692)) (q (ReplayFast.packedGroup 6 0xcec5629523009d0fd62be851b0abe164c41f883d1ffa141c3d3839726ce2ef43e98351020a1d441fa86ff06820aa4027832305ba01840e191fa8a0f0e5c2838341151e039c4fa45078a3615f4282c9f51722292a27ec01508e113ee6948dbd13f62dfa228c451107912765fb928f1941125e5bf802119450b3e44a8cfc84932e045b283fd167d08261de8940810b49245a340399706329c6e080218772250200bc5210d2d005600a82090072005c3ae8084802f005c3b58021059e092418b8209002a29d49b184b70242125c4ab8d648073082400a849d010a127401c8208893b0084167800d093a09246c98d0d1b2a15841d589b689730ebc2fb42cf802e00846a04249859e082600b81a4839b01ec19a815e802f00540e680170412021412442098412005e0108b5d002e00340e680210afe36446138d95276a1d7c6c9401780422d7401081cd0dba005c2cd4405963619fc5aa4369952e48c459c42498042365211ecae1246233420e6c761004236540e68209833615f4006802114ea309c9798ae0839b1d840108d9500421d8c2be81cd107a400400686b3002a09fc11e8b5d214e082211ec83d0042005431f8b5c8413343c4a885e5182107362548598813b0cc445740218042005404e8085004200e601c8014810b162c9b1891711021abc0728771025e04d428384fb0a0212ec2398475003a17b40428945053d021620280850c5a11920a2c98112c6289a01cc58b11d61c4c38686a10a4e1d849b1825901ca069c283834909623ccc366847308ea413c422802503660da482d81cd047a00e42d9409d813a008400a84b90412524c27e8383028a1f546948333049230b20a2d493028a13f60068c170666007c34b44b9813a157c10484fd09720e0c6968333185a1fdc41184b7133112e6006820918a10bc619c8cf4841313f42af809d280a0034104414594b60e0c1d5833305e20f6204ec09d0972051401044b9813a12e428285c3160e14e6059855f25e64e3429c87ab0f4e208441f84830b36195c12145c38166157c2be862f25e620fc421881f0f321e0c3138b008a0b12e40d3800d0a0a31422dbc3f31869141600680cb155a18bc4218799107e1e9c0588bbd01e6054494644b9897200342af85050afa166441f87a7271a27d229ec0b30b863c9a08ec58b01ca1094258409d813a00840cd8d5d013a008400a84fd0336157c0068c1d14c615f42cc88430f324d7c08e8a6719fa2edc3b986890a7a0cac07283cd053a4c041b98e01092114f60cd855f0afa16644218799016621043d1858b079a251c07689ef058312dc69a411d94ce157c2be859910861e649af88410f4620fc3ee86e7069232fc1c48d4919fa2edc08682a502c20b04291807503721aac69a409d813a00342af87630239101e4f1923114350276006855f080e15f405a84b7133220fc3d39005013a16dc9478b08880f157c2cc883f0f4e0274416938d16090276203809d0a09101e29e84068bd7258c62744fd80420b3ea49801484d30d14469411d84d254e408e8ad2804306942f584fd059e1d7c31880b300422e02318c00d09fa2c922f5ca0509fb06942bf855f09fa166442187830f3220fc40f82cf002a1d842f58669002a0034167857f0abe166441e9001214e245c60a45eb8ec2157c2bf8599122e17e227ec2cf034a15fc25c882d0ebe2a3a167c2cf0bd618c2167c68510861e0c3cc883f103e13f42af869f0cd200341678b248d3f13f41678b7a8d0b0b3c50246098b0e0d14304849b094e156428088f88c1307a491e860923490b3e16784fd001a005c41f88430f061e6440f855f1ba23144334c0b30c4f195c24180ef0c1b1ae423380cf0d121dc2304c1e90b0e0a6c8708499212d169e067868925b1005e41e8ffd24f61bfc956868920024cec067938f0242005c0a042cf89fa20f42af82cf152106260f492c7064204840c48910859f40047fe82ce802f005c3b844fd8abe189c0d284fd107e40143b1800d0c1914362be8b2510722e0227ec1a50ec613f400a883d200215fc853800d0a1a18241f285a68cb745cc97446099a5e20b460b45a7907e40141e0857f10861e6441e90010c12314c9af8bed03d21a8c14c92d906e6033c8d7831e8a1b005441e90010afe429c41f9005001a0ef431f85a689fb20f4800857f214e1d8c00a883f200a20f4006850d09fa18fe1f28ae88c4f4e742bf86268c63157c313462ba5161bd2313c5990afa2e0a045c0010115188e25b944c8b4f157c2d3928f1a5518563048dd48c2333cc9478c0a8c1b2e049478b248c17148466c4609a51e31422d2c57f0b4917f6918938d181917e641e9001214e349a2d3c5b10b4d17ae2bf939c8bbb0d0401945c38cae2c0a2dbc179271a314a2d3c7471829169629088628b03149444383b28a9b049452c42cfa6764e3c93d92ad019e048437f86890ee20b3c00bd11b0a99005600a8017190506be2b18ae0802f252c00a8017035e29d40cd878916b90b2e165807e835f005436e8015001a16042d2801714ea06bc2d385b715ca1d7c57145b78c3e4b822d3cc290ebe30aa0d7c00d184e06bc3d3900525c201fc56f45a5915236422c0c017002a1d842c08d9514ea1b742be8597107a4004081819b16b9160600b8015001a1d8453a8d95184e2b840e9c57d25e5005600a81d30b4a16040598ca50043) (q (ReplayFast.packedGroup 6 0x18bc42487871106157ca028203181618bc4248787110600541e986bb0abe29c43848cb10ce20e9431788490f0e220c41f87a72906157c00a83d30d7629c437f851b04ce0f741958ac50aea2cfc19b83c9123216cc16980a310e5080e01c8203070e18bc4248787110633ca101c0390abe00541e986bb0a3654f205ac039002a02d452541b98762157c6768cb11152326c9db8c5b181650045d340b58abe15f41c0833907620f5c37d4039807202d46ae40f38166195c35e8261257603ca05ac0b500721daa05bc2a9068638042bc9394816b00e405b80b5002a354460e80b30abe16041604197983a20e46ad40b780721dac05a862f10861e64027801500721aec28d855f034a02dc15581970ece1cb444b84870dc62edc6a4807b06f213e40794197859e22c49bc40b78072013c05b88970dc6005435d862f107e209c2af811f997e35e46a440b7807232fc00a86bb1ab60ff46a440b58072298a027c1a70073013c05a819b016e080c2af8015016a075428d857b1522165442187990072047c3b2826f032e13ec5c1855f0a3615ec2ca883f0fa225049c4835d06a2098c60b4197868e1cb42af851b0af6165441f88270fa20e640b482a9042208fc0cb8b2916fe2da4059865704c206e4a12886705b9065e1df855f0a3615ec2ca883f0fa220f44159001279e2504093835105c6098c61a819717f90b8e09383bf0af6125c6d48197832e0622137c55f0a3615ec2ca883f0fa22f9c58a826f171d080e00a80b503aa2a4401c80b70336080c2af851b0af6165441f87d1181e33c45a0826f89122502101c55f0a3615ec2ca883f0fa231445c18dd10cae02cc1c48ff5128102de05a801503aa00e43b180b6823f4d7c62840b78abe146c2bd8595107e401430a4039802a02d40ea855f1522047c05b803904061d940cd81d50a360e64180834704dd080e00a81d50bba1d941018341073209be286874e8407066c1374039816e005405a81d51522157c2bd851b0b2e21043d181cd1a5a00542ee819b007102de00a80b503aa2a4408f855f0af6146c6e88cf50d2a375439680b6823f157c3b18203023e0b8c0cd851b0abe0c041a3803300710c0658a938917650b8e2bd851b0b2e20fc802839906821774154819b04de070c8c182dd0dc604140bd8379203a1eec6d7426f9736008458a411f840615ec28d859710821e8c0e6811f1a59073609481cc823f17740cd811e84071d8c2bd851b0b2e20fc8028dd519ea0e3439e8649136a02de05b8d2d2712066c5c140b78af6146c2cb883d2002066c5c18039249e033c2ad40b5802a2a4405b80b504062c1c29c8c3f0af60b8c61a4203816a080c57b8ab10af620b4137420384064e342db426f8ec62c22101c7a7107e228c2e540b78abe2a441fd851b0af616544218799107e1e9c05b826f04060e5c5838beb177a0d1c0828994840701ec1018b0684df146c5784203816203ca05bc7650ec6157c54883fb0a3615ec2ca883f0f4e1dd2042c4d906b2287a027c26f0336141c180804f002a0754317883d1ffa49242af8209168e00540ea855f041218bc05b8b3310861e0c3cc851b16f62c94059935f0cae4bb458985a70d71013e28380150602013c0ea862f107a3ff442187990abe0824042872d03aa08240b4857d077e149c122855b06ca033c157872b04d2080c5894527841202dc599450d82f62652283c763009d14160868378880f1c2441743679a4e22f4518404f8336013a124cb17105a2cd2027c55f002a0754104851b0a1a066c0278764816f22a45bd404f802a07542af857d0a36165c41e8ffd249208240278b470bba09141e0883f200a0e640b4855f17022cfc1c6873d0c9240e44da80b70ab60dfc0718366809f157c0ea851b041215f42cb883d1ffa02141cc8b3325b61bfc12483410552013c10f88cd13fa4a443cb424984120922180c01503aa157c10482e783362812137c2e709fa157c2be851b0b2e20f47fe924904de067c2038301159a101c2af857d0a36165c42187990ec62ab49af855f16022a8c4548657157a17c40f480e516410c0628d855f0afa165c979883f060230c2203c55f0afa146c2cb883f13ea1e9c9c68a230603209c3d3851b0abe12fc08583f3260e11ec26c42e789fa157c2be851b0b2e20f47fe924904de0b9c180840688ff14f4557440784de2c142be882d15590fd62a48aac8603157c2be851b0b2e20fc3d380b10fa64bcc2a542e78abe165c41f87a70a66144c20389e305ce28aa137c3f5033e0f0c0b5801504de09141b282f381ca0c049b1426f833e13f4179847f0abe09bc58088a9157909be2be851b0abe164c41f87a701620fcc137447f8afa146c2af8593107a3ff4924847f048a14144f48b91148200cc1a3886a8a0b15f428d85dd0a0911fe54488a914750fd63b282f38ec613f4179857d0a36157c2c9883d1ffa0fd441e8ffd24922b3441e8ffd24921f4c69543f5a492295a179c397033e05ac17982450c260fd433682bd036a07dc45043f588fe1b1c87242f389fa157c0cf83c307ea15f428d8593107e141c1cb83c307ca15f428d859310821e8c4218799107e40145828abd25b61bfc29385c3014603cc03a807d05e620fc25b893e8b8716cc324873d0e6e0e3437189cf158916ce13c827706e6091c0e285790645149e551807b0812033c8ef812102be) (ReplayFast.packedGroup 6 0x2c020a2c7610abe0fec28d857b0b2a20fc8028b01160a4efc56240b580361d842af803907f6146c2bd859510861e6441f87a7007600540588bbd020a051404294b701de1e74067807b222e06541cb8347038602d2042c397010905162af83fb0a3615ec2ca883f0f4e04544b18cf2810b03641a091e880b30e5c06c8341234500ee01c81a500361d7c01d4055802a194201dc0850abe00540d4851b0af6165441f9005103e20f4415803b0036163402a84f1041e016412486af11021bfc0a2857b105a2c9202cc20f0b1a157c28d857b0b2a210c3c1883f103e20f441583c50d721a243ad86ff00b2051659380b30906082c29f841109cd016695a8b2480ab157c28d857b0b2a20fc80287d1107a40049e7894106ba0d4402a83e500b2098c53b8c4e80b3210c3cc883f200a20f480085f9013631249af845280ab12741318a7717f500ee00d875f028a18840a2801b033e1d840d08b810036067c00a8761028a06842af83fb0a3615ec2ca88430f0620fc8028b7b0ca61cdc37180e7027e1b8c073858d078a17c435e86890c2e1d6c1f2852f27de00ec33e92b700aa3d9c7cb80591f5906862af83fb0a3615ec2ca883f200a20f480093cf12820d44652855f14ee1cec26a815f8dc6039a0a2c19f02d20e5c00d83c50e5e00540a2824500521abc4268880828b1d840a28b810abe0fec28d857b0b2a20fc8028b7b277e19e20a2c55f07f6146c2bd8595107a40049e7894106a2329453b8c9e8073298c01c801b02be1d7c0cd801b0452146c2bd87610abe165c41f90050f4e144c4f18145145505be149816e82bf006c01c82290ebe157c28d857b0b2e20fc80286c500361d842af851b0af6165c41f900512820d441bb873d151d026e1e28816809f17f49188707266d00e601c804f0136298a05ad4f70465026e00d80150136066c2af8a830a3615ec2cb883d200202d41278033068e271205ac0211409026e00d819f2832006c3af801500361d840cf855f1506146c2bd859710821e8c41f9005150602d409494b70b220f141ce815f068e070c04d90db046a240ca43867d0c7a05be29793d682bf16441e2816f066a05740af810500ea0f947ca9487040105be50a8a111302278205ac9e914b2260452a40858ec2006a027ca630072006c0278229010a1d7c0cd851b0abe1d840b7855f0af6146c2cb883f200a02d450093bf140d02d628d857b0abe25049c4835114ee2962042c01b2832067a027c015009e2a0c2af819b016900e600d872f010a0aa401c85dd202624540b481a0807300e453141cfa00a1e9c3d840d983861cbc1ce8647048e0f2c154816b28e207440e7831d0af24f5c1b691168073021400d82290ec200e407386e303361d7c2af851b0af6165c41f900501b2280c92c8a0681cf0f2c397839d055205a41bf824728e20d04a7c83e70f82087c03690868073006c04282290ebe0d044fa855f0a3615ec2cb883f104e1e9c41e839d01ce00e453f40d98af6157c4a0802106a228f453b8a38810b006c2af801501b20214531872f0ab62a0c067857b0a36165c41e9001249e0b9a027c01b002a013c54140d9810a298c2af819b002a2a0c05aca05013f008451d40858036157c00a8a830af6146c2cb883f0f4e013c4f592311485013e3af855f0af6146c2cb883f200a1e9c02789e7149a26043b08a48809f49b44fa403982c612fc93583f30216021200dc01500720f4c04f86bb26fe21243c380b5007200541e986bb26fe21243c393b7009e05a404f8267078e07ec154839f034a0f741958c1317d602dc1bd8e010036036412584f30e35099e1338039002a0f4c35d937f10921e1c04f8c510442329a133c039002a027c13383d30d764dfc4248787016b02d41ee4267807200541e986bb26fe21243c393b70a36157c133804f02d2027c13782c10e46404a160c2c127ea0aac5d442c196820aae19c869684df013c1d18039002a0f4c35d937f10921e1c9db883f104e157c04f81fb292a09bc8428beb090e06e43968dae84df2e6c0dc8c8c83f700e404f82f103f5098626c85fb0da20bea0fdc039002a21a20dcc2a90686070c16e8867230504b648380df06f902d61998d2c813f00e41e9855f002a02d435d8a71280a1c2402781b9182a005401c80b5009e06e431788490f0e4edc1e986bb0abe29c437f9405013e09bc5fc409f8c5e21243c393b7107a20ac2af90730d1229c437f940504ce42141ee832b03f61cb4154839f164a2e2c61891f30c8e38042c78121025a15e404f832704c107ee1548b27171a47cc700858f186604840968579064e15a423a9294837318bc4248787276e157c839868907a61aec538870904ce0b040fd81b90e5a31ac5a38bb1079a241c824945901bd06e642487870afa34ac6358b47055606e20fdc62f10921e1c2af83d30d7629c438488a9210a349c1ee832b1a5619c40fd8bb0858318bc4248787276e0f4c35d855f04ce0b04167872d05a705a48098b33090e2e62167c3d30ecd0b0631788490f0e20f43eb83d30abe29c437f83b10eb20d541ee832b034a0a1615494f9073e0f248f99087025a04cc0ef822f050a191c0678557092909be1bd8b8a8453005454141b9870e29dc11440b580720f4c2af80150c5e1aec538907310921c243448787110602d40dc4261a52a15a2101c0a308f618aa05ac039016a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8417480f681a3545c00a800b01a206a2011c02300163652065c51b0afa0edc384811f0a624de202ac2ab19a1008e02a80230ed5015602a819b002a002c0658d830a3615f40a885310ac6047c56441518016006c41e8ffd24923432065c0cb00aa008c0cd800b035e002c6c8801b107a20fc7fe87a7117a03440a88a751af6309c9c88ae082a3002c2ee8c82819700540058055033615f456d8d770a422a0c1fd92f718450156005801500aa032c005851b0afa0544298855d032a047c5a14195825634120a8c209003611445a140cb8afa2d5c68390a7200220f4463405580aa032c28d885125de2342065c00b02a101560cb8023001601540ca8ad90196082400d883d107e3ff43d388bd06d22cac2ee8404832b2d6c56f8563041105461048b5c8047252c011411fa49204a420340238016365408f8023074e002c0a881950332146c00d860f107e212437f8709104e1e1c6868d7b276e2f241bd81b91906070e1108c268333065c08f419582a2002c00a8d83003621243c3888319a10546005801503aa054410487631695008e0058d95032a002c00a8022832f00540ea40239b06146c0118d92832b002c6ca811f001600540ea820916ba05460cd8d40823f2b640058ae1002a002c08f8d83003620fc3d38145a8aa35ea08fcad9001613f408f87631a81047e0688d4115c2006c41f883d1ffa365492480f7872a364c16b8d0c81a3006c41f87a70479032e5728209152d02de090812903320f2469740b3824e0ef4a7e404f8af2256a00dc57b1175002e0658195009e006c059875d0abe005400583d30d76146c2bd859710921e1c41e882b01a203dc9b1888101ca048437f9019016e19ac37a884f053d02de3ae83a70e5e02dc6d240f7828a327a068c0cb032a006c059804f074e157c00a800b07a61aec28d857b0b2e21243c3883f104e1cbc13f83ad0442523c7f683db181630541ac83570c8e103c2948c311f6e12fc8f6820308f23c8c8f78fc88197006c0ca9419009e02cc3ae855f002a002c1e986bb0a3615ec2cb88490f0e0f440c2858d0e5e032c068811e819715d42af83d30d76146c2bd859710921e1c41f8827075a4edca4783dd1fda0f6c195835506b20d4c1ab80cb14ae1b9c5d88d11097e47b4233820306ea1e748c186e31b89032e19583a70aea157c28d857b0b2e20f43eb80cb032e03dc24380090c8e0aa4142820506e20c7a07bc55f0a3615ec2cb88430f0619343cc883f104e20f4415894319b212fc8f68469040603bc3ce80d3029605446e284eb01ee09842b441979426121c52540b380160f4c3b680b300160f4c00d855f002a1aec28d857b0b2e21243c3883f200a096410c86108167002c1e9801b032a157c00a804f0d76146c2bd859710921e1ca0c81850e5e02cc0688930832b525400540b7a76e0f7419c81950faa2e2c05b8c0a832b284c52580b78c8e092c05b414597f21f5451d411f8fc61a5a068d3b70d2e0b4c19c8c5a81972f8c2438cec817b0d0c63840b595f216d2059c0b3210a3fb469540b3875a523c9db80b308aa421467940b3a10a2fa2027d49f001500ee00a81a880730eb4a47400b8016006c01d80390abe005402786bb233615ec2cd883d107e20ac40f80bd0eba02d49b1888102421bfc275925f0a7e306405984830cae351a05ac0150036002c02786bb233602f43ae80cb0d1202d2065c015003600e401d800b009e1aec8cd80bd0eba166c41f881f107a20ac2bd855f27ae1bfc06580b30b024bb43ce80cf00f201dc88b812124be13ac29f84c50906120432b8659080625a463987fd01a21dba065c01b00764f5c37f80150072002c02781a70d76466c05e859b107e209c41e882b0af616442af840f0a5230647db8e6d1cd612fc27391ed0822080c23c820a817b15ec0cb404f8076066c00d875f0abe006c01c803b001613f428d857b0b2a20fc3b08015009e0e5405e80e526c622041f287ad053e0dcc8459420817b00e400d8761001613f42bd855f0a36165441f80cb0d0602f4979853c817b40143d385770bd60fd205acd57183a195c2f8404f8d06032c80287a70abe013c23f882d0a8d002e0a283a5016a157c01c83fb0a3615ec2ca801b00760f440b580150eba002c05e8575032a1aa43528755023e10dc00485bd0e7e132c381832706d653d413685291f81047e34488430f0620fc413811e832b0fec28d855f0af6165441e882b27ae1bfc67e812924be352205ec0b5034d002e00d803b028a02d42af803907f6146c2bd8595107e209c1e88015034e14a40058575094e4cb412a80bd03fa3f0208fcd57023e1b8c0bfc8e70d71002e2c883d102d61cbc9eb85410e2a16b448e86e3023e0aa4378878e8013002c00480bd0395051605a80390076006c00a876d0abe0fec28d857b0b2a20f43f083d1034e0e8c37582590a3e1bfc0bf8c75028a0fea0bfc25907f6146c18182d10a521a1c25b817f00fa3c2c4628dc6828b33f465f812905a902d600d875f003600eca0c803b0336006c3b080390076005405a8145032a2c04582855f07f6146c2bd859510821e8c4218783107e401441e87e10ca629dc39b86b906a20d4c371868927ae1bfc29793ef0cfa2b3409481cd05fa2a8c19586b4834301d41a39276832b1d842af83fb0a3615ec2ca883f200a016404286e3020a0de457687370ca6) (ReplayFast.packedGroup 6 0x1e9c80288410f46070c0e98e0710821e8c4218783107e209c3d3883d10561f5c2bd856302c607744ed8daf097e042c1f9926b06f2136401880a506aa0d441ac91ed04520a2c06780e9016d08a62e884bf0d1a1a2c3f4879f10ba1ff442985a30cbe100436886bd09ce1864a2d41dd9c0e20fc3d38171272e08bc0ee8d4b068e08aa0e9cd59151a31346e9839302f2236c39d873d0146041437186490c9e4df469481cd17cd070e11492f900fe2a3204ac46d0b1e11dc2b1816302d61ca42be83bb0386074c39a872d0ae20f5c2ac86d325b6165c25e86910d1e20fc8f687a7104e08f43808da502160fcc96a84d9012a174422487ea847b0fec61c41d3877615f42b181a90a361b4c2cb868f107e1e9c6e793971b49070e1dd857d0ac60f5c11e41b98b1e05ac006846d03721cb42b88559097a070c62888c903a62a0430f867e83a7187c97c41c3801a11dc2b181630e5215f41dd81d3048e148436992db0b2e47b434886930d1e20fc51389250f4e209c08583f309b6136405286d10ba220ca0dcc00d02e206e40e182490d6e30d2124c171001a06e40e18249151a2a0403f902b0cfd09269dc8dd08387070c34c8dae837300342b1857d0372074c1ff8247915230ba0e9c3bb0afa158c0e9823d8b2e4bdc369883f0d1e1e9c33f8a7a83a7074c0edc4b324c506e6006856303b622a40dc8c4a83b70eec545880303b506e62b192f911521e9c41f81b8845f0e4c2b18e07107e401439d86e30f4e236c08288410f463bec6a58a8117a6193c0e68d14845315ec549851b25ed082e2be83fe839f40ac03f41b18362316c0d881cf147508062ae8a34839f06c40e7820b17f20f4c1148abd00162dcc10084b50a520f5c3b584b318fa371c455422987a6158c3be92f91fe2215465387a707560cac41f8c6b0ace166c35d85171911080e2ae8c8a8363080c0d8822884430d247d441b1875a002c0d88ac5113a302c64d87f7104608820d8ca4b0ac60e147f98759181606c43fb422984060eb411483fb214633ca114c20307a61bf43ac87f710461fc4802861119a208860d784b3198d08166058cf327762b12101c203039e527c10283d3075a083c10c86bb0af629e4514831b14f908662c78511002a12cc3798b7308da14b419393850ed652dc77584370d5206da107c4b50015002600483a10e5a05ac33d90230186504445f876b0dde1bc496f811108260b6416d84870b221e3c13d94b7290e19bc11742038406073c105d49f040b22740054203839e002ca4f85750b1e0f4c5b9846d04021aec2bd837507ae14a41d682030aba30c49868220840742742cb838310921e1c7f68697276e30541958b8b24e612cc04488ab1841080625a8b730a2212cc193944d0a5a4b7c3b584911b8e02e47e041fb8ac6157457541dd986a4eec57741d1989e4be458241cf87a6215a0e1cb0918a64be454940b7816e056a0dcc1af0afa16fc2598d688363208c00d83fa835f14942cd4199a8ba48fa0cbc3f903623d1c0a68eca832b246c37b416fa88623020a8c3410552550431993410c0623320a2c127281904b61bf82910651047e1d38575252e0772089c373055a0b7a083c741275d03de3a6863681df08fc14391a481a3180402240ab863a1d6a027c50b0a1e131c86f922e807702c4077859d0229002e003803b0016005435d851b009e02ac6a0404f99f20c5c0894007832a00ec00580150352146c0038d0d009e350c055c3330d2d013e005803b002a06a40038d0d0ac2006c424878707aa3502003c0d10336002c6c9800b15c2002c011803b009e00540d480072a2e006c41f900511361b8c99b86490f4e236c0828179014602ac9be83de8157146ca8b801b10821e8c53a81cd1791001ea8b801b107e40143d3851b0af60adc68789511592294439381631df64bdc0bc88db266e226c60880a3014a02ac08281070c921734371903926fa318c5d6807b0b8a034c003877b0ec221d468586ed0c96130c23591ec81a3005406881a880ab1ba40b78250809f03dc00a804f03aa008c005875f00a9044e34b8cf881ef002c49a40d18076002c28d8b5d1a1a12a49c4404f8076002c00a804f032a0342027c6e71b06146c2bd8d0d1a820eac18a8ae08077008c01d859101ee05a41e5872f0016005408f812d073e0aa432386bb028a1d749bf88490f0e35040a88663122a4524125891d0d02178c17281130222013a0a8c151190611540e14151a76e2f220a2c12d023e24e4011412d823e002c00a86bb00ab146c02a8d40805305a401482af0259047e01d819b01ed00ee01d8023001600545ae86dd1b06047c4a581270afe165c4a0883d075e20ac69d94312031047e0a89001107a252c00d403b80461d7c0058b5d023e002c01180f700764dfc41e900127020ee492780cf107e40143978144823f047c12c802282a31d2ca819380823f06940ca80150016008c07b811f0eda06a4254801b107e401441e90010e5e2d74010924f019e051204dc345013505166c98d91190601fc2ad8c26823f002c00a8151028a047c2b08b5f281210a4669411f803620f4800811e828b361469e8ccd09ae35da07bc0230016005407b8ae11b06228c41f87a7028a1d7c6a041958ebe008a0a8c7610045036615480d9073a073a07bc0f7034d047e6a0874b16b903dea8b800b002a06a400d883f01a2)) (q (ReplayFast.packedGroup 6 0x20f42cd41a1802a05e6259944c82c70054396819f0ae64c9405b800d077215fc50594fd25ce165c090883d014a3ff403192af151102de0068015033e02dc3af8015001a15fc0b18561096651345058597107e40140bb807f151105de9c48a1c82c70054259944d02c615740c88d1306b635b20b1c3b914161534a7e413380b202cc004813302bf12d400a4133801a2c940998b8116f6452c165413396ca15748a5813303462dea099c75f17050446292890881db158c2ae8a9881b315842ae8da681af158c2ae8ab48167316c004805901662ccc3b18ca50afe035c63582a90682036441e85bf191103661df923f0ec2329a06bc56112b24e22059c00b033e02cc5998c9f194a15fc9da85610b322fe441e883f07f650448008827041232240828b45194e4b540af8c6a816f05a41ca83c5055202dc1a0857316e61c3c38b89ad0272035c35286a900b612cc2638089004a55049de40b98ac2080a059cb330afe28ec0598abd25e62fe4006875f01d902ce44e8b330ebe329c1de81690ae21cb44ac8c890aba4e2405994fd25ce31ac0ea8121014b033c1ca83bf0552084410f863b016e1c442818c9721e6190c0df4059834a0026004805918b502565608abb154a25ac55f40598012029402c80b9004602e404a811101b2066c076c3fb02220e542cd883f104e329c55e80cb0ac631ac154834124ba329481186e31ffe322206cc0d901d9044628d8c9081db025450c8a8303362794451883f0f4e19fc51a40d98336166c41f87a7157a4be45fc4095833600344ac80d9147e28644f2931b0afa0e3c2cb883f0f4e025206cc959001a0364099857d194d03660cd8abc81731d7c0b181a90a36066c05c81110ac2006c41f88410f4e40143d18abd1df603640bc88db266e226c05181050c921b8c9be80ec82231d7c65240b9947606a428d857b194a02e477d811082c700340cd8959147632942cd883f0f4e02e497c86b717e102e655d82cb154902960528761017103b651a8c65039a2e5205cc0a5001206c412c8c54814b00240d88059014a317c2be876318ba066c55983ff18ad02960118763194a15843b180b90352066c00d883f02c619cc55e8efb0d360d0451d80ed0149058e28d857b157a28ec099d2f717f102e63b1819b194a00344ac8abd0172329c2be83ff02234bdc5f840ed8196319205cca35041628fa04ad26b1469016600481b118e901563848cb08013016400481b1012a015405c875f19e60fec2bd8ac507fe336202cc059001202540d3875f01da302c679860b059633b2076c09500b250b205cc009036232fa04ac009036202e4525817701da05dc1fd8cf5197e1acc28d876319e6025456240db896a008a05cc0090172036c076ccf519da22a42b18ac481b7066c3b580b9801206c402c80b90ec632fa05cca4b19ea182c2be80850ac2165c41f87a70409021656392f71819016600481b100ab066c65f4031846a24cca73400980aa00c4004819b00b21d7c54783fb14fa3bec4fa40598012015401880b901b6021402c81050dc61d7c1fd83791b55036e06d83fb296e228c42087a30ebe146c6958dab02520734085815b03422fa206dc19b0ebe2c1205cc561006201541fd851b0af6165c41f87a7200a02e406c8efb02f2236c44d933701460414371864926fa15ec2b0851b0b2e21043d18d11039a2f3a05cc05507f615ec2b0851b0b2e20fc41380310012066c05c808500b2041437192d515d502e61fd819b001a52dc1f2857b0ac2146c2cb883d1056002c29483e91f262b34575812905de406202ac031001201540cd875f151e096451480ed13e90156004803103361d7c02a81f301b501560cd825900aa16c42908da527722baa02ac19b04b2015430f80b881db0e3c53e8a89039e49aa06dc61f03a102e697c93971861015655682cb1601002601881b100aa003412c81a7001616441e8872f02d611b400485732822147c2ac81112389015600581a7017201541cf8b730d76146c12c859107a21db407680cf01b603840c782ff01464bb425984a10916371c0e48b9314b903b6294859108da05ac39785730ab21aec28d911702660404223818314c63f0425991aa80ab1644236816b0e5e15cc2ac8b73073e0f4407680db01c20152076c59107a205ac88b93e50202529479b86a504a21c0c26640b984b216441e8872f02d6005428884b314ce2dcc236857306d614b46e383270366156428080b90a3e3f0410c40958776158c9bc86d30e021c143488094806300c40ba80ed02c605d40bb876303f622a45804177833605d6399800a82c7083c3b240ed83362c1a05bc55708dd029628d81dc806300c401140958afa158c2cb883f0f4e4bdc4b1857d0ac6165c41f90050da61ca40b1839300961cec0d6865c806306c425a81b90b1e11dc04a83d7016e11c40dc83d70ac6381c41f87a700620e3c97c817702162a02018c1b907ae381c41f87a70e5a163c0b580ed006236a40528c4c81db1cb45168a81014b08741f540319c0e210c3cc883f0f4e163c236816b0ae21cb42ac84bd08ee158c018876b07d6408c1e185290146405c0ba80ed1ec900c670388430f0620fc41387a7107a20ac2bd87350ac6058c61a892f02160fcc935837909b200c405283590dc647b455482290be902de0d48e07107e1e9c05b899d152502de2b18e07107e) (q (ReplayFast.packedGroup 6 0x26ea069c245072e0f1439788d511021abc450890b0bb2241499294c480431d7c3b080210012066c069802b03420fec575802b24da1ebc4478da5106a16c43a941a180420024069802b033623fc57540d38042066c0048b0524da1e9c41f803383e6166a010c03301660084679856114961e2459f409f80ee034c2044033806600340d481a107fa027c5b2830f1911027e00681a9140a158404f41a1801a06a428d8a8f0b3620f48008b81113e3292019c7610066068c0d8802b034225745b241b1805629f20d1c02b1b4900ce5478b81194a00cc3c441a1964a0c3c5fc4193907a40045a28d26827b018409e41779f463e8421e8ee482df1ca43938dd482c719d433285ec82bf19044aa4029874600a20adc3d702dd0476356811c82a35134968413382d6254a010c2b70041044e4bc8118821f1574474410782d62592081c95f023503f61b788f281cf28149798a9c81bb06ec7be40bd871602f2066ccdb276a335a062c2bb05720de205ec55d021e15fc0af8596816f11b40fa40b58ac60d7a041d2491fee0cb2039c5df03e901c6660822708c901ae246832f053900565a48b8524922dc2008c015034a004415b862100410046008800a809f146c36b4011896a0042019c55d1b5500460058033002a0adc01081a5033e4c941f283950ebe2dcc027806b079e0aa421891d103d20dec05e824b0022211a035c015033e15cc01981a507ca1d7c1ca9325056e0084035858d08da2204052884b06ea03f4423406b802a067c5b98573264a00cc39782b70042162423686af01061b6c79b404f802a067c5b981a5072a0f949928033056e008402782a923a20764125879b0169013e00a819f16e615cc0d283e5264a00cc39782b70042163423686af0db63cdc04180dd01c604fc1ba8102806700540d287650ae2013c4a7803306820aa4236801507ae14a415b802107820e540cf932516e60844125806b03d20dec05e812100e2033ca2482930f821d048618fbb16f6088c062951a80e30adc01081e907820dec99282a9072a452414d90f1232a16a425185ba80d72dcc2b881070c8a0b24378840c806700540cf8b7307ca4c943b2894f056e00841e08033016e005402783d7027e1c7c2388033033e2dcc1f28765129e0adc01083c1072a01cc06e80e3019a16d43e08725049a0a4c16e807100d602248d6841e80d714a41eb813f0e3e03fc11d806b022d01ce5b98015056e008469f829b052e1ab4353837300e21f04170810500e601d42cd88410f464d3c0ad407380e6108453540338eca15c402784710e3e005409f83d70a520adc01083c1072a067c1f28b730066039c8bb811680670374071803281cf0a6c14b86ad0d4e0dcc0a840b783d607b405b8d3f019a1f041268070809f0adc0108015009e067c2b98b73010612cc00140b787820e54555829503da1c0c47280b6818b15746d440838b0e11b44d0404f8eca0adc0108113264a013c062858701cd013e15b8021002a044c0cf8d3f16e60d1c09987c1115a07ac14d816309260194041852d0b0e013a0b1c4b314d504ce3b282b700421bc4377813324960a6c0f6854e82671d9437882b700421bbc24641138eca0adc01083c1072a04cc49d867502260f949d741338eca253c15b802107820e5400a86f10dde04cc1548341033e4c9469f82c90b3e072c09c855482670f943b286ef0de20adc01083c1002a067c5b9816302661234925829b03f2153a0b1c7650de2005415b80210782067c5b98741184a0dcc164840c82bf198441f4151820e16f2099c63906e6092c081c2c905fd005600584b5002903365b986e8818b0d0c87040a98c5218b40124015802a002a031c575202e2472019c1cb0e4a0b2200ac2b70042005478a876a802b0adc0109363031e0adc010936301520adc010801509ba00cc1a3839505524b4c0f4923d0536092c8e085648067005426e82b7004202a41a3819b00660e541e6891b27ca033406280631e2a0b8489282dd28ea1d9207fc1ed0c5208ea054c3e5056e00849b1801509ba0f5c2cd883f104e0adc010803309ba0f5c2948395079a066c05482a902a2304c12e865b03261e541b18fc1141e2784371931b1ffd02a648d825d00c70dcc07f4015802a02a4031815f015313f423880a9056e008478a876481530adc010858b079a05ac054900901cf15c4396846d20ee325c2ac86ad0d4e131c05bc9970cea0092054c2b701ca008203fc7690a15005615b80210d7600540d383cd0a222dcc06f8d3f092101665d58ed4807b01fc5b34021807a0164059800900410296397858d230d01fe5b1807f1639008605280210aba158405487631b5502a61dc93810f722264010855d0ac236ac3af8da529a236b2052c00b096a029428d8b650aba2dec0d18b82814b002c1ca80a50ac2006c41f8827200a02dc05482a9068249745928a9d2822039c08286e325aa2d92054c4dd0a5204fc2b0801b107a20ac5b2851b0af64d3c80c80a90ad102de03f8b7a814b1d7c5c040638ec606a201ec0090ca204cc02c80b30012057c0b180b7007a018c3c485610aba0364a838dae80c7076c00a403d82c600f40818190807b02dc0cf8163002a15cc992800d077215fc50592e70b2e53f441e812109663ff4001803d014a05dc031824107220bdc1b341638342058c2ae8a7d020715fc9778102835b) (ReplayFast.packedGroup 6 0x400425681412676000c21384ed019e064a019c6f3003600840038023001202e4015838d14f6012c324865505d600ca05cc01b03360084008800700462a3c53e8a050aba0ef4039c209045a424c45294fd00e6075204fc58b079a0e9c396857302d211b42599363023a1f0c2ac8445026a06dc9158447098e51e42ef859e8043001c06d80210172027c003819b170615fc00380c90b7e36b2064c007107a400446f8d2c813f001c3b2819b000e027c5c140c588c614b204fc57f0022002400380230316047c464859b107a400404f8dad021e2faa05ed13d013902e60038d5c80d70f1c1d18169048a1cc4a0880c304e626fc000804702da01aa039c0cf0dfe1a24090807281670f5c29480dc814f09a41a281e904660604730409f8ec60f041a281e9046608d40c4844108c240ba045c34521c101361d181690099006612283c70e6206d400c404d90f21a8c00cc245078e1cc481881f701160af413a4009800e008c25a809f0afa029c00c804d0012035c2cc883f0f4e49b400c8abc814f013404ac19b0129027e07a8019813e188c00d809f0ec601340cd950b003215f40048597107e1e9c9368763160a00ac575409f809a006c0cd8019013e07ec7f4409f809a006c0cd8019001220f441f8ffd0f4e22f49368b008037001c0ba4019809a002400c802b000e36b200cc019009a00240cd801b007320fc069401b800e0adc5394019834e083c010804d0012001c00c8d5f1b5e0ce400b40198e5a001c0118573009a00240b5858f08da22742ac84bd00321aec259800717ea0134004859b1086210442487990f461e1c01c8d4b1a72043429185af0662033c9c28cfe8033001c28d80190aba0aac6a540198a36001c00d883f1086210442487d1104e1e0c3d187870072352c6ac8c1f021a0de426c824107121b8c372809f123a1924053825f0d720314345868d02ba048c00c4095800e1daa026c20f009a2dec005804d012a2ccc45e88991046166c2598110812b01340038b82809b004409680d9017a002c0a283fb02c606a42bf80070172166441f87a702ee02542bf80b3077a02e40648191073215cc0b48599107a425434488a5019e11b42c384ad02824b2c001804d09da064e3e18447030645d47e04191816631dc0158c6e82ef49b405941638016051409680d902ee157406b8c8502c625642cd416388da1cb42b88169107a40047fe814126764ab4281868902c505de1de857f0b3227b44529095107a1bfc344819f02c740049c78121019e0754039c1690ae21cb4236858709660a8496585590f8611140db844700e651e20a2c5ab025b036407ac007194d036605e80d92a0e03d42ae8da481eb1e2405e40d9817a227c800883d01a7166c00388c8817b002c069820101b22a0c51a858708da001c51f83bd016615fc0158521021a16fc05e8a3d0da64de497394fd107e279439685710d121bfc0678121104e05a41508559036e12f496640d98402001c1048a3e81a7002c2bf802101a6292493c8899104612cc0d78a4481a7008400580d301b206444548a8b005629ea06cc3fb150603d451383890482036423685710e5a1ca41dc857f02ca29ec29085bf017a218c96d861b25ce53f4884883d13e6349c37f8689019e0a0c0908a61095a05040b482a1077e29b422284ed00ae01140cc8177068a07ba07ac57f24f2226441184b324c6166a069c02101a6082406cc55d14f5034e347814481372a4c0158a8080432a44003c0070042026c00440a5949a4ed450d409b9e2a002a019c02b1445001e00381a700660ce400581790d2d00ce0038a63001600cc3ae8d5701b230741c482b714ce35242cd810d107e210c42087dd0f061e8c0d280a518ea026c67e86e7054a027416281290dc6353c48e81630381026e2c88007021a002c019875d1aae166c42087a312fa2edc4218783074e034c48e86e30a0a026c6a740d38c9219d433286b90d121702052c0070066298c3ae8d5701b23074533859b108606946a48783107e209c3e88241013e04342ae8389001600cc0b48571056e001c05284bd09b2136c37186e5123a192405386b904be1a24346868b05764f5c00c80d301ea471206cc007001600cc1fd90230dc614146a440d3896614b4211822081370e242cd88430f0620fc3ee83d102d61cbc09b93850e2e26b409692c7019e1a24151832b25da1ae412d82c2806700cc010800b1e2a00ac04d800b191242143fb8823035e12cc6b540338016034c5c080d9000e356c1c08339075a0f643fb88230065036678a8ca481a7001c6ad83810afe10a425c8dbf042634aa04dc0071a9100860d28007800e0084a0c802101a6001e003875f0022026c06c81931816257459f419381361d840088cec81b30044679409b8136001e0108f15000d026e3af809b0042034e06980068137036404d802b16ca2574618409b813606a45c081931a5616946d54193922e008204dc0d9032600842bd851b0b3620f442090010f46068c9da8b25024e237c4098c1501362e2a0d1c1930a36166c42087a3107a40045c0851b0af6008409388df102634ac04d8be883270364502857f151e4ed451440d980421d8454480d903522dec2bf8881122e1bfc2278d2681b31d840c980d90035064e3b08b7b024e146c2bd8021107a21040c990010f46026c4098be2834309141cb9039264a)))) (q (q (ReplayFast.packedGroup 6 0x3dac0a98f48806b081c005819b0072031c19d81a303fa4b7401a81ad023e00841f293a4835b134c1f28fd30045068e03d80c706760f94774403583fa00d20ced50700a90666152810927ed064e00a83390323032c0c6c00b00e5062e09380b28007000c146408d800602320c4c003086905e6001892282ef000ca5d4175800652120b1c0031881051600181fe8287000c597414180063722099c00315f904b60018d8a8247000c633411d800632ba088c0031a01043e0018cfa8203000c69040f58006348a076c0031a49039e0018da081cb000c6d140df8006353206ec0031b69036e0018b3a81b3000c5a640d780062dd2069c00319a903360018cba8197000c67340c9800633a2063c00319d502f60018c428173000c5d240b580062e5a059c003161d02b60018bae814f000c5ef40a580062b4204fc003158502760018afa8137000c5f0409780062f3204ac003154102160018bdc80e7000c542405580063262027c0031b85012e0018b76807b000c6aa403980062de2019c0031b9900ae0018dca8047000c64e40218006311a00fc0031ac500660018d708027004ca008023003e0df41d1802a80270df404b801302d20e8c019802112920062019d43b0ec9004e1be801300570e5c072819c80471a8ca00401386fa025c1228013004209d402180c6804319b49928018802750041be81e9048a025c00993fd21aa4bf41f881c52372175c11b401f848a515c812401b80062e2460340158006354a008c00329310036001893c8017000c0a1400980060632003c0030eba3552001c011000e036c0058009002a15f400187350ac200cc0068521003603340108c02801b00cc0018561002a15f4005800d0b2e20fc3d388db003e00ac3c592f707fe300a00fc033000600542be800b07fe006a001c0150afa002c01980030a42291c9798c030a360fea00dc0b51971000e0198015001a006c0cf816b000e008c2b1857d0b2e20f4415800b001a00240729363003e0fec01c94930966000c02584ff002e15c401e404b800e008c2b1857d0b2e20fc3d3800b192e1a24369877306a249ac656403995064bdc602401f800e008c2be800b001a002426e80cb003e00e401ec085149900e626e93630242163c072846d02d60f0439685710736156425e8101099a0f9427584e9238a1b7c02a841106fe0c8414882c6803f03940b582f309a604cc00f8cb28067002c0068ac4804320142cc400b8042002a015c00907f60e5c1f68e06803f09141cb861303ee095c4da802b033d002e00f857d17220034005801f15d60034019401f80161d4c00f4033910a2c12015c16b078e09141cb903906fe030405d82af01be139400e401f801a001c577802b1611002e00a800b07020ce498681e4801700542be800b003e00cc5c883fb0e5215c4396800d001200e429a855d13222b9c5658aa707820e6c1db82a50712166c41e90010fce447411f80ed13be05ac00b4039801a00542be8b9115d600542be801f172215f42cb88410f460034004819f017a2b32019c8ff001a166c41e8ffd24922b3200fc0150afa00345c8949f003e0054006803313224c6c2cd883d10823ff43d180388067007c00a857d0b2e20f44208ffd0f4600cc00d8039801a2bac1fd857d001a0024086897d08e22ab4551911104d204dc0734033801a20fc3d3894c803f23fc00681fb001a046400a84dd001a14a4575857d0b2e20fc41384bf021a141426c86e307ee085200ac0150f4e00e200ac00d000e2622006c007004612d404a820f292a005400680110012007c019803d001200440068015006615f40038023167a4ed458c83fb019601ac59b403d8afa1584006801104120fec0ea803d009e335c29085bf009620f2027c57d0ac20034008895d0b32300c41e8521009500f665e895d17fd00ce0038023168233c466e895d05f2303c0358cb4803f00542b08735001a00440038a37149e2804524820907f6029200bc46d22ad005600b8015003e069400680110c16003400880b9167d007e0ea851b0b360044006883d2002234459f4017802a00340088007004628045238a4d077a15742908072802b0034008800719e900360038023096a00cc00a83810672001c011857302d2002400b857d11061fe43f887f70d12401441185bf003e0034027803d26c603942598c97000641da027c015003e0044003802300120274a4a401f802e005444187f710464dfc0ea4017802a001c027800d002e026c00382ab0a42090c00f80ad1b5d005e0278015067200cc00b8009000e008c008809c802f001c00b8b68813b524c04f404f802a0ce4003804f0d2d00ce2f08015841e005439a80070ec9005600a8021800e05e401140158036066c01980c9002a029c5c08b65000e008c2368587000e008c2b981690e5a156425e859b10821e8c41f8827107a3ff400d80210afa00242ae810d09b602cc5a386e3076e02740db875107ca07b417640a78066005406480070eca1cb400380230ae605a42cd883d1ffa006c010857d0012029c5b280b3821e2c4a053c60904d1005601081d5121e03245a380c90012001c011859b107a3ff400a8b25003600840038011014e047c3b240a78b3620f47fe857d001202cc0538b12802b001c0c5806b00290326019801b004216ac0ea80b9835a012e2c38007004611b41cc857302d2) (q (ReplayFast.packedGroup 6 0x1747bb81551e9a001426f84e100ca3e1c7ae90fd121900160628f7d007e11847bf805d1eee115c7bc844d1ef617cc06c90ab040e485c7b78155000a3d3206cc03f08c23dfc2268f7b0be605cc4294065818a3df426e84e101b1017601f84611efe115c7bc844d1ef6019410382251ede017489740d9a6a63d72032c03f089a3dec03284611efe17cc22b8f79018a3df408a88090ffe1fec7a69173031a0b32032c0c51efa13742708065016f03147be84df09c205447c34065a34e3d7201fc0c51efa01947bd810b1efe041c7bc845b096a03147be80651ef6042c7bf803f016e3dda01fc0c51efa01947bd810b1efe041c7bc85db205e3e1c01f91371ede17fc02e82ef01b2450c0f3820728d613dc34e8f3481b303147be80651ef6042c7bf81071ef2176c8178f8709be00fc89b8f6f0bfe0362032c0c51efa068c0328f7f26ae3de40d084b5241e3e1426780e6834301947bf86cd0975019603280c503423df20d1c065018a3df43028f7f034304448c08f7882a30c447ae40c580e614b422f80c5001614a40a8801f0c4a0692019c17b006506664038852831317cc08a4173a16a0452062c173018a3b5a0b9c45d00fa01ca0a8c04323123dda0a7c49f1f050526184915e828f46fc04b413790c20f7209acfb91f7e041c7e341339f6e042c7da408188560202097c42b0801045e2158418822b10ac85b401988760062088c4390031043e28e8018821710cc00c4109885e0062083c42d003103f621f801880c71cb403140e1867a2a6a06fc3c1034102de23080b680c705a403140dd822e138426f8f6881a73d8c08b84e31f8902ee122839707820dfa03ec07d0031016606980bb00b1034635f80d081b3017420d40d380b220ec0a4814d1d9903264ee815713710306119916f064902ee0a3814f02963b3a05bc2310c6902c601685c9087a4864040409f835e021203bc1010662032a01ec0cd01be01dc01e407987c20f8c1bf4033a7fa5072006c1e3067a0cec0664003800601e404f400987ca3eaa003c07302820034058804f001206e400380d88013009c0d2804f0eba0022013c00b01950026080801f0d7600244c54007821e009c003400d8162013c3b08763009600cc07a800d0192243c00f80dc816306140d2804f0ec60502057c3b502ca1f9c11f90fa814b019c87a409586e643da03fc345272901de487810e80af0e3439e856b0259010e065833b010900ee1c683911815009e48786bb003f00ec0cd8193031a007c0138213011a1a1c1a48fb0804f007c03b875d097600ec03b840f0aea0e9c00f83d10e5e06340b5841d00ae04dc0978135008601fc27a802708ca040c0fe81830132007203fc41d08ea06cc0fe897708c9010e01d819b031a04dc1a4818f02421d742ba83a7002a0f440c9858b0882521c319807f0aa211d423981b30bda07f444080fd296e0f743f987a302ba04140c18043046501fe397858b02d615644c384b080af107401d801f00ee103c3ae857500e6066c00a872f032606342c5816b26c6445c06780e100ae126c25384c10ab21f0c9eb89ad01460c9c27787130692273437a846508b2011c11940578076066c00a819300e60f743f987a30fea1e6488b80cf0aea1cbc03a81fd01d6041c0518515116d007e01d819b0ed612dc01d80950aea0e9c0cd876b054e0544296803b00ee0254207819b032601cc0c6874125f602947ea8fdd003e476c02b8135003201f44c78ef880af00ec0cd819300e6162c9b1807f00ae411477c8fdf00fa044200fc03b0aea1cb403b819b032601cc9c28137020e3dac0fe8ef9107601f40bd801f08fa3cb2052c18d243e14b401d80950aea0e9c396819b0ed605ac1a4834f29264e1409b810712324f6c18582b4812b078401d4077896600ec0cd818d00ee0d240c9852d02a23ea203bc03b03364e1409b852d13961cca01dc18d01960634099803b02121cd404694228077069c0d1803b025a01dc0d38141078606340b5872d0ae2408c33d80b70bce12cc13b852d018202ec0d98107092101de0398077015e02f203bc0bd007601dc09640798216034a03bc073031a01dc06993910f561e641d984b3031101de039838f021205cc3d58799076612cc00c403b80e6029401d8077026601e4027938d0f561e0c410856d08ee195c7f7860d090501e601d80bc80ef02c483f403b832201dc06781a700e6061401d81ac80ef01cc0c8809504a604cc08a80b10f521e8c3ef81a707860f948ef8121020204241c584dd0662066420b81590ba601f403d807700f242cc3de90b5082a006420e8fa68267068c0d340fd8a2a41040a84095832202940399385019e025401d8132812b4e1407080cf034e01cc1f283e3026e524c1e4818d030a05ac07e8373055e0ac40e2873f084a1c64982850f064a0704001811908be025419d807b1d99025601d809481fb1cb41f283e308ee0dfc18f832323ce1c4438c873f01fa071c13b94d30c4a18b425d41c586e60abc13a827900860c9a0e0c1f10e7e0fc2052c18d014a070406440a5814a04240c681c10232070e04686871ead07063b181a6814b527c0528763026506fe33a85368373002c06641b580623eb2055c3cb015506c6264811a835f02f40dd80ca812b02540cd80b2835b035c0d1c19b013906660849037033101660d1805902ae055476441a39da6) (ReplayFast.packedGroup 6 0x5324a868484805f499c10b803280530074011819b0ebe06343b1804f07ca19dc00494c90aea1cb41cc81690e5600a40c190ed26ba09b40348079046600bc90180338166026ca8380b4805f08cc22c80c111b100a60c689c08047066c0c680092992543402f8484803b066c004950d031a008c875801c804706340cd8009091e00764e086f48013066c0048019003a03540b881ac803b066c3af818d0ec6013c1f280931e7500260b881ad001219dc3af819b031a1d8c02780930052008c06a801c80530f9479d401d8ebe1cb401a801c8047066c3af818d0ec6013c00480930cee1cb4a83802f040e01ec0148055069643942698ee90d5a539200ec1690046026c43c90e50176134c00e82b3091900be1cc802f00aa0f0443c90e509a60914344848d281a44ac019801d920e07ac00e402f8e5a00a62ad80548013063408f86490ec6013c3af819b000a023c020809303220f9495582bf0052028c01786c10976117c205844d08c23ea47d28fa7001217cc0d780908127010c03b802b01ae44440ce408f82e206b40c6811f000a1d7c3b1804f08e200ac0959507013e04048888054808311b43a085750e5a05a400b8587096606dc222852d084a010406882c680df1f3c99d4063828600340914033824a02b2014cf1d00663d42008d1690b71003605b8063001a1d54440400d811e02dc049804f00e61db40c980b1074e018c00a83dd27ae05ac006872f03d2063401480110fe21f443fa87990f0602f40378f15025901be13187b501e5018e05b8591011e013c0c680b100de026433380630d124f5c4d680ab0b5a056c29484411f75018e04c808f009e02c405b80930326031403189ad02b614a47e540c582fe21bc3c383dd0029018e05b8099016216443a0801f094e445c24c80628133023c049876c80df023c049876d016e1cbc0c680b1079205ac1d380d90dea01bc1bf8099018901be05b80b10126064c06993d705620abc2ba816b003e13340ad852900de3ea42558305222d036604980b70162064c047804f002a0f743fa8783031a047c1d3872f001a0f240b5900f02f602f4062873102da0dfc08d908303fa034c9eb8689282e0834096846d037e40ea069c717060e056c9c340c582be094205bc093011e1daa058c1a7012706340cd80038232000c00f815b0a523d4a047c07300e202063b180710016066c08c8003038501c60c680cb002a0ce41ee87f30f460694073810d003e01cc0ad8161096e01f2037c72f0b221562036c0dd01a500360c6801f00e6066c00681d5010a01ec1a7806d011e043c2958ef880db066c0068085096e01cc0cd876d0ed6005403d91b107ba04dc06787f30146445c3d186f50242041407040658042026c0dd80c680bb081c2268fdb08c23f842f984571fae117c7ee805d00ca13742708f6d20da4a447ad4065889a3f6c23081891fc101764078859215501460348232807f150c2a290d70a1100960d2801980aa00640c680cb031a047c48e8025017a00fc06b875f00ba026c1a2805080bb063408f80052222027a012c18d023e0f9406580bd031a009444980771ea2014e08680e6804b063403b8f108033069402a891d074e05a48f88245031a1cb41e080bb00321b644a4848d273e0092028c3c103d2059c8a290628093007c06b4041826a04cc08481111f7900fe0dd8004805b063408e4019874a1d040de4005800a3b5c00c8f5d018a05347be4019800a3b5c0628f7d02a6055c7a68f77007e0064016403f800a3b5c0288f7b00923de401f8f7f018a3df426e84df1f0e180c13e8f85228e200443a80b7027e1c843679403056e06540cd94dc803301447bd803f1efe089c7b785ff000a3b5c02980c51efa01247bc8019022e20243ff914722763e12016c0c51efa001476b80511ef600fc7bf82271ede17fc07c805300923de40168019067e38f40208f1700ba11f47c085d700ca01b409d907d031e137479a8117101620443c98791012602047c18207246901b60288f7b007e3dfc1138f6f0bfe001476b8053018a3df40248f7900320ba405b8311022e3e1c404880d0ffe20748a3870b1f0a1b3c8674065800a3b5c2ff80f900a601ec0748f35031e1cac82a84dd05d2437408b405d9c7a0cfc0028ed700823c5c07c805d027601cc0c7806c80bb01447bd803f1efe089c7b785ff000a3b5c02980491ef200b40628f7d00320ba405b8311022e3e1c404880d0ffe20742d0812e80a303147be80051dae01247bc8019007e112c7bf404181f20104268801d0132457c0a491b4807f00fc024c0051dae03147be81531e9a03e40c69082807f00fc23b80051dae03147be80fd1ef20174032802d0b9242ac81a812e807f001476b80c51efa03f430b803f1ef21194037805d00ca42ac83688531e9a1f140248f6f00a2459c05882e920aa44fc0c78f1700db03a479a4049800a3b5c0628f7d01fa0124037830d083a41f2032c0051dae03147be80fd0c2e081c901821b00e23dda02ec617000a031476b8f7d01fa11942f7814e807f001476b80c51efa00fc91c81531e9900fe7c285c7007d01260ab8f76807f00fc7bd80051dae03147be844301f900fe0028ed7018a3df407e861700a617cc0a981571e9a3ddc024803f0332537a01fc0f9040e480c036830d267a4a842e7801d04960d32002c03f018a3df4230844d1ef6))) (q (ReplayFast.packedGroup 6 0x2c01d80bd0f0200aa00cc015001e004c0018761222200aa008c00f0102000a003c0030d66001c174800d0022005e0078005033d0006001800f0ec2004c00680d70016032c009800d0006003c0cf8005009a01540a28017068a006425a816f00560e3406a8165001e004c006819f00020efc1cb8c4500de495c3d980a30dfe40146c4925300ad00660078013001a067c0028140802f005c1f2800e802f000c00780130016010c006819f009a0154000801501aa3ba4a898f3a802b004c00680d68027003c00187610026035c00780030d66001c00580130196067c08082a5071a000403b8125002a1e840298158802b0494393800f050201541e080ae8027003c00186b3000e066c013809d1bfe00ac08087a50fc20d8400f8470801f01c4001c003236e000c00a80270016000c009801700a6003400580030692003c7a8401780060692008c0110095004e3738339001a036a007c003034a0414001800b002611c400686e7001e033401683dd02521fcc3d1817702b9003e0068101002e003c0058003001a1b9c082801308e200640018014803304a488b83dd106e1fcc37f87a327ae0574257851500d9003e00b800b000600343738105002611c401e83dd0fde1fcc7fe87a3001e0064041812902ba14640724019801a061402780ed29a24d8c031401780160034009891b21dd003e0169249018d000e007800b0006067a008c00d01e9003e008802703360014009800f08e1004e0248185033e0694008c011001601dc08081250026002c03b80050eca253c44083e500160004002819b02d23ba482f94cf00c24434a608089017612cc341816300b9004e1f2805501aa417c43d8f3a80230044002876507ca00041cc8169135a1a24009805501aa005c4c981df05121f6c3c280f0802f0ee406a8765135a1a2438b894f07ca002c09081870f661edc80287990fb203ac077910101460c6400d89bf0141004e00285d48023066c0028011027e06a4093800b0039004600883e5000200140098019011601fc96380950562465442f4013802e066c0c08061011204f4157801107ca0f84027800b000200141cc8169129e1d9403c8013003207a48a4879b29fe02a4018845f02b63eea00cc1a90b060062009c011000a06a42c18001002600664148054802f004400281a90002066c00b802100260062010c1270045005e00880050352049c1f2800b0002066c0108017004704fc7684021835200660938ed110e23b1406a8054802f066c0f48017047608cc95e81810a520162008c0050352049c005819b00860044132813d20bd0046005804307ca3ba4000c00100f60044010818d0032066c0c080b90356025c877810d1ea50086000819b004604fc00cc3e5002201d402c817b00320082011c01100ea0d1401480250033004403a802302fa00640644029868a004403a8021005200640be861c80530d1400880750049004e03580128033004400083990336006405281828043417c008800100f600140d4819b029605e40c5814d068a3ea200ec07720bd00460008528801f012c1fe8b64800306340008005011a1a1c1f28f4101d23ca40bd81308003000429684b70022002c0028687011a00040b48765001e05f444084ef0936016a008c00b000a1a1c046819b1382003e1f281308003001403d8001014e002c05c80210022003c0cd80b3019e245c04d933b0f6640140a3400f80fa008400880750732066c20e800f003a1874188803f1386060a007c00b13810006005807d0042004403a819b068a0004007801703d254342c3841d036200da00bc2330476011c95e400f868a008a000c0750022008403e800b000200141cc819b0026005c00e813929de43b44df84b7001e1d9200bc19b138100061a2819b0002030ca0889c101fe037a000c5730732066c0b4834500022a7c0c18447017e01a49648a20800300a402380010362005a014c345046607a44e0402180ea0082012c17b0c39006603a8018802301d4008802187ca00840bd80199f82055c00c402380ea1872008c011004301d41f2861c8023004403e841d0b0e002c0028399033605a40bd817d047217a4444929f0aa2154c26484c71382040c05d83c105ea12dc8a4808d02c61a0c05483e500863f8a00ec075032d006603a86c0802312cc03e400987ca02340eb40058e5a066c0b4818d0012006413f83c1004a1d04002867701760914071801126ba22d415983a9091a0a640f6860707de085c0424011831a0e6437a80fb022500160b881ad0ec6013c0c6875f0336024c0c683e50336006413f80250c9200243af85750732001402f81fd0022021c00e84610369007603a80cf03d205d49c18585005500160cd801907ca063408f800500121d8c39681691dd2007414780790626417c04f862503da01140a6845d1f5100760028233013d00660048763009e06343af819b003a1d0400c8023023e035c0029507004201941f280931e2243b402f805080471d8c027819b0ebe00240c68399003a1d04a958067003254342ba872d02d2024c82f84a50936129c2ac93150d1e00e4063812708e206c407283e5021a3d4200ec57507321d240cd875f031a1d8c027801d001253240118029006601a4017806707ca19dc3b18399006a08cc31b845d01ed00d60c6827104d6044c37a402f87ca5434510802e8067) (q (ReplayFast.packedGroup 1 0x2f4042853b020100160cf80030016000404f80030016010c007800500020022001c015001e004c1a28011002e006402a8141001e0efc00187610002) (ReplayFast.packedGroup 0 0xe6003c0058001000600140c2800d0336001c04e856f0196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36456 : (runProg 6 (evenMask 217) (s36456,get4 s36456 0) p36456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h88 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z4771 u72 72),Z985,Z985⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6059,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1160,(R (R Z4888 u72 72) u106 106),Z1160,Z1160⟩,⟨(R Z1946 u40 40),Z5553,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2783,Z6512,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,(R (R Z5187 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2231,(R Z5667 u112 112),Z2231,Z2231⟩,⟨Z3011,Z6842,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z713 80),Z4584,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1501 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5803,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R (R Z7507 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z4804 u72 72),Z1018,Z1018⟩,⟨(R u103 Z1798 103),(R (R Z5470 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2652 u60 60),Z6224,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z244,(R Z3992 u72 72),Z244,Z244⟩,⟨Z1200,(R Z5083 u112 112),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5582,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2822,Z6576,Z2822,Z2822⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨Z1408,(R Z5217 u112 112),Z1408,Z1408⟩,⟨(R u12 Z2255 12),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3049 u124 124),(R (R Z6973 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R (R Z4663 u60 60) u106 106) u124 124),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1533 93),(R Z5345 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R (R (R (R Z5844 u60 60) u106 106) u112 112) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,Z7590,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z4826 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u40 40),(R Z5499 u112 112),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2714 113),Z6360,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z4128,Z292,Z292⟩,⟨Z1328,Z5114,Z1328,Z1328⟩,⟨(R u45 Z2089 45),Z5606,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u128 Z2868 128),Z6696,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4452 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,Z5246,Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3195 128),(R (R Z7115 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z907,(R Z4703 u112 112),Z907,Z907⟩,⟨(R u93 Z1581 93),Z5380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7656 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1118 u24 24),(R Z4855 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1863 104),Z5521,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2762,(R (R Z6450 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4179 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,(R (R Z5162 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2198,Z5639,Z2198,Z2198⟩,⟨Z2942,Z6807,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4531,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5293 u106 106) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R Z5754 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3299 128),(R (R Z7332 u24 24) u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z941,(R Z4752 u72 72),Z941,Z941⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5411 u112 112),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2554 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,Z7718,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z4783 u72 72),Z991,Z991⟩,⟨(R Z1760 u106 106),Z5439,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z6080,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3876,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z1962 104),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2787,Z6528,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),Z4273,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1392,Z5192,Z1392,Z1392⟩,⟨Z2236,(R Z5675 u112 112),Z2236,Z2236⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R Z746 u16 16),(R Z4603 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5322 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z5807 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z7512,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1025,Z1025⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨Z2664,(R (R Z6248 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z251,(R (R Z4024 u72 72) u106 106),Z251,Z251⟩,⟨(R u93 Z1281 93),(R Z5097 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5586,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),Z6596,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4358 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,Z5221,Z1412,Z1412⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z5704,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6979 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4668 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5351,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z5849 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R (R Z7636 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z4834 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1849 104),(R (R Z5503 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2734,Z6392,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z4143,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,Z5129,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5615,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2877 128),Z6748,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4460 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5256,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z7177,Z3209,Z3209⟩⟩,⟨⟨Z923,(R (R Z4712 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1591 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R (R Z7668 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R (R Z4861 u72 72) u106 106),Z1127,Z1127⟩,⟨(R u45 Z1880 45),Z5528,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2770,(R (R Z6460 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨Z1360,(R (R Z5173 u106 106) u112 112),Z1360,Z1360⟩,⟨Z2211,(R Z5645 u112 112),Z2211,Z2211⟩,⟨(R Z2967 u60 60),(R (R Z6818 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4537,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5297 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z5770 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R Z3314 u112 112) 128),(R (R Z7341 u24 24) u88 88),(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨Z967,(R Z4756 u72 72),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5415 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z5993,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7748,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z4795 u72 72),Z998,Z998⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6180,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3880,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1187,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1187,Z1187⟩,⟨Z1969,(R (R Z5574 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2802,Z6543,Z2802,Z2802⟩⟩,⟨⟨Z491,(R Z4296 u112 112),Z491,Z491⟩,⟨Z1396,Z5204,Z1396,Z1396⟩,⟨Z2240,(R (R (R Z5690 u60 60) u106 106) u124 124),Z2240,Z2240⟩,⟨Z3041,Z6912,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4612 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),Z5328,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3359,(R (R Z7567 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,(R Z4814 u72 72),Z1035,Z1035⟩,⟨Z1822,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1822,Z1822⟩,⟨(R Z2675 u124 124),Z6268,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z262,(R Z4036 u72 72),Z262,Z262⟩,⟨(R u93 Z1293 93),Z5101,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),(R (R Z5595 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,Z6644,Z2835,Z2835⟩⟩,⟨⟨Z554,Z4368,Z554,Z554⟩,⟨(R u12 Z1416 12),Z5231,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z5708,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7017,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4683 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R Z5853 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R (R Z7640 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R Z4840 u72 72),Z1091,Z1091⟩,⟨Z1854,(R (R Z5507 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2743,Z6412,Z2743,Z2743⟩⟩,⟨⟨Z303,Z4156,Z303,Z303⟩,⟨Z1343,(R Z5143 u112 112),Z1343,Z1343⟩,⟨Z2151,(R (R Z5622 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R (R Z6767 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4477,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1468 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R (R Z7227 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4723 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1595 93),(R Z5401 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R (R Z7674 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z4869 u72 72) u106 106),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z5537 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R (R Z6472 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4231,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1370,(R Z5178 u112 112),Z1370,Z1370⟩,⟨Z2219,Z5649,Z2219,Z2219⟩,⟨Z2990,(R (R Z6823 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z671,(R (R Z4544 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1492 93),Z5301,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,Z7491,Z3318,Z3318⟩⟩,⟨⟨Z971,(R (R Z4761 u72 72) u106 106),Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6008,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z4799 u72 72),Z1005,Z1005⟩,⟨Z1789,(R Z5457 u106 106),Z1789,Z1789⟩,⟨Z2647,Z6196,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z5066 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2817,Z6556,Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4332,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1403,Z5209,Z1403,Z1403⟩,⟨(R u12 Z2246 12),Z5694,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,(R (R Z6959 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z776,(R (R Z4655 u106 106) u112 112),Z776,Z776⟩,⟨(R u93 Z1529 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z5840 u60 60) u106 106) u124 124),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3395,(R (R Z7576 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,(R Z4822 u72 72),Z1039,Z1039⟩,⟨Z1832,Z5495,Z1832,Z1832⟩,⟨(R Z2680 u124 124),Z6284,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z282,(R Z4044 u72 72),Z282,Z282⟩,⟨Z1321,(R Z5110 u112 112),Z1321,Z1321⟩,⟨(R u104 Z2068 104),(R Z5601 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6664,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4410 u60 60) u124 124),Z558,Z558⟩,⟨(R u12 Z1425 12),Z5238,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2303 45),Z5716,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),Z7100,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,(R Z4696 u112 112),Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5375 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7646 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1112,(R Z4847 u72 72),Z1112,Z1112⟩,⟨Z1859,Z5515,Z1859,Z1859⟩,⟨Z2753,Z6436,Z2753,Z2753⟩⟩,⟨⟨Z340,(R Z4171 u112 112),Z340,Z340⟩,⟨Z1349,(R Z5158 u106 106),Z1349,Z1349⟩,⟨Z2158,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6796,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4515,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1472 29),(R Z5280 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z5749,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3245 128),Z7241,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z932,(R (R Z4728 u60 60) u124 124),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5407,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z5964,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,Z7698,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3854,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1145 u88 88),(R (R Z4883 u72 72) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,Z5541,Z1930,Z1930⟩,⟨Z2779,(R (R Z6488 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4244 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z5183 u112 112),Z1380,Z1380⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨(R (R Z2996 u106 106) u124 124),Z6832,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4568,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5306 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R Z5797 u106 106) u112 112),Z2382,Z2382⟩,⟨Z3325,(R (R Z7502 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z981,(R Z4767 u72 72),Z981,Z981⟩,⟨Z1723,(R (R Z5428 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6024,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z4780 u72 72),Z986,Z986⟩,⟨Z1736,(R Z5436 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6060,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3873,Z177,Z177⟩,⟨Z1167,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨(R Z1948 u40 40),(R (R Z5556 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2784,Z6516,Z2784,Z2784⟩⟩,⟨⟨Z455,Z4258,Z455,Z455⟩,⟨Z1386,Z5188,Z1386,Z1386⟩,⟨Z2232,(R (R Z5669 u60 60) u124 124),Z2232,Z2232⟩,⟨Z3012,Z6849,Z3012,Z3012⟩⟩,⟨⟨Z722,Z4588,Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R (R Z7508 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4806 u72 72) u106 106),Z1019,Z1019⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R Z2653 u60 60),Z6228,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z247,(R Z3996 u72 72),Z247,Z247⟩,⟨Z1254,(R (R Z5085 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5583,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2823 103),Z6580,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4352 u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨(R u12 Z2257 12),(R Z5700 u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3050 u124 124),(R (R Z6975 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R (R Z4664 u60 60) u106 106) u124 124),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1534 93),Z5346,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z5846 u106 106) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,Z7612,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),(R Z4827 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 Z1845 104),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2720 113),Z6366,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1329,(R Z5122 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2095 45),Z5611,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u128 Z2871 128),(R (R Z6719 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4457 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,Z5249,Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z5723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3196 128),(R (R Z7116 u24 24) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z920,(R Z4707 u112 112),Z920,Z920⟩,⟨(R u93 Z1582 93),Z5381,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R (R Z5863 u60 60) u112 112) u124 124),Z2522,Z2522⟩,⟨Z3496,(R (R Z7657 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1864,Z5523,Z1864,Z1864⟩,⟨Z2764,(R (R Z6451 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4180 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,Z5163,Z1357,Z1357⟩,⟨Z2199,(R (R Z5640 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2946,Z6808,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4534 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5294 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z5756 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3305 128),(R (R Z7334 u24 24) u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z959,(R Z4753 u72 72),Z959,Z959⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5412 u60 60) u124 124),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2555 113),Z5988,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,Z7724,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z4787 u72 72),Z992,Z992⟩,⟨Z1761,(R (R Z5440 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3877,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1172 u24 24),(R Z4899 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z1963 104),(R Z5570 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2791,Z6533,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z472 12),Z4278,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1393,Z5194,Z1393,Z1393⟩,⟨Z2237,Z5676,Z2237,Z2237⟩,⟨(R Z3023 u60 60),Z6866,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4604 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z4811 u72 72),Z1029,Z1029⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨Z2667,Z6252,Z2667,Z2667⟩⟩,⟨⟨Z258,(R (R Z4031 u72 72) u112 112),Z258,Z258⟩,⟨(R u93 Z1286 93),Z5098,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5588,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2831,Z6632,Z2831,Z2831⟩⟩,⟨⟨Z531,(R (R Z4360 u60 60) u124 124),Z531,Z531⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R Z5705 u60 60) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6980 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4671 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,(R (R Z7637 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),Z5504,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2736,Z6396,Z2736,Z2736⟩⟩,⟨⟨(R Z297 u72 72),Z4144,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1337,(R Z5131 u106 106),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z5616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u104 Z2880 104) 128),(R (R Z6752 u24 24) u88 88),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4463,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5259,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),(R Z5737 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7181,Z3211,Z3211⟩⟩,⟨⟨Z924,Z4716,Z924,Z924⟩,⟨(R u93 Z1592 93),(R Z5397 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R (R Z7669 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R (R Z4863 u72 72) u112 112),Z1128,Z1128⟩,⟨(R Z1894 u39 39),(R (R Z5529 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2771,(R (R Z6465 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4216,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1362,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1362,Z1362⟩,⟨Z2212,(R Z5646 u112 112),Z2212,Z2212⟩,⟨(R Z2968 u60 60),(R (R Z6819 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4540,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5298 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7346,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨Z968,(R Z4757 u72 72),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5416 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z5996,Z2574,Z2574⟩,⟨Z3595,Z7776,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R (R Z4796 u60 60) u72 72) u124 124),Z999,Z999⟩,⟨(R Z1786 u39 39),(R Z5449 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,(R Z4903 u72 72),Z1190,Z1190⟩,⟨Z1970,Z5575,Z1970,Z1970⟩,⟨Z2805,Z6544,Z2805,Z2805⟩⟩,⟨⟨Z502,(R (R Z4302 u60 60) u124 124),Z502,Z502⟩,⟨Z1400,(R (R Z5205 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2241,(R Z5691 u106 106),Z2241,Z2241⟩,⟨Z3042,(R (R Z6920 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z757 80),Z4616,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),Z5330,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5814 u60 60) u124 124),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3385,(R (R Z7571 u24 24) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R Z4815 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R Z5492 u106 106),Z1826,Z1826⟩,⟨(R Z2676 u124 124),Z6272,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z263,(R (R (R Z4038 u60 60) u72 72) u124 124),Z263,Z263⟩,⟨(R u93 Z1299 93),Z5102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5596,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2840,Z6648,Z2840,Z2840⟩⟩,⟨⟨Z555,Z4388,Z555,Z555⟩,⟨(R u12 Z1419 12),(R (R Z5232 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2300 45),(R Z5710 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7056 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5362,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R (R Z7641 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4842 u72 72) u106 106),Z1095,Z1095⟩,⟨(R u104 Z1855 104),Z5508,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2748,Z6416,Z2748,Z2748⟩⟩,⟨⟨Z306,(R Z4162 u106 106),Z306,Z306⟩,⟨Z1345,(R (R Z5145 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2152,Z5623,Z2152,Z2152⟩,⟨Z2916,Z6768,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4502 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1469 29),Z5275,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R (R Z7231 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4724 u60 60) u124 124),Z928,Z928⟩,⟨Z1606,(R Z5402 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z5871,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R (R Z7683 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨(R Z1142 u88 88),(R Z4872 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R (R Z6476 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4236 u112 112),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1374,Z5179,Z1374,Z1374⟩,⟨Z2220,(R (R Z5650 u60 60) u124 124),Z2220,Z2220⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6825 u24 24) u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4547,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5303 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩,⟨⟨Z972,(R Z4764 u72 72),Z972,Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z4800 u72 72),Z1009,Z1009⟩,⟨(R Z1791 u39 39),(R Z5459 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2649 u60 60),Z6200,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z5068 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5579 u112 112),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u103 Z2819 103),Z6560,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4334,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,Z5213,Z1404,Z1404⟩,⟨(R u12 Z2249 12),(R (R Z5695 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3046 u124 124),Z6964,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4656 u106 106) u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),Z5339,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5841 u106 106),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3397,Z7578,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z4823 u60 60) u72 72) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,(R (R Z5496 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R Z4048 u72 72),Z283,Z283⟩,⟨Z1322,Z5111,Z1322,Z1322⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u112 112),(R Z5603 u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6668,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4412 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5242 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2304 45),(R Z5718 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3181 u64 64),(R (R Z7107 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,(R (R (R Z4698 u60 60) u112 112) u124 124),Z894,Z894⟩,⟨(R u29 Z1568 29),Z5376,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z5858,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7648 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R Z4848 u72 72),Z1114,Z1114⟩,⟨Z1860,(R (R Z5518 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2754,Z6440,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z341 103),(R Z4172 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨Z2159,(R Z5636 u106 106),Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6799,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4519,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5281,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R Z5750 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3263,Z7243,Z3263,Z3263⟩⟩,⟨⟨Z933,Z4729,Z933,Z933⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5408 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z5968,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,Z7700,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3855,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1146,(R (R Z4885 u72 72) u106 106),Z1146,Z1146⟩,⟨Z1931,(R Z5544 u106 106),Z1931,Z1931⟩,⟨Z2780,Z6496,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4247,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1381,Z1381⟩,⟨Z2225,(R Z5658 u112 112),Z2225,Z2225⟩,⟨(R Z2997 u106 106),Z6836,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z708 80),Z4576,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,(R (R Z7503 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z982,(R Z4768 u72 72),Z982,Z982⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z6040,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R (R (R Z4781 u60 60) u72 72) u124 124),Z988,Z988⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z6074,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z3874,Z183,Z183⟩,⟨(R Z1169 u24 24),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1954 104),(R Z5566 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2785,Z6520,Z2785,Z2785⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1389,(R (R Z5190 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2234,(R Z5673 u106 106),Z2234,Z2234⟩,⟨Z3016,Z6850,Z3016,Z3016⟩⟩,⟨⟨Z724,(R Z4595 u106 106),Z724,Z724⟩,⟨(R u29 Z1503 29),Z5312,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z5805,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,(R (R Z7509 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4808 u72 72) u112 112),Z1023,Z1023⟩,⟨(R u103 Z1808 103),(R Z5476 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2654 u60 60),Z6240,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z249,(R Z4007 u72 72),Z249,Z249⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5584 u60 60) u124 124),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u103 Z2827 103),Z6588,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4353,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,(R (R Z5219 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u12 Z2260 12),(R Z5701 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3051,(R (R Z6976 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4666 u106 106),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1535 93),(R Z5347 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R (R Z7633 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z4828 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R Z5501 u112 112),Z1846,Z1846⟩,⟨(R u113 Z2726 113),Z6368,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4136,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,(R (R Z5124 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2096 45),(R Z5612 u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u104 Z2872 104),(R (R Z6736 u24 24) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4458 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1444,(R Z5253 u112 112),Z1444,Z1444⟩,⟨(R u109 Z2314 109),Z5724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3198 128),Z7121,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z921,(R Z4708 u112 112),Z921,Z921⟩,⟨(R u93 Z1583 93),(R Z5383 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R Z5864 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R (R Z7658 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1120,(R Z4858 u72 72),Z1120,Z1120⟩,⟨Z1868,(R Z5525 u106 106),Z1868,Z1868⟩,⟨Z2768,(R (R Z6452 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u103 Z346 103),Z4184,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z5164,Z1358,Z1358⟩,⟨Z2209,Z5642,Z2209,Z2209⟩,⟨Z2956,Z6811,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4535 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7336 u24 24) u88 88),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z960,(R Z4754 u72 72),Z960,Z960⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5413,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2556 113),Z5989,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3585,Z7734,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4789 u72 72),Z993,Z993⟩,⟨(R Z1762 u106 106),Z5441,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3878,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1173 u24 24),(R Z4900 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z1964 104),(R Z5571 u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2794,Z6536,Z2794,Z2794⟩⟩,⟨⟨(R u12 Z475 12),(R Z4286 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨Z2238,(R (R Z5677 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3037,(R (R Z6905 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z748 u16 16),Z4608,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),Z5325,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5809 u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,Z7519,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z4812 u72 72),Z1030,Z1030⟩,⟨Z1820,(R (R Z5489 u106 106) u112 112),Z1820,Z1820⟩,⟨Z2670,Z6253,Z2670,Z2670⟩⟩,⟨⟨Z259,(R (R Z4032 u72 72) u112 112),Z259,Z259⟩,⟨(R u93 Z1287 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),(R Z5591 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z6636,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,Z4364,Z550,Z550⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z5706 u60 60) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6985,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4672 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5354,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R (R Z7638 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,⟨(R u93 Z1083 93),(R Z4836 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1851 104),Z5505,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2737,(R (R Z6404 u24 24) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z299 u72 72),Z4152,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,(R (R Z5135 u60 60) u124 124),Z1341,Z1341⟩,⟨(R Z2133 u106 106),Z5619,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u128 (R u104 Z2883 104) 128),Z6753,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4468,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5263 u112 112),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5738 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),(R (R Z7203 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z925,Z4720,Z925,Z925⟩,⟨(R u93 Z1593 93),(R (R Z5398 u106 106) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z5868 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3512,(R (R Z7670 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z4864 u72 72),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5533,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,(R (R Z6467 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4220,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1368,(R Z5176 u106 106),Z1368,Z1368⟩,⟨Z2217,(R (R Z5647 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2970 u60 60),(R (R Z6820 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4542 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5772 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7348,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨Z969,(R Z4758 u72 72),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5417,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6001,Z2575,Z2575⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R Z4797 u72 72),Z1003,Z1003⟩,⟨(R Z1787 u39 39),(R (R Z5451 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,Z6192,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1193,Z5057,Z1193,Z1193⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6548,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z506 u76 76),Z4310,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨Z2242,(R Z5692 u106 106),Z2242,Z2242⟩,⟨Z3043,Z6927,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),Z4620,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),(R Z5333 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5815 u60 60) u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3393,(R (R Z7572 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R (R Z4819 u72 72) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,(R Z5493 u106 106),Z1827,Z1827⟩,⟨Z2677,Z6276,Z2677,Z2677⟩⟩,⟨⟨Z267,(R (R (R Z4039 u60 60) u72 72) u124 124),Z267,Z267⟩,⟨Z1304,(R Z5108 u106 106),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5597,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨Z556,(R Z4396 u106 106),Z556,Z556⟩,⟨(R u12 Z1421 12),Z5233,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2301 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R (R Z7083 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5368 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z5855 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R (R Z7643 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R Z4845 u72 72),Z1101,Z1101⟩,⟨(R u104 Z1856 104),Z5510,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2749,Z6424,Z2749,Z2749⟩⟩,⟨⟨Z308,(R Z4164 u106 106),Z308,Z308⟩,⟨Z1347,(R (R Z5154 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2156,(R (R Z5633 u106 106) u112 112),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4503 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1470 29),(R Z5278 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R Z5746 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3242 128),(R (R Z7233 u24 24) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z930,(R (R Z4726 u60 60) u124 124),Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5403 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3534,Z7690,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R Z1143 u88 88),(R (R (R Z4873 u60 60) u72 72) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5539 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R (R Z6480 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z406,(R (R Z4242 u60 60) u124 124),Z406,Z406⟩,⟨Z1375,(R (R Z5180 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2222,(R (R Z5651 u60 60) u124 124),Z2222,Z2222⟩,⟨(R Z2994 u124 124),(R (R Z6826 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4548,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,Z7498,Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R (R Z4765 u60 60) u72 72) u124 124),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1010 u24 24),(R Z4801 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1796 103),(R (R Z5461 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2650 u60 60),Z6208,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5580 u112 112),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2820,Z6564,Z2820,Z2820⟩⟩,⟨⟨(R Z510 u106 106),Z4336,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,(R Z5215 u106 106),Z1406,Z1406⟩,⟨(R u12 Z2251 12),Z5697,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3047 u124 124),(R (R Z6971 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4660 u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5340,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5842 u106 106),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3399,Z7581,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),(R Z4824 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z4124,Z290,Z290⟩,⟨Z1323,(R (R Z5112 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2083,Z5604,Z2083,Z2083⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6680,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4416,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1430 12),Z5243,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2305 45),Z5719,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),(R (R Z7111 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z905,(R (R (R Z4699 u60 60) u112 112) u124 124),Z905,Z905⟩,⟨(R u29 Z1569 29),(R Z5377 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z5859,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R (R Z7653 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),(R Z4849 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1861 104),Z5519,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2757,Z6444,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z342 103),Z4176,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,(R Z5160 u112 112),Z1354,Z1354⟩,⟨Z2189,(R Z5637 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4520,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3292 128),(R (R Z7308 u24 24) u88 88),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z934,Z4731,Z934,Z934⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5409 u60 60) u112 112) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z5976,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7713,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3861,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R (R Z5548 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2781,Z6500,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z4248,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5185 u112 112),Z1383,Z1383⟩,⟨Z2229,(R (R Z5660 u60 60) u124 124),Z2229,Z2229⟩,⟨(R (R Z2998 u106 106) u124 124),Z6839,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4578 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),Z5308,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R Z5800 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R (R Z7505 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z983,(R Z4769 u72 72),Z983,Z983⟩,⟨Z1730,Z5430,Z1730,Z1730⟩,⟨(R u49 Z2590 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z4782 u72 72),Z989,Z989⟩,⟨(R Z1759 u106 106),(R Z5438 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),Z6076,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3875,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1170 u24 24),(R (R Z4896 u72 72) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,(R (R Z5567 u106 106) u112 112),Z1960,Z1960⟩,⟨Z2786,Z6524,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z460 12),Z4270,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,(R (R Z5191 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2235,Z5674,Z2235,Z2235⟩,⟨Z3017,Z6853,Z3017,Z3017⟩⟩,⟨⟨(R Z745 u16 16),(R Z4596 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),Z5314,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5806,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3339,(R (R Z7510 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1024,(R Z4809 u72 72),Z1024,Z1024⟩,⟨(R u103 Z1809 103),(R (R Z5478 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2661,Z6244,Z2661,Z2661⟩⟩,⟨⟨Z250,(R Z4016 u72 72),Z250,Z250⟩,⟨(R u29 Z1267 29),(R Z5095 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5585 u60 60) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2829 103),Z6592,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4356,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,Z5220,Z1411,Z1411⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5702 u60 60) u124 124),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6977 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4667 u106 106),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1536 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R Z5848 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R Z7634 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z4831 u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5502 u112 112),Z1848,Z1848⟩,⟨Z2731,Z6376,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u72 72),Z4139,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u104 Z2874 104) 128),Z6737,(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4459 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1450,(R (R Z5255 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R Z5734 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3204,(R (R Z7176 u24 24) u88 88),Z3204,Z3204⟩⟩,⟨⟨Z922,(R (R Z4710 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1590 93),(R Z5385 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z5865 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R (R Z7667 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R Z4859 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,(R Z5527 u112 112),Z1871,Z1871⟩,⟨Z2769,(R (R Z6456 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z347 u72 72),Z4188,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,(R Z5172 u106 106),Z1359,Z1359⟩,⟨Z2210,(R (R (R Z5644 u60 60) u112 112) u124 124),Z2210,Z2210⟩,⟨Z2965,Z6815,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4536 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5296 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z5759,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R (R Z7338 u24 24) u88 88),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨Z962,(R Z4755 u72 72),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5414,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R (R Z4792 u72 72) u106 106),Z997,Z997⟩,⟨(R Z1763 u106 106),Z5442,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),Z6172,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3879,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1186,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1186,Z1186⟩,⟨(R u104 Z1966 104),(R Z5572 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2796,Z6541,Z2796,Z2796⟩⟩,⟨⟨Z478,(R Z4294 u112 112),Z478,Z478⟩,⟨Z1395,(R Z5203 u112 112),Z1395,Z1395⟩,⟨Z2239,Z5678,Z2239,Z2239⟩,⟨Z3038,Z6910,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4610 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5326,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5810 u112 112),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R Z4813 u72 72),Z1031,Z1031⟩,⟨Z1821,(R Z5490 u106 106),Z1821,Z1821⟩,⟨Z2673,Z6256,Z2673,Z2673⟩⟩,⟨⟨Z261,(R Z4035 u72 72),Z261,Z261⟩,⟨(R u93 Z1292 93),Z5100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R Z5593 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z6640,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z551,Z4365,Z551,Z551⟩,⟨Z1415,(R Z5230 u112 112),Z1415,Z1415⟩,⟨(R u45 Z2297 45),Z5707,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6987,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4682 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5358 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z5852 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,(R (R Z7639 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),(R Z4837 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R (R Z5506 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2742,Z6408,Z2742,Z2742⟩⟩,⟨⟨Z300,Z4154,Z300,Z300⟩,⟨Z1342,(R Z5141 u106 106),Z1342,Z1342⟩,⟨Z2150,Z5621,Z2150,Z2150⟩,⟨Z2893,Z6757,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z575 12),Z4476,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5270 u106 106),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3233 u64 64),(R (R Z7215 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4722 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1594 93),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R (R Z7671 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5535 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R (R Z6468 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4228 u106 106),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1369,(R Z5177 u106 106),Z1369,Z1369⟩,⟨Z2218,Z5648,Z2218,Z2218⟩,⟨Z2979,(R (R Z6822 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4543 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R (R Z7489 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z970,(R Z4759 u72 72),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6004,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R Z4798 u72 72),Z1004,Z1004⟩,⟨(R Z1788 u39 39),Z5453,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,Z6193,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5064,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5577 u112 112),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2816 103),Z6552,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4316,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1402,Z5208,Z1402,Z1402⟩,⟨Z2243,(R Z5693 u112 112),Z2243,Z2243⟩,⟨Z3044,(R (R Z6947 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z759 80),(R Z4651 u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),(R Z5335 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5838 u106 106) u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3394,(R (R Z7573 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z4820 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R Z5494 u112 112),Z1828,Z1828⟩,⟨(R Z2679 u124 124),Z6280,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z281,(R (R (R Z4040 u60 60) u72 72) u124 124),Z281,Z281⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5598,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6660,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R Z4404 u112 112),Z557,Z557⟩,⟨Z1424,Z5235,Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z5715,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),(R (R Z7095 u24 24) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4694 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z5856 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R (R Z7645 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1102,Z1102⟩,⟨(R u104 Z1857 104),(R Z5514 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u39 39),(R Z4170 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1348,Z5155,Z1348,Z1348⟩,⟨Z2157,(R Z5634 u106 106),Z2157,Z2157⟩,⟨(R u113 Z2927 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4504 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1471 29),Z5279,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3243 128),(R (R Z7235 u24 24) u88 88),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z931,(R (R Z4727 u60 60) u124 124),Z931,Z931⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5405 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z5956,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,Z7692,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3850,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1144 u88 88),(R Z4874 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨Z2778,(R (R Z6484 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z429,(R (R Z4243 u60 60) u124 124),Z429,Z429⟩,⟨Z1376,Z5182,Z1376,Z1376⟩,⟨Z2223,Z5653,Z2223,Z2223⟩,⟨(R (R Z2995 u106 106) u124 124),Z6829,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4563 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5305 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u106 106) u112 112),(R Z5796 u106 106),(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨Z3323,(R (R Z7501 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z980,(R Z4766 u72 72),Z980,Z980⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z6020,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R Z4803 u72 72),Z1017,Z1017⟩,⟨(R u103 Z1797 103),Z5463,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2651,Z6212,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z239 65),(R Z3984 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R Z5081 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5581 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2821 103),Z6573,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4343 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨Z2253,(R Z5698 u112 112),Z2253,Z2253⟩,⟨(R Z3048 u124 124),(R (R Z6972 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R (R Z4662 u60 60) u106 106) u124 124),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1532 93),Z5342,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3401,Z7585,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z4825 u72 72),Z1042,Z1042⟩,⟨Z1838,Z5498,Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,⟨Z1327,Z5113,Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6692,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u76 76),(R Z4451 u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1435 u60 60),(R (R Z5244 u60 60) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2306 45),(R Z5720 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,(R (R Z7112 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z906,(R (R (R Z4700 u60 60) u112 112) u124 124),Z906,Z906⟩,⟨(R u93 Z1580 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R Z7654 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u24 24),(R Z4850 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1862 104),Z5520,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2759,(R (R Z6449 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨Z343,(R (R Z4178 u60 60) u124 124),Z343,Z343⟩,⟨Z1355,Z5161,Z1355,Z1355⟩,⟨Z2197,(R Z5638 u112 112),Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4527 u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1475 29),Z5283,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z5752,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3294 128),(R (R Z7320 u24 24) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5410 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z5980,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z7716,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1148,(R (R Z4887 u72 72) u106 106),Z1148,Z1148⟩,⟨(R Z1945 u40 40),(R Z5552 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2782,Z6508,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5186 u112 112),Z1384,Z1384⟩,⟨Z2230,Z5662,Z2230,Z2230⟩,⟨Z2999,Z6841,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4580 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1499 93),Z5309,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z5802 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R (R Z7506 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z984,(R Z4770 u72 72),Z984,Z984⟩,⟨Z1733,Z5432,Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6057,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36456 ok36456)
