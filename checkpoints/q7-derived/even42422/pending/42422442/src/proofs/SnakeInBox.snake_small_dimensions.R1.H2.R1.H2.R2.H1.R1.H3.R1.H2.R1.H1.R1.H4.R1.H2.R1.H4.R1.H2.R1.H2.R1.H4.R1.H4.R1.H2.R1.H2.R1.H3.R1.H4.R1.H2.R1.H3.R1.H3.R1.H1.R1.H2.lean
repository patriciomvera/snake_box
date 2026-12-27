import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s12125 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341855) (lf 3260743) (lf 675621313871790100)) (node (lf 112711552835717) (lf 1108007568553951382) (lf 139648580960286) (lf 112711552835717)) (node (lf 10671546511) (lf 6912794663) (lf 738675560167014408) (lf 10671546511)) (node (lf 64324987412517) (lf 1148555360443547838) (lf 10402594864) (lf 64324987412517))) (node (node (lf 4630814725) (lf 1459221259950268420) (lf 3318163) (lf 891802890870849572)) (node (lf 3557007381) (lf 6510321741) (lf 98967589650476) (lf 3557007381)) (node (lf 11544076420) (lf 1957999) (lf 882790748511567884) (lf 11544076420)) (node (lf 135802102669479) (lf 3293449) (lf 1071965573368102982) (lf 135802102669479))) (node (node (lf 1543626759) (lf 59928820162573) (lf 3391869) (lf 9076861023945032040484)) (node (lf 819742003734659206) (lf 8523620447) (lf 105565196386356) (lf 819742003734659206)) (node (lf 26941055082509) (lf 16980549813) (lf 1130534357884059662) (lf 26941055082509)) (node (lf 1564861) (lf 3408159) (lf 7305550241306580729868) (lf 1564861))) (node (node (lf 1122313) (lf 184724396580940) (lf 9371864809538799108124) (lf 9076861034940148318264)) (node (lf 253979) (lf 843877) (lf 123158187999296) (lf 253979)) (node (lf 61026049777679) (lf 16510779576) (lf 90170355744804) (lf 61026049777679)) (node (lf 12953559221) (lf 3309873) (lf 7305649321597894688782) (lf 12953559221)))) (node (node (node (lf 1106053) (lf 12819292335) (lf 3359055) (lf 9076861015148939018260)) (node (lf 9961448981879698046982) (lf 104576584825608356753915930) (lf 112161863598126) (lf 9961448981879698046982)) (node (lf 1581215) (lf 15906726059) (lf 882790748243132424) (lf 1581215)) (node (lf 134702859460757) (lf 8523620417) (lf 135250333057072) (lf 134702859460757))) (node (node (lf 13221568645) (lf 1630279) (lf 3514795) (lf 7305793448880598712356)) (node (lf 1237015) (lf 6241755165) (lf 112161729380396) (lf 1237015)) (node (lf 1324114368627269638) (lf 139654017663150) (lf 1062934733606715404) (lf 1324114368627269638)) (node (lf 135801968320663) (lf 3162383) (lf 135250333057104) (lf 135801968320663))) (node (node (lf 4765048839) (lf 130305886822541) (lf 3383707) (lf 1071947978161913894)) (node (lf 963870386419851398) (lf 778271) (lf 123157382692916) (lf 963870386419851398)) (node (lf 90673421238059478307651596) (lf 13798732086116386390102) (lf 828747553519894548) (lf 90673421238059478307651596)) (node (lf 1564843) (lf 3227941) (lf 738667310071709708) (lf 1564843))) (node (node (lf 1006739467) (lf 14161584277) (lf 94568603549726) (lf 108857557385286)) (node (lf 1269899) (lf 1990891) (lf 138552156323916) (lf 1269899)) (node (lf 855780147877691534) (lf 2089211) (lf 1071946881670430756) (lf 855780147877691534)) (node (lf 12685058205) (lf 3350935) (lf 9002749776382260445198) (lf 12685058205)))) (node (node (node (lf 872488965) (lf 17114325151) (lf 3244369) (lf 828744800714293270)) (node (lf 783713206178758790) (lf 1810587) (lf 1490998) (lf 783713206178758790)) (node (lf 1843393) (lf 68726792233005) (lf 1062934733338279944) (lf 1843393)) (node (lf 1499191) (lf 3219847) (lf 1062950677531951160) (lf 1499191))) (node (node (lf 11074183301) (lf 1630345) (lf 3195253) (lf 8707755005684329529380)) (node (lf 5838725143) (lf 16980386013) (lf 98967723868206) (lf 5838725143)) (node (lf 12215238823) (lf 16577896691) (lf 1130493675953225742) (lf 12215238823)) (node (lf 3825655861) (lf 3424537) (lf 5534689829625983565832) (lf 3825655861))) (node (node (lf 13355786375) (lf 8707854107422429315212) (lf 1277980) (lf 130849266335792)) (node (lf 5972877321) (lf 15101321375) (lf 9371864823832450269238) (lf 5972877321)) (node (lf 130303739076749) (lf 17114783987) (lf 1062934734143586324) (lf 130303739076749)) (node (lf 9224227824150015983770) (lf 3211559) (lf 9076861010750892507148) (lf 9224227824150015983770))) (node (node (lf 9887652997285959254020) (lf 1761367) (lf 98966650126366) (lf 1108015258624950352)) (node (lf 10478164998020038606860) (lf 7852564549) (lf 139652339056726) (lf 10478164998020038606860)) (node (lf 35737416622125) (lf 1139548161054703836) (lf 91269867634726) (lf 35737416622125)) (node (lf 16980091037) (lf 3178821) (lf 78070694674446) (lf 16980091037)))) (node (node (node (lf 1409392645) (lf 12953559225) (lf 3211609) (lf 1107967979624726550)) (node (lf 9530605704) (lf 1728715) (lf 1835104) (lf 9530605704)) (node (lf 1315106069726666756) (lf 138554371817676) (lf 738675560435449868) (lf 1315106069726666756)) (node (lf 101717107957927) (lf 3514795) (lf 1062957274601717828) (lf 101717107957927))) (node (node (lf 1006706695) (lf 15772262603) (lf 3309943) (lf 1062939679261327396)) (node (lf 47832447049751) (lf 16980353229) (lf 138550143057966) (lf 47832447049751)) (node (lf 11745468587) (lf 16980549875) (lf 891797947900542990) (lf 11745468587)) (node (lf 12953526453) (lf 3473693) (lf 738665111048454152) (lf 12953526453))) (node (node (lf 11208417415) (lf 7449665551) (lf 100066027552796) (lf 891813886658396216)) (node (lf 5973155861) (lf 1843297) (lf 139650191573046) (lf 5973155861)) (node (lf 1433647) (lf 16577650871) (lf 85222218137622) (lf 1433647)) (node (lf 4094074909) (lf 3457325) (lf 675618015336906766) (lf 4094074909))) (node (node (lf 11611119757) (lf 65426781003847) (lf 9371864810638310735902) (lf 11611119757)) (node (lf 1302559) (lf 7449927751) (lf 698134917183275016) (lf 1302559)) (node (lf 16308936883) (lf 2089087) (lf 101165472088112) (lf 16308936883)) (node (lf 4362592287) (lf 3293509) (lf 78071231807502) (lf 4362592287))))) (node (node (node (node (lf 90117) (lf 12953575607) (lf 3293511) (lf 7305649324896429572116)) (node (lf 7527046286980775231620) (lf 6510288983) (lf 9372080983420424912926) (lf 7527046286980775231620)) (node (lf 14966579351) (lf 1925227) (lf 747682759421771784) (lf 14966579351)) (node (lf 31339638464533) (lf 1148555359906676926) (lf 129752774836272) (lf 31339638464533))) (node (node (lf 9463472261) (lf 178127595151364) (lf 3375457) (lf 90165322580004)) (node (lf 10537312389) (lf 8389402717) (lf 100067101294636) (lf 10537312389)) (node (lf 12080947332) (lf 8523735087) (lf 891797947766325260) (lf 12080947332)) (node (lf 135802102669463) (lf 3326217) (lf 10402594896) (lf 135802102669463))) (node (node (lf 2617368583) (lf 59928551661581) (lf 3416479) (lf 91264834207782)) (node (lf 963857191810515078) (lf 6510338079) (lf 112162266251316) (lf 963857191810515078)) (node (lf 59926672416805) (lf 2007221) (lf 738675560972320788) (lf 59926672416805)) (node (lf 1548467) (lf 3473695) (lf 639588118269378572) (lf 1548467))) (node (node (lf 145136138895364) (lf 1728595) (lf 117658213859356) (lf 891820483728162884)) (node (lf 1286299) (lf 942181) (lf 138551351017536) (lf 1286299)) (node (lf 131403384971431) (lf 1024123) (lf 891802896575283236) (lf 131403384971431)) (node (lf 12953559213) (lf 3359031) (lf 738668409583337486) (lf 12953559213)))) (node (node (node (lf 1204359) (lf 17114325175) (lf 3457359) (lf 7305649325995941199894)) (node (lf 11745222795) (lf 1827037) (lf 112162266251316) (lf 11745222795)) (node (lf 1843359) (lf 16040943819) (lf 891797947497889800) (lf 1843359)) (node (lf 9002857885867424759956) (lf 8389402689) (lf 891813891691561016) (lf 9002857885867424759956))) (node (node (lf 10000375941) (lf 1468229559387742214) (lf 3195235) (lf 882795692287361060)) (node (lf 2080563219) (lf 8389369885) (lf 117659287601196) (lf 2080563219)) (node (lf 1324114369164140550) (lf 16040935598) (lf 1071941932861472780) (lf 1324114369164140550)) (node (lf 9076653869361651925158) (lf 3211535) (lf 129752774836312) (lf 9076653869361651925158))) (node (node (lf 9597689991) (lf 1062970472097464516) (lf 86871887822876) (lf 1107976775717748774)) (node (lf 1543675913) (lf 8523603999) (lf 138550545711156) (lf 1543675913)) (node (lf 90673421238057828838834188) (lf 13798732086116386258998) (lf 882790749048438804) (lf 90673421238057828838834188)) (node (lf 1564827) (lf 3309861) (lf 891789697402585100) (lf 1564827))) (node (node (lf 1155085) (lf 134155184259268) (lf 112160789856286) (lf 1107994367903793222)) (node (lf 10478020865789331144716) (lf 1982698) (lf 139651667968076) (lf 10478020865789331144716)) (node (lf 1071961176664260774) (lf 2056435) (lf 91269867372582) (lf 1071961176664260774)) (node (lf 16980091061) (lf 3375425) (lf 9076536752677232869390) (lf 16980091061)))) (node (node (node (lf 1409359877) (lf 1581121) (lf 3359063) (lf 891795194960723990)) (node (lf 1171597) (lf 1827027) (lf 1572928) (lf 1171597)) (node (lf 123158188507292) (lf 139104127639757) (lf 1071941932593037320) (lf 123158188507292)) (node (lf 31339772698647) (lf 3293443) (lf 891820488761327684) (lf 31339772698647))) (node (node (lf 13221666949) (lf 1613961) (lf 3211639) (lf 8781541981979301953572)) (node (lf 5838921751) (lf 1810637) (lf 100067235512366) (lf 5838921751)) (node (lf 11678310534) (lf 9224480056519836713138) (lf 747682759824424974) (lf 11678310534)) (node (lf 4362543157) (lf 3375389) (lf 675614714117668872) (lf 4362543157))) (node (node (lf 10134610055) (lf 7449747527) (lf 94568469331996) (lf 1108015258624950320)) (node (lf 5973155863) (lf 17114587351) (lf 117659958689846) (lf 5973155863)) (node (lf 846771849111306380) (lf 16577880247) (lf 1071941933398343700) (lf 846771849111306380)) (node (lf 4362575925) (lf 3227943) (lf 6051198666989325418510) (lf 4362575925))) (node (node (lf 9887797121270128132100) (lf 65426915254343) (lf 9371756724247253647390) (lf 1108016358136594512)) (node (lf 85837127663780156267462668) (lf 7852564517) (lf 138553498501216) (lf 85837127663780156267462668)) (node (lf 167129056133164) (lf 1139548161054703804) (lf 91269867700262) (lf 167129056133164)) (node (lf 1564735) (lf 3195205) (lf 828740402130911246) (lf 1564735)))) (node (node (node (lf 2483134469) (lf 106115624304824) (lf 3277145) (lf 9076861016248450646038)) (node (lf 1204243) (lf 1728667) (lf 2064508) (lf 1204243)) (node (lf 1315106070263537668) (lf 138554371817644) (lf 747682759690207244) (lf 1315106070263537668)) (node (lf 105015777091751) (lf 3178761) (lf 1071964473856475204) (lf 105015777091751))) (node (node (lf 1543577607) (lf 1679437) (lf 3449251) (lf 1071946878650286116)) (node (lf 84023517546408279781031942) (lf 16980353181) (lf 139649654702126) (lf 84023517546408279781031942)) (node (lf 11745452171) (lf 2007283) (lf 85221681266702) (lf 11745452171)) (node (lf 105565532897460) (lf 3490077) (lf 74772696662024) (lf 105565532897460))) (node (node (lf 13355901063) (lf 12322920488879407054918) (lf 9371765730346996776988) (lf 101160975990840)) (node (lf 5973155849) (lf 6510288977) (lf 112163071557696) (lf 5973155849)) (node (lf 26941189316623) (lf 2023669) (lf 1062934734277804054) (lf 26941189316623)) (node (lf 4094009373) (lf 3178801) (lf 6125057700878335901710) (lf 4094009373))) (node (node (lf 13758603405) (lf 65426780905495) (lf 117658348077086) (lf 13758603405)) (node (lf 10551960965571011592206) (lf 7449927719) (lf 698136016694919176) (lf 10551960965571011592206)) (node (lf 12282388627) (lf 8523800687) (lf 107762541953072) (lf 12282388627)) (node (lf 8523358271) (lf 3342661) (lf 1071934784022380558) (lf 8523358271))))) (node (node (node (node (lf 90119) (lf 12953575599) (lf 3342663) (lf 738671708118220820)) (node (lf 1171471) (lf 189122443157590) (lf 112161729380396) (lf 1171471)) (node (lf 8191210140077751713934) (lf 16040960235) (lf 85221278351368) (lf 8191210140077751713934)) (node (lf 103916265447573) (lf 8523849825) (lf 130852286480432) (lf 103916265447573))) (node (node (lf 10000343173) (lf 1679557) (lf 3408225) (lf 7305739405685070168100)) (node (lf 12147990677) (lf 6510321693) (lf 105564659515436) (lf 12147990677)) (node (lf 1368103) (lf 140203773485231) (lf 85221547048972) (lf 1368103)) (node (lf 100617327796375) (lf 3195149) (lf 129752774836304) (lf 100617327796375))) (node (node (lf 4764852231) (lf 100344827939109294114947084) (lf 3506557) (lf 891803991053746214)) (node (lf 963870386419851410) (lf 778327) (lf 9371864822732938641460) (lf 963870386419851410)) (node (lf 59926672416781) (lf 16980549813) (lf 747682760227078164) (lf 59926672416781)) (node (lf 1548443) (lf 3178789) (lf 8781289767206029213708) (lf 1548443))) (node (node (lf 1122439) (lf 1761491) (lf 138548935098396) (lf 1071964470836330564)) (node (lf 1302683) (lf 942183) (lf 139650862661696) (lf 1302683)) (node (lf 131404458746023) (lf 1040507) (lf 1130512369127571492) (lf 131404458746023)) (node (lf 16980123837) (lf 3506487) (lf 738668410120208398) (lf 16980123837)))) (node (node (node (lf 80273610948740) (lf 12819226783) (lf 3178833) (lf 738672807629848598)) (node (lf 11745222791) (lf 1810643) (lf 123157382692916) (lf 11745222791)) (node (lf 1581213) (lf 9224444023324234301610) (lf 85221278613512) (lf 1581213)) (node (lf 9002839869819446395028) (lf 3162371) (lf 101165472284728) (lf 9002839869819446395028))) (node (node (lf 11074117765) (lf 14362927238) (lf 3285391) (lf 891802891542118436)) (node (lf 3691175955) (lf 1843421) (lf 138550008840236) (lf 3691175955)) (node (lf 10847144912193109417990) (lf 17047609518) (lf 1098963530625744908) (lf 10847144912193109417990)) (node (lf 9076653869361651925142) (lf 3244303) (lf 1108015261108060268) (lf 9076653869361651925142))) (node (node (lf 10134560903) (lf 990904631520952460) (lf 86871887822876) (lf 9076861025044543668262)) (node (lf 5972877333) (lf 15101321431) (lf 139650057355316) (lf 5972877333)) (node (lf 130303739125925) (lf 13798700558169410289718) (lf 891797948303196180) (lf 130303739125925)) (node (lf 1466523) (lf 3326245) (lf 8781541968785162420236) (lf 1466523))) (node (node (lf 42333143932939) (lf 120960373522580) (lf 1294366) (lf 9076861042636729712710)) (node (lf 10478164980977407000588) (lf 7315693637) (lf 9372081008709192351820) (lf 10478164980977407000588)) (node (lf 1071961176664260750) (lf 2056427) (lf 882796796832153638) (lf 1071961176664260750)) (node (lf 12684992669) (lf 3408193) (lf 747675608838094862) (lf 12684992669)))) (node (node (node (lf 2483101701) (lf 4362543153) (lf 3408215) (lf 82469278318614)) (node (lf 1171593) (lf 1827019) (lf 1671244) (lf 1171593)) (node (lf 1351717) (lf 139104127639725) (lf 698136016963354636) (lf 1351717)) (node (lf 65424633159703) (lf 3350935) (lf 107762542051396) (lf 65424633159703))) (node (node (lf 13221798021) (lf 13289160840) (lf 3252619) (lf 9076689887159191650340)) (node (lf 30238650327059) (lf 2072797) (lf 105564793733166) (lf 30238650327059)) (node (lf 12215181446) (lf 2007157) (lf 85221681004558) (lf 12215181446)) (node (lf 106115288719541) (lf 3391773) (lf 6789077433839769534472) (lf 106115288719541))) (node (node (lf 11208351879) (lf 5436399631) (lf 95667980976156) (lf 7305793459875714990136)) (node (lf 3825377289) (lf 14967038111) (lf 123157516910646) (lf 3825377289)) (node (lf 1062952877763674276) (lf 17114783959) (lf 85222217875478) (lf 1062952877763674276)) (node (lf 4362575917) (lf 3309863) (lf 6051207674188580175886) (lf 4362575917))) (node (node (lf 11610988683) (lf 48934106488855) (lf 100066161770526) (lf 1108015258624950360)) (node (lf 12684861589) (lf 6778560549) (lf 139653010145376) (lf 12684861589)) (node (lf 3691421747) (lf 1139548161054572732) (lf 1062940781927301158) (lf 3691421747)) (node (lf 4362592311) (lf 3227973) (lf 882783597659455502) (lf 4362592311)))) (node (node (node (lf 4630618117) (lf 1613893) (lf 3359067) (lf 7305658340891777351716)) (node (lf 10134659219) (lf 1663131) (lf 2080894) (lf 10134659219)) (node (lf 10773348927599370608644) (lf 130307833036972) (lf 85221546786828) (lf 10773348927599370608644)) (node (lf 105015777091735) (lf 3211529) (lf 108862053679174) (lf 105015777091735))) (node (node (lf 2617319431) (lf 59928820162629) (lf 3187075) (lf 1098968476817162276)) (node (lf 118208171532435) (lf 6510338135) (lf 100067638165556) (lf 118208171532435)) (node (lf 15772016811) (lf 16443662517) (lf 1062934733740933134) (lf 15772016811)) (node (lf 1007679) (lf 3522845) (lf 9076861008551869251592) (lf 1007679))) (node (node (lf 13356032135) (lf 12322920488879407054862) (lf 105563585773596) (lf 1071957873766563896)) (node (lf 1261056277933637652) (lf 12986944728738600517712) (lf 117660629778496) (lf 1261056277933637652)) (node (lf 61026184060967) (lf 2023609) (lf 1071941933532561430) (lf 61026184060967)) (node (lf 8389107757) (lf 3211569) (lf 6789140487533087719438) (lf 8389107757))) (node (node (lf 13758734477) (lf 103367511432038939215151126) (lf 9371909846634584522782) (lf 13758734477)) (node (lf 10551960982613777399830) (lf 7986798663) (lf 698139315229851656) (lf 10551960982613777399830)) (node (lf 16308953267) (lf 1148555360443678942) (lf 108862053597232) (lf 16308953267)) (node (lf 4228309023) (lf 3162439) (lf 9076861011850404134926) (lf 4228309023))))) (node (node (node (node (lf 1161938600137375748) (lf 17114341567) (lf 3457357) (lf 891794095449096212)) (node (lf 3154370575) (lf 680011) (lf 123156845821996) (lf 3154370575)) (node (lf 1302685) (lf 15906726091) (lf 828747552714588168) (lf 1302685)) (node (lf 101716973625493) (lf 8523849793) (lf 134150821412912) (lf 101716973625493))) (node (node (lf 11074084997) (lf 13758931077) (lf 3490145) (lf 828752496758816804)) (node (lf 810733704834072708) (lf 8389369933) (lf 8265060173910305767468) (lf 810733704834072708)) (node (lf 1324087980348203014) (lf 17047609578) (lf 85221547114508) (lf 1324087980348203014)) (node (lf 135801968418983) (lf 3244301) (lf 130852286480464) (lf 135801968418983))) (node (node (lf 4764917767) (lf 100344827939107644646129676) (lf 3539325) (lf 91265371340838)) (node (lf 963870385950048390) (lf 6376054815) (lf 117659824472116) (lf 963870385950048390)) (node (lf 59926403915789) (lf 2023543) (lf 85222083657748) (lf 59926403915789)) (node (lf 1564851) (lf 3195173) (lf 7305649320498383061004) (lf 1564851))) (node (node (lf 1122437) (lf 1990867) (lf 139648446742556) (lf 9076861041537218084932)) (node (lf 1269907) (lf 1594336947366314084) (lf 117661435084876) (lf 1269907)) (node (lf 131403384938639) (lf 2072827) (lf 1062939682415673380) (lf 131403384938639)) (node (lf 12685058221) (lf 3359035) (lf 8781388847497343172622) (lf 12685058221)))) (node (node (node (lf 1089541) (lf 17114325167) (lf 3211601) (lf 82469278056470)) (node (lf 11745353871) (lf 1810635) (lf 1474612) (lf 11745353871)) (node (lf 1843357) (lf 1941613) (lf 85221278679048) (lf 1843357)) (node (lf 9002857885867424645268) (lf 3195139) (lf 101165472350264) (lf 9002857885867424645268))) (node (node (lf 13221601413) (lf 1630405) (lf 3482023) (lf 891802892078989348)) (node (lf 3691241495) (lf 15101305037) (lf 139649520484396) (lf 3691241495)) (node (lf 100617059360903) (lf 7986913395) (lf 738675560569667598) (lf 100617059360903)) (node (lf 35737953558581) (lf 3277079) (lf 1130538762238869612) (lf 35737953558581))) (node (node (lf 11208302727) (lf 1062970472097464460) (lf 112160655638556) (lf 108857020432432)) (node (lf 3825393673) (lf 17114603743) (lf 105565330604086) (lf 3825393673)) (node (lf 130304812884133) (lf 13798732086115580952630) (lf 85222083985428) (lf 130304812884133)) (node (lf 1400987) (lf 3162407) (lf 1071933684510752780) (lf 1400987))) (node (node (lf 42334217805837) (lf 134155184259220) (lf 94568603549726) (lf 135247849783376)) (node (lf 10478164998020038606868) (lf 7315693605) (lf 138552827412566) (lf 10478164998020038606868)) (node (lf 8781505959233624260750) (lf 114852565098911132447113276) (lf 891803996086911014) (lf 8781505959233624260750)) (node (lf 16980091053) (lf 3547567) (lf 8781397854696597929998) (lf 16980091053)))) (node (node (node (lf 4630585349) (lf 11806208975238779568176) (lf 3178841) (lf 1071939182068891670)) (node (lf 1155209) (lf 1826971) (lf 1753174) (lf 1155209)) (node (lf 1315079681447600132) (lf 139104127393965) (lf 698139315498287116) (lf 1315079681447600132)) (node (lf 93696104730989123407855638) (lf 3482023) (lf 107762542116932) (lf 93696104730989123407855638))) (node (node (lf 1105927) (lf 630859) (lf 3277175) (lf 90165859713060)) (node (lf 47832446984211) (lf 1810589) (lf 117659421818926) (lf 47832446984211)) (node (lf 3154485291) (lf 1675407238955417700) (lf 882790748645785614) (lf 3154485291)) (node (lf 12953526455) (lf 3440925) (lf 675614716802023432) (lf 12953526455))) (node (node (lf 13355835527) (lf 7449747471) (lf 98966515908636) (lf 8781532985775163473976)) (node (lf 5972860937) (lf 17114587295) (lf 138550679928886) (lf 5972860937)) (node (lf 1062952877763674252) (lf 17114783927) (lf 891797948437413910) (lf 1062952877763674252)) (node (lf 4362575901) (lf 3326247) (lf 675618014800035854) (lf 4362575901))) (node (node (lf 11610988677) (lf 65426915254295) (lf 105563719991326) (lf 9076870070726705397868)) (node (lf 8117414155484147122316) (lf 7986864231) (lf 139654889193596) (lf 8117414155484147122316)) (node (lf 12282405043) (lf 1139548160517701820) (lf 1071947981182058534) (lf 12282405043)) (node (lf 4362592303) (lf 3260741) (lf 891790796914212878) (lf 4362592303)))) (node (node (node (lf 4630683653) (lf 178125984538628) (lf 3391835) (lf 747687703466000420)) (node (lf 1220629) (lf 9224371956932425629850) (lf 7084360466799689891884) (lf 1220629)) (node (lf 99517413499013) (lf 138554371571884) (lf 828747552983023628) (lf 99517413499013)) (node (lf 101717107859607) (lf 3227913) (lf 1062958374113345606) (lf 101717107859607))) (node (node (lf 4764803079) (lf 44535388872717) (lf 3219847) (lf 1107975676206120996)) (node (lf 118208171532423) (lf 794719) (lf 9371765743541136310324) (lf 118208171532423)) (node (lf 1417261) (lf 2072821) (lf 1071941932995690510) (lf 1417261)) (node (lf 94905178124558540946620442) (lf 3359007) (lf 6051171644292049518604) (lf 94905178124558540946620442))) (node (node (lf 7305658333200028598407) (lf 6510223437) (lf 9298077833243826683932) (lf 1098979471933440056)) (node (lf 237595) (lf 15101313244) (lf 9298122889031309770816) (lf 237595)) (node (lf 61026184060943) (lf 2007225) (lf 747687708499165220) (lf 61026184060943)) (node (lf 8389107741) (lf 3244337) (lf 7231862345302922264590) (lf 8389107741))) (node (node (lf 95118293049477) (lf 1108007568553951430) (lf 138549069316126) (lf 95118293049477)) (node (lf 10551960982613777399822) (lf 7986798631) (lf 698140414741495816) (lf 10551960982613777399822)) (node (lf 1482805) (lf 1148555360443678910) (lf 10402529328) (lf 1482805)) (node (lf 4228243487) (lf 3211591) (lf 6789077440436839301140) (lf 4228243487))))))
set_option maxRecDepth 524288 in
private def p12125 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5f4133440f82c607421f7c22d07dd10360df804f0459079e118862e837f06fc2f281bf000208c42f081e705b608cc2ef80970b7e007411f8261081e103434386a50d761b042f4835b0bd506fe0008255037e08c430e440785da01a400e814500e61a3411041bf8002019411882330c5218bc310815b0086025c2e38069003a08fc0df860b05b60984207840d0d0e0e440ca867b0442022417080b5025906fe2e3823f003a01a410f83f1032a001c0df8088880b0b6408941bf813606fa201c2ad04d90ff614982de87e709d413b863487df095c12a863287d30b5c08243e7859e0b7a1f1c5630aca0a7a1edc23f044106ae0d5821a87af18bc06c8602868b095412985e681df0d9c1a240df81be03ba07fc0e101fd0dbe1b1836e81e3037c07840f381be03ca075c0df01d503b606f80ec835f06bc33e40fd81c203f207dc0e101f50ef61f783bc879f10a421343a387d20e8a095c42102550ebe2178406871b110c1c6428988920a221d4c44907c50e962168436874310d42084393887e0e92003c43d000d0a2620e8288871b107c1444007871a001a095c393000d0126024812a84cf0dac133438f85de1aba1bbc36706ed0e0e16484f486670dac199437d86d20df21c0c369070103de07180f6861b0db4186437586ce0dd21b9c36706e50dc61b38370820b039408241a180b206821a7c0590d350d2e1b4838283cf011402485da8313062435c41998412079a0b2c04f0d52058c0b281988353013c3694199826a06640e841a1835204d2098c1a102610d263408216866f09d411542e7833e0b9a171c4210742018a134c3a102e610841f041bf81f2030a0cac43d0751031e1ed8172803311241f381be80030064000805b00a2183413485b88003006401b862d018e0004026804f0c1a187c180835d06be18dc31f863d04ea1b041978195069d000600c80c70c5a16e4171861f06020d741af86370c7e18f43678273065e100c2108439069a0654306862300a6178c01b86c5079e10f41cd8063000218da171c5b900b21a5a134c0d10c6d031e31680370c4e031c026804f0c1a187c180863704ea09a2063c627069616e200cc0c70b7208c406385b90c5a00641ae835f0c6e18fc31e82fd04e60cbc171860d0d36187c02486c107fe100c1fe843f084210f42188439082e0d24119862b05e20cdc1c2828485c70bf4023842b0806108421c834d0322065409a861e803318b41c782330c6e18ac171861f012e172404a86230032178a171c135032206a431f82fd04e6025c2e4801d012a178c02286c107fe100c21f842107e610e4172834d05c60884121863b0c7109a60c98268871f183431b80d30c4d0066180804902b601a409483af07a20f5c07c843f07d20e3c202822b04e21ac4061860501360064003426984d208aa1edc3db079d0d3e20186c9069909a609586bf0805040608080c4818f09a436186cb0c3e0d2c313835f018e18f4178834e8d871b0c31b46d7864e1b461a882ea8d9f00fc36046c9884210e2134c2690c6e0d2c31386c90c3e00f4367839d087e0fcc11786d10c551b56182831c8da7068409a46d1802e088a361c35d0d851b1e182832a8d2f1b1c31b463b86f20dec34b863a8d9f018c00b834e8d9b0ed41e0434f845e18aa1a5c0db0c6d0b961a782e5069504ae180812a8d8b056c09442698d8a1b2c30f835d018d040e0ac8090818f18b41808637007e18fc360840307fa108421e83d5073604ac0318191032a035c00b860d0c0a18ac04e80c1018e040c134827e8d9718dc36286c98d361b1e068860c8d8b18dc361c0db0c4d1b0617e827304551afe21083d480070a54125400180b2187c02d862d0602014c2f180030002056c1d7812901f20f5c1f48405045609c413980c5034618fa35ec15d02511aee17882228d7303d435946b784ca0a02215c2fd04f608aa1e9c42107410ebe0ad8129075b02241e984350759063e21683ae831b063c0e1818c85cf017409a40c985ce0d24215843f08650316064800b01891ad61ab837e8d67027405343d9885e0f62358c09d01851abe00d81470231099e13383328d5b07140e781528d5719ec1cd46a9809e04ca1e3c063078e10fc1ce43df886a0f7a1edc43d07b51a9e03183fd087a0e6a352c43d07f91a8e148829d04991a860b4832a868b0d141ba438385ae08441c1469f85660894126469d81c207f405780fc89eb03840ff808701fd13ce1b483510701138627084f5070e13ca1bbc2b906ed0cc61b3837506620baa1c8c00707220e3a21dc36906a20e041498332876310ec1d8469b833e04d21bfc20b06fd1a660be81d08d2b0acc1274541806a003229fc5410a7e0a7a1fcc42107f10f3621f83c6872b0e541e6441b885a106a1e1c20504350efe34a83be872f0e5c1e14697860a0c9a060c09d01811a5622484228d2704e40b64691856609b2347c2af04991a361fa83a7886a0e9a204c44908111a2e0f5868986ce0dda343c43f07e5104e224841288170ed42124397872e102a342c3f908420f2a20cc3f3087e10621bfc36906fd1116182831a85d30ba4193439987321112341c13902ad05be042816e8cfb07d433e468187da0ed622183b483cf05dc09c81e703a119fe06f82ab01dd19f60ba81968cf710f41e744418886110233cc3eb077711241df41ab838606aa1ccc3990775) (ReplayFast.packedGroup 6 0x7e00d801f060a0a740e781c50522054c1178026803f007c2818025039e072c0b5851302ba08bc28684f9053a0a441268509047e122216dc1cd05360c14175835f06ba0cca00fc02500360a74148801f0a3600f4117824d047a1484031839d07361a1c33d82fb0a560c1418c86bb05d60ce4296401f804a006c14e81c5052208bc126801f060a0c64130c2eb031f0ce41ba401f8022039c074818f001a00c4130803d00c60e741cd86870cf60bec2d3859b0aa608fc00f4261831e03a4073800d006209462a280d70ae5063e00882510ae215b42af818f0d0a0b92128c011007a018c1ce839b079a19ec17d8569031e166a121c2590a6509060b58428847b004400b8520844f00540088518844300fc35386ce83070e7c1ef81830049051e113800c828700cc35940c1807e08aa039c30505d5009607380e9004a003201ac33f06e900a60b58090804b16040a1857b0a3a0094282857f0052003c07280310ac20b941fd83a300c6036c068803d0af21554060856a8053035c2a3402582860092013c24d0639006e213801b0b061474013857b006a15840a380290a0a003c1c783c907960e9c1e9857f048201cc0028062828700a428280330441009e00d851d0b06109c0a181470ac2009c01885050443151c06b858082870a4414e821d04a2006c28e8583048607140e781570909006e213801b0286019c28841438036109c11085990a52003c11e85670062050a11ec18f07960fe417285a4844300a401985110287154406b85aa8037109c03384270036050c2878145038a073c0ab829d052e0a44127850d04820b7c16d84a6828713e40148025804a0a4414d826c8037006c213800f01ce03a429281430a82148411e82ed04420fd41d0826105b6149a0a1c01b00c2109c00781430a320bbc210814302321462218c03f01d2039404881670a3606fe18081be88430f241ef818382e6056421480988037109c007843105de108400782ef00360f241d38145030600140398241047a08bc2ce4431828a07140e78157053a0a44218824f000209042424431828a07140e78157053a039c14880e90a82094411e8484885f153406a858a885b057c0b94143885a050c294442d828205142b3442981d2039404841bf81d203940488159037d08f62148241047a1482214c52504861652213c0e701d20032210c03f0305050e0a1851881f702c407d441f856a106e0f580ee869b01bc078407784be0a8403780f1069a01da185c36d06160a7a207c2a5030104ee09d816c80ef0a8403b440d845a08d2203c2b7067e09160f8837483ab0aec122414983aa05c40a44401841e067e1aa82d30701052609b81488183067c02c80c087330d5c1c040f3854e0e6407942a786220a9c1b7424583e21a2203bc237048901d603b807500190fbe02a816c872f08dc12e4395872e09720c0c0a101bd052e0c0814a869b0ebc1dc418f85ea006a0c4c0270241060e1e3801a82cb02cc02441018ca6060c2de81650312058c326803d031e190400a8063073a0f3408083950ba2006c17a834c866f084416b8380820319b40b2818902c6193418081830b7a063c3208015007a19d4031839b0cf61a94024822b066e0644138861b020206221cac093031106961678380831f06943048031030616f41ca818e82c701540b14189830616f42fe80390802199c00b8063073a1a1c0c482e1044506260c185bd0bfa00e42008667002e018c1cd867b03120fbc32644018bfa08bc33682550ce10fde009822287df1b1432942e385c60f520c4c1890cc20d3c1f743f380620e521f7c61b03060fbc2de4189830606242de43ef81a219d21edc3df02e50f5e008803900c50e960088062833308ec1104187830e029a0b2c67702ca19b4129867082cb060c2de8165007600f430d81990c9905960b281a50c1105960c185bd02ca005c1a6c22f0ccd05963298677069a19c402b81830b7a018c1ce839b0d0e19ec17d864d02ca0e942e8416582ca00c4019864105ca199a0b2c5af0b5a08bc33382e502ca190217dc2fb0d790e96049834d869a17f21cac18702450d3633b82570ce10d1611d830d85ea0882172c2f507b5087e11c830c84330fec1d1806283cf0bec01e8161037f018c3558128834b060c2de80d70ce906660c185bd069e063e330818981b619d200dc01b028204620c1c2310ce219b412a80950bf9046e01082f50446060c1fd839502350616342822282cb04d409981230332048200fc01f043d058e0b38132808f011c19b40bb86720baa04ec163037e000420685e1013a175402385e504ea06240d485eb085610040c7841b068a14c4297804f02ca04d40c880cd0ba6009405d40f58136029a05dc185043203d4053828501360b6405d80f9022506260b1809d0baa179406985dc813b058c20685e10a6214bc0df804f0342025c2f585bf05fa17941398233069e04cc09a85df0bba064410481a5003a019c0f385e901b2174c04e8189081d079e19786bb069a0e941fb4163800209540b1409d809e009404e816d027600320b1c1bf009e025c09a8191026608cc118800103ce18a42e3823f003a0fbc0b18621080e18c4182832706f20d5c31a83d70c160fcc1728433083b1a1c10f43d7809e15942b18133026a08241a781a50c4a07441eb80f5004a1acc0cc81eb0635105e101821a8823)) (q (ReplayFast.packedGroup 6 0x15dc0b2855c805f0be41808576805b0c141758327052e072c279401f8afe006c00f857d00c2160411a802d000a094c2c2830504aa0cac0468534805b006c007801f0afa00fc07180e901320924041813f02a215840318221073a16241e6811905e60d6c2c3401f8b0200b402d801e805b003c213401f81a21552007c009000a00ac00f8547005a1584017857b0036003c023811b0af1003e00f8009000a003c00d856b009e16140f380930a69013e00480810009011e369804e803f00240e781cb003e011c05c816d026502e600480930009011e00480050102006a00fc04701720024002801b010200242b78577003e090a023c0b90012001400d804701030c14040805d860a0714148805d064d011e092800f0012007c01d803d024a018c1cd867b05f6011c06040b980120014063803d005a00ac017800f003602e4064854300c6012c1ce839b027e1a1c33d830d05f608ec36a8552819300f40078063073a0e6c343867b05f60fdc016801b05c20bd4094856902b20714148830506520174040c31901020c6a05cc0b90a95031e06480c700a2035c06a858e80a30a6c004801b052e0142063c009000a032400d802b052e0a6c2a780db0a9201461a782db00a2031a064c009000a00ac12840b981ae165a05bc2f5002e038c074806300960e7409f86870332020a01cc039012614e204cc0e301d2026205ac2490b2901b607180e90a6e01b42974099801e005c00a857b0ac201b612481510105017e0e2829100bb0cc414b81cb0701009e02b8098804714ec2ac85250ae2009c008806902b6008a013c06307ae009a02cc3050dad0126016804880a3073c0e5813107de1b4a027c2db0b0a0d3c2aa81cd05361624081835f05ee0dec2be8587066609ec19782f301920c0c175404982a20482012c0650049006e00d85a4804702d41cd401b8036008c117859e8063039c074805d0019008e0248050803700c42b3859905ea0084148829d0496012429e801b0a52038c07480230a2200e4031804b073a04fc343808300560fdc2a84023839e071407180e900460554041404b85ea00841e381188063006c29480e701d200b4006803100b2156a018c04b006202a4024804f0a790166025859f00a6014612a853c809f0214032805e809700dc018857500a2015c02d85110a7a156c1178599002e160c0ad8063073619ec094812705fe064c2d6835d0b2100c6025804f00b2156c288803107e6032c2a8404b803614a401684268093006c0498528803701ac08a853d022e012c28881150a7a01ac00d8011007a018c1cd86a50cf60e7414e829100d6093c07180e500ae014c2cf855b0602012411580b9016e11ac225806d0721045e2ba80550009012e08a853d00d6012a08ac06b022a144412a859f00a2006a08ac08500d6018404c4103869e0a5c14d805d0da6031e140822c816b065433d8127011202d4003404b8096006a060c57f0b4e024617d857080e300ec12b804784aa168201dc29d052e0a4414d853b0a7e094c29c4031819e1642014c0050012141401484fb00aa07140e7803102ae144427c814500ae142c281805309fe039423481210a020e3c1e2867b015e0122019c15d018e0bea018c50d000a00a427d80570a16094c2898305011a0caa014c0850131009e07380e30026089c0c38516800b0014012c067084d007e0e781cb048100160e781cb01d203940128029003e0014286859d022a00942d382f9007e04d4031839b0d4a03041388027006206842ac80470b4500c607381cb039a039406181ac804f0d3c3698559085616a2012c01b060a007c19580050a1a167401f8115039e072c0128169037e15c2012c01b060a0cac0b38098800b040c08a8027003e006c0028025047e148c01d811e804b164c01f825304aa166c29b83050656059c0df856c800b009c0818115004a08ec00f801b053a073c07381c5052e0a4414d80e90a82054c36a811f01220f8c2d0814100620f741f08393079a0f4c08b8063000a01c400680a100661532048c29d052e0a4414d80e901ca00fc12982550ad214fc0a0809100c60564134411f823e148a08ac0e701d2089c2a0823c8207009c11d801f0036073c07381c501d213e4285823f0a1215040a986d50205009e14e80e7052203a401381150a0215041268494822b07140e7811502a6009c00d801f053a051c34f86d4828f142c081c2530a2500a60148098806303a4072842d02e6040c29c4027803e009c0188522823f094c295403181ce03a401885190a8208f4129852b0077095421885148063006c0e781c5022a054c12982610a55009e0138031038a073c08a815301ce03a424281470d4500c600f801b053a073c0e2829705220a6c018815307c6094c1364031804e007c14e80e7052203a42a0824d007603a407380e3090a113c0068031023e1534050848a807700fc01380110306018a013c027073a00940a0813f0022006c00f803b04a605ac136c56904c30c1418d81c5052209820b5c253027e004414e80e7052203a42a0824d0daa10742cd403b8282039c07485630a8210742c94027804a050409f801f074a00fc01e803b0ade158c2ab8121069e00c4217401f803e0a5c14d822f004e0b9c36982810819009e0e281cb04360a4414b82df01c60394089401f81ce0a4414d80e9003e1504006803104d9) (ReplayFast.packedGroup 6 0x21c00741e783ce07a61c4838b09ed079e272838509c5076e1c584e8839f12040e6c38508fd07160f7803482f705ec00641bf89ba0e2427841b5870e13c20d5c1e300f905f61c584dc82a7131c0658462822f1a0c0a9807302fa045a0d0c38509dd046e0dc811a83270b0412f82370706021c191839480af0d0c02b4129868604a2041c083077105de187806c814707540f8817700ee0c140514169844a03fc1264071815201c20a6c23905d504be16686b681cf075c0d983490055020e1d78246809300ac024808280c30c44080403d80de00f4014405983ca01da01fc29505261a7c01f80588003082409c8169025e0d9c0f7800100ea039c030400183de0d9c104813900021a640c94117822e0532079c2a901e5048e156812280430bd40104197832e1162031c1b700c502661b3809881bf075c15480de827b028409e416185861a720afc16102be190a0ccc2ad05bd05d61fe826e81230b4c048408382ea020a09ec0550099037609e80dc832b07ec0fb84d9032a12ca0cbc10d099e043c26a838b080e135a0cac109099e041c22c8195066e0d542694195832a053c26a41958716135c0ca80cb083e12f20cac3b30776031c23a833706960d4402e41938d2601ce0398682828709bc0a1826a81470aec0ea80a30639063e1588122829f0ab41f3414d829a053c0e84187855a03f416f8293028609ba0c1c493093a0e1c24d4181892605e61c5849a814707bc0518689062a0baa05dc2c301760b720bbc2d306aa0df2079c1df00de03ca0b9c2cf06f905b61008014807300e4063413583c204d206ac0d50c01059e152816682cb0a0c0b280c682d708440cf416785ba102c0654165877e0b720aac1ff01ed05460f08147840e051a0a4c1e1028f06e410d4145870608dc043825f072900ce03d8032827f081c0cf411b8436071c08d4135836a105a094c1e1025104c615c841a825305dc0da818a824f049c12c82530bd9049e32482550bdd0496166827e82470b3416f412183c60f0a08ac1e10229047e182830902d9047624e83850935046e1a1818a82330854249411786da0dac175411583720f0a077c1eb056203ba010c0210239041605981ae82070e2426640ff85320a3c13540fd855a0ff413540fb809a1b3407e40f780561b3400a40e980da0cdc18986d081bb0c4c10f40d183b2037a065c1d9081d00060e78001061e07140ab40b98172108a064c2c105860af423e40c783f20052019c1e90065030615182a50542117a00fc1dd003d02ee1df80fc81730eec34e407f86760baa036c2b500d9006e15b81ed00fe006a05bc1e500fb080c03e40b583ca00d2052c35906c1028e0f7818e813307bc0e8409186aa1ada041c1b1032d0206187833506dd00460f7801080fb06dc10d4035856a00d203bc2b906ee0dd418980ba80e3070c0d6406d867e0dc2031c20306ae06aa02ac055076d01860bd81d080bf0cec133404b8556077c025801280bb0c94175405b8596080407e4059844a1a4202bc26505660894135405587620372029c20b0731014616a8104809f0b14204841304ba0a1c13e404b877a012a026c1df0cfd012e223836e80930ea41d9404786ae0cda019c2b7006500fe04f806b01d500f60a483d9077100de1598036807705e419e843a807319e410b4037844a092a019c0a501ed00c61a982ea805f076c03b402d858e03ea015c1d9030100a60ed801e8027077c0094027809a1ac2012c1dd054d008e15d8244803f0aa41a6401b814603da00bc34304dd005616380b101f9004e15580f080230c5c1bb400f85920e041be81f306420e5407f400584220fa2000c01b039e072c0008025000a13ec286800f02d2095c3638512801f000401280290036003c285822f0a1200c4024802b0a0213f408d80510a0d003e01280010a1a001412a84fa800b0004012809300510006000801f001e006c0028011002601242b180150046168401380170b25009e00d80e701c603a4124800d010600dc02a813f00c614e41cf815f07b5008e0088001003600140248563001e0c1400b8593049200fa00bc039016d004e002801b00920044000856f007a007c002801b0ac60054031839b0cf60bec2d083050126073c0e586a08023003c07480e7001a001400d822f001e00c400f81cf039600dc02b81690d8e012400980110b2a030400b82e28027038c07485690b3600540258063027e0e7404186870689004607180e9002204fc041823b00260bec1ea83d300c6095c00b85368027157c2b6801504320c32008c0330abe012c2b64005801e007c0008005002200dc2ce803100b6015c2ac8023019e1632008c00500c2009c00280370002007c00d8523005a0044031839b0cf600dc2d082fb0ade01540384001805e00440098001044e145c1f9852701b6147a000c01b001e00bc00a801700760004049825500d900fe193803f063100ee00d800f005e005c07180e902a2020c12480b504aa024c29b402f808e00bc1148093007601c412c85a6808f00bc00d8305008e0c6403e831a808f017400d403f860a017a017c01b001e00bc18282eb039a0a6c02c8333067a0ce409186ad063500be00f802f053a0a5c148829b007e14fc12a85a6807f094c12c853a805f00fc031839b0cf6001402a802f04a60242017c03f00c60e6c352800500aa00bc11580530cf6))) (q (q (ReplayFast.packedGroup 6 0x7e401c404d808e039a024c14d0d29003603380650019002600480a6805f022c09d402d841e01dc0e1802d00ba0374175402d867210ea015c2ad04dd008e1aa8172803706c400d401f8002125200dc0550055001600084eb000200141c484da800b02d40fd8001800a041c00284070002003c002838b00360a8423f825f0145006e20384ee800b003c000801b0716007c0028023083e05e2011c283057a0cdc1a382a1008e008c0168457032e02cc0d783e5079e0202016c25f05060af40e2805a8047119426584d703ea0232002c00f0002006c00f8337068e0d2c190838b09de011c269802f083e118c1508153098e0ecc0248409015200140428164803f01d4000401b84260b640df80e7080e084c16c80e70712119c00d841f0999006e14182bd04be059a00cc1b303a6085a000c019020e000200cc01b00320a84007845d09ba129415e8283003d006e0e2801a803f00a41da8425009d006e0c080198212000600f810d08ee006400f801b021a07540f880e3001e000418e8309060a137401180b105060b0c1b482a105ba02ec21180a503e607fc1dd837f03a212d401681a702dd000600f801b021a003c26e82a1004602c414180bb03fe07f425a8001099d006e00c801f021a11dc007802501620a0c15e82a109c6006c18f84a506220134052804f80460b72026c3570d6a01cc080401b8032007c0868477001e009405882830542006c26781fd004602ea00dc2bd05421ad4011832105ba01340a28423096a013c042801a803f0b6400f80b50225007e00c801f080900960be84de803f009418f800f003e0a0c15e82a100c206541da84250103097c16e4061803e097c030407386420132030c28305420af416e8207014a0d5c35a832102920a0c15082bd05ba10941da80b100e6016c229804d00c1016e15082dd084a0ed40b3802909410096007801f050606ac0a88025089a11fc238807908e9009614182a10162097c05d81ff03fa12cc0cb81150101007e103847b011e00942778463003e12aa012c3b3077a0eec223805b06ae06dc1b0833509de0094255408f88f606ac0a4805b0d9a054a02dc2c30d3a134a00cc019080e003c00c80b9011e016c05a84e480b7016c150816d07820ed405a841f02ee117205cc1c5003101560508054811f02d40df405b816a016a00cc2d901ce0434007808f0192006204cc467070a119200cc1cf01620a0c150801904be0b7405d842504020ed42338029095d00660e780b105060b6407382a103c6097c05d81f300fa052405d82010031023e0d084f0809b038415e82a1046e097c16e80bb084606f4204804c80f302cc03c408d8166012203cc1b10279006616e80bb003207f422d407584261012039c4cb0196119200cc425076a00ac00c8472809b096c13c8288801f0134007840100e60e242754073809a136c026813f09d601341c281da80a305ac073404d809a003c106808f00a202fc05e8107011a0b6420080e700f21a4c03a81ef05d201ca046c109009901e61b382d501ca099415a833f053e050c3458307063901c6257838909490136007840100e2013416c840701cd006e10480e303da04e403c81170d25000610480e30272000404c801b011602340bd4071809a101202dc47707121202026c10d001e013409f805b016a0734241405b80b602d4232405b816a081409f84f70586052426580cb07660eec34e805b00e2135a052c423084a0eec1da869d03810206161816705ba02e425e404d801e081409f83850902052426684670586028406583b307761a7426c81b7024212bc079833501490066211842507760ed434e802b097d003e007813f001e02d400c804b89760e1425c40198032003c08680c08033003c05a80190326003c09f84ed021a11840af81ff05860134268869d015e0f0407d83b50142012c0f084c4809b080c1ac81b700fa04d40e181ad0989012e065804d098a027c08d40198326003c09f80190212120200cc00f027e064c04084f703fe0b0c07084af026e0434233802900320ecc26683bb026a1a7426c401983ba0c441b1802900de0ecc1dc804b00320f640a5408183fe04fc27b81e300fa0b0c26c869d015e0f041da844102ae06e40a481c703920434040846682af1334015815c8103077c07d8013013e01ac0c5808102ad06b60d680a1015203ea0a2c2c30289064e0c98385001e076e05a84e88327003c05a800f032604240e640c1816a0302038c1b700fa0d64038415f821211e20aec10d08cd056e0ad815f0be205742f641c1832e00a4251419588de00a4226415b8ca219240ad85fa82d30acc0b4416584be082a073c1e709c1028e1638164807b05c4073402f83ea0652007c00f005e076c017800f071200d4275400f84be003a017c00f0047097c26d400f801e008c1c584b900460e2400780a30975008e25a800f805e070401181e700460e2c23f835505a6003c2744023871200d4275833f038a01b401184af061e00f423341c18382079c01782d306aa11dc00784da8383101c10a4035833e070401a40a3805e028c2024215805e10120bbc0290056127a017c21502ee0e240b584eb02ee05ac0838389038a119c01784ae82ef05dc10ac16b03cd05de08384db08ba0714252802f82ee00ba105c2bf072d000e145800283f70e1427440d38b76034c2d9400f846e) (ReplayFast.packedGroup 6 0x172c0078259007e173a000c2330026014400c8095000e17cc2fc801d004a00cc1f98027013a008c17a8000800f019c00e8025001e0254018803300ca00640348057001a193c3348659005a184c02080cd0c0e0fcc04e82f50282088c01083f102fe03d4003402d818603141a781a301360644322866b00860bfc016402580260064138803500aa196c1ad865f05e20002006c00f0032003412c803f0cb900360198011001a03140dd841f00360d74012800a801b019404a800f00ae01a400e804b009e04cc0d4819b004a00fc022802f001a026c1c883ff0456096417e8672809f01a400e803f024e0114180804f04b2185a02bc159026600fc0ad404b8322011404a803300ca030c1a7819d0346026c025839100b2015c0ac832d02b5016618082fd0c95015e1e883ff025a08ac32382730c950156009835d0069009e01b80268093004c3484019803600440c18013006200f4008833f083e09ac02482330232006200ac21d0029014e04f80a10006004c00b403f80a61b54036803e80a7071401fc0110036060a000c0010832088a010c2f5030a008201dc03f0075013e02980ab015a013a029c12b07220f541d5812d015e0222016c39107a204b2007c02d001d0146201800e805700ac00740138026003a026c199001d012e0d2800e8093061c007404781fa003a01fc2cd001d00f6156800e80770b7c0074039855e003a01bc123001d00d6092800e8067042c0074031821e003a016c2af04660b7c04b82950d1d008e01185f8804b016c028827704e6184a011c5f704ea175a00fc387001e0b4423f800b018e0f041da828b0526043c23281d7007e125406f809f0142005c001400b89ba06d427740098016002200dc14f001d006606980db019e183a00ac2a9010603b2009c28d07f90046088800e800b001400a846e800b12ac00882c70032114c00284a503f202c4009800301de12b407d82ad0686027c0ba400580220064009800303c206e400281f30435001600880190026000c07784ad037212ac0588453058e03e407d809f02520d0c062818d0312001200cc10f0021005608580108027114c050817f002612ac00a84af04020b2c00c80fb031e12b200cc0a9015e04bc1ac84a2802b099416682ad0046067c04881cb02860c2c03f4013855a004c1f384ae802702c4163845301420764100816d01ee03ec1e082a9095a0ed4254833f01d601ac0b44005800a018406d80d90b6100162da861101ae17fa001c0130006042c23840038026000c09184c68007004c156800508ae000c26081d703f200541e083b50036133400c84a10052130c01f82de80370f9c0094019838a0e1c265400180020a12009c001091900460008486801f000424c40058002043c2644003800204442644001800600140008011001e00cc02c80248023000400881e500fa0424086845108da0a9405080d107660eec0b0849080230474002c001027e000e00184968003124c0028001006a0602000c0030002015c2634001800606fc0c080130002139c0168011096e12ac0fb817100320fb41da80cb080e118a009c4dd0007004c00180b50239004e0018493000b0e2424e4003800a004c1078075057a007c084814908ae0124238802d0996077c00d84bd0d6a014c0d5806302c6000a00dc2a500621a72009c0050026006c00f403187820ed4078806b00e5006e00d86b506ae01f40e1805f00b9006e00d8490803f00140c0802d003d004e03a8450800b001405a80310026009403a803101320a94025800502aa04240e740318062001405b8005006206ac35a844500a60a5401b801e806300c4009848e8063001403a8039096602d40184039807201d401d401b854a006a01dc451054a0554236403982120012018c4b908aa0a0c03c40058026013403a8031071200e4152803b000a12ec081801103ee00f4038403b880a03a400f401b8506006a01cc01308aa119c22b81f703a6007c0d980110076006401c83eb089a0ea40238337032e0d1c08240318026013403a84c108ba0a0c00f82a50036133c19f806d062600c420882ea809b01d416c8077054a004c14180550972132c00d8155009a135a02ac283054a0b641c584b50982006c0aa84cf009b013402a407788ba0e2c232401b8166006a03ac01f00f601ce34f8225047201fc07f401382fe004a000c23b0001016e30c866f04ea19aa01dc07508a900ce00f803302fe004c01d8115080900ee0bf80130212107c10681e7069600ec02e40518c2a09ec3344003844a000c08f831a809f0eb4096401380b604d402b805b002601440a88271018a013c00f81cf01620a0c04383430bb2024c0b4406181aa16da02dc013080a00cc00f405780b6015c02781e109de0e140a384f080b7015c26e838b009e13ba02bc057001d015623b838b08fd01462588051009e05440254051896a013c03040138212004a024c0010985004e009805b0981009626683850995004e02a805b008e042403b8107003e0b5c10880e505b2014422e802506960cdc01d86c7068e0cac159830b04c6138c14182bd099e02cc13e8415076a004c035804880ab015408481e680b7007c04080e900e6016a040c10300e701cc0bc807783d60d041b986c7069501d60b8845280e701540f44061871612e202dc38b099501560988004809f106c15c801e8073)) (q (ReplayFast.packedGroup 3 0x14008803709b9001601b800500021254004801b09e2031c1e083b5000e037a002c03700021254154800903f2001407b8003083e0de4008801f009900161bc8001092a004401e800b00da004c0e2833f061e00ac1358005046e027c00a4009806611b2000c22500020d0c0234001844a00e4018800100760124004840c800308c4000400580de0012003c03d00a500060078001000e003411f8494801b00040078095012e00342e08253007e1712006c25504ae00fc2e640078002003c119800700321954129803f0cad001e119835f008d000611980010cc608cc04a85f5001e096401f86648003025c00080950b86) (q (ReplayFast.packedGroup 1 0x114400480e100020044002800701620b1c00d849509ca0aa411b8365040205b407b83c100060ed41c6802904c612940e284e301f6027c01e8016800f) (ReplayFast.packedGroup 0 0x62)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12125 : (runProg 5 (evenMask 217) (s12125,get4 s12125 0) p12125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h56 h64 h72 h80 h88 h100 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u124 (R u116 (R u100 Z2662 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2668 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2671 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2674 100) 116) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have u106 := (R (R (R (R (R Z5399 u20 20) u42 42) u56 56) u84 84) u120 120)
  have u108 := (R u124 (R u106 (R u100 Z2282 100) 106) 124)
  have good : Claims4 f s12125 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u29 Z1569 29),Z3647,(R Z7181 u108 108)⟩,⟨Z292,(R Z2238 u108 108),(R (R Z5309 u56 56) u120 120),Z292⟩,⟨(R u80 Z755 80),(R u49 Z2591 49),Z5974,(R u80 Z755 80)⟩,⟨Z1316,(R Z3260 u128 128),(R (R Z6466 u88 88) u108 108),Z1316⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1735 u33 33) u36 36),Z3756,(R Z7503 u88 88)⟩,⟨(R u12 Z471 12),(R u45 Z2331 45),(R (R Z5439 u56 56) u120 120),(R u12 Z471 12)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2787,Z6062,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨Z1395,Z3357,Z6586,Z1395⟩⟩,⟨⟨(R u1 Z99 1),Z1940,Z3874,Z7559⟩,⟨(R Z559 u76 76),(R u45 Z2385 45),(R (R Z5604 u56 56) u120 120),(R Z559 u76 76)⟩,⟨Z1107,(R u124 Z2985 124),Z6156,Z1107⟩,⟨(R u93 Z1484 93),Z3462,Z6892,(R u93 Z1484 93)⟩⟩,⟨⟨Z141,(R (R (R Z2056 u8 8) u36 36) u56 56),Z5164,Z7725⟩,⟨(R u45 (R u29 Z634 29) 45),(R u49 Z2490 49),(R (R Z5743 u56 56) u120 120),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1167,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6354 u88 88),Z1167⟩,⟨(R u93 Z1527 93),Z3550,Z7086,(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u93 Z1590 93),Z3680,Z7285⟩,⟨(R Z321 u8 8),(R u45 Z2312 45),(R (R Z5331 u20 20) u84 84),(R Z321 u8 8)⟩,⟨(R u80 (R u72 Z811 72) 80),(R u113 Z2714 113),Z5990,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1352,(R u64 Z3274 64),(R Z6486 u88 88),Z1352⟩⟩,⟨⟨(R u65 Z65 65),Z1765,Z3763,Z7522⟩,⟨Z512,(R u45 Z2338 45),(R (R Z5477 u56 56) u120 120),Z512⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z2835 u115 115) u120 120),Z6082,(R (R Z959 u17 17) u20 20)⟩,⟨Z1406,Z3382,(R Z6622 u104 104),Z1406⟩⟩,⟨⟨(R u1 Z104 1),Z1969,Z3881,(R Z7608 u104 104)⟩,⟨(R Z563 u76 76),(R u45 (R u39 Z2397 39) 45),(R (R Z5643 u56 56) u120 120),(R Z563 u76 76)⟩,⟨Z1119,(R Z3020 u60 60),Z6190,Z1119⟩,⟨(R u93 Z1490 93),Z3491,(R Z6951 u104 104),(R u93 Z1490 93)⟩⟩,⟨⟨(R u1 Z195 1),(R u106 Z2171 106),(R (R Z5193 u20 20) u84 84),(R (R Z7769 u104 104) u108 108)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2515 113),(R (R Z5812 u56 56) u120 120),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1195 u88 88),(R u109 (R u93 Z3147 93) 109),Z6386,(R Z1195 u88 88)⟩,⟨(R u93 Z1532 93),Z3613,Z7092,(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u93 Z1595 93),Z3691,(R Z7346 u108 108)⟩,⟨(R Z352 u103 103),(R u109 Z2317 109),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R Z352 u103 103)⟩,⟨(R u80 (R u72 Z823 72) 80),Z2754,Z6010,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1360,Z3320,Z6514,Z1360⟩⟩,⟨⟨(R u65 Z69 65),(R u116 (R u100 Z1854 100) 116),Z3843,Z7534⟩,⟨(R u12 Z519 12),(R u109 Z2358 109),(R (R Z5517 u56 56) u120 120),(R u12 Z519 12)⟩,⟨(R (R (R Z984 u81 81) u84 84) u115 115),(R u113 Z2921 113),Z6116,(R (R (R Z984 u81 81) u84 84) u115 115)⟩,⟨(R u12 Z1416 12),Z3434,Z6748,(R u12 Z1416 12)⟩⟩,⟨⟨(R u65 Z118 65),Z1975,(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R (R Z7663 u88 88) u104 104)⟩,⟨(R u12 Z574 12),(R u109 Z2412 109),Z5679,(R u12 Z574 12)⟩,⟨Z1140,(R u124 Z3026 124),Z6214,Z1140⟩,⟨(R u93 Z1499 93),Z3500,Z7029,(R u93 Z1499 93)⟩⟩,⟨⟨(R Z268 u8 8),Z2189,(R (R Z5243 u56 56) u120 120),(R Z7810 u104 104)⟩,⟨(R Z695 u16 16),(R u49 Z2530 49),(R (R Z5859 u56 56) u120 120),(R Z695 u16 16)⟩,⟨Z1203,(R Z3205 u128 128),(R Z6418 u104 104),Z1203⟩,⟨(R u93 Z1536 93),Z3632,(R (R Z7110 u88 88) u104 104),(R u93 Z1536 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u80 Z1644 80),Z3726,(R Z7375 u104 104)⟩,⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R u109 Z2322 109),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2781 u114 114) u120 120),Z6046,(R (R Z906 u17 17) u20 20)⟩,⟨Z1388,Z3337,Z6550,Z1388⟩⟩,⟨⟨(R u1 Z89 1),(R u109 Z1905 109),Z3856,(R Z7541 u104 104)⟩,⟨Z531,(R u109 Z2363 109),(R (R Z5582 u56 56) u120 120),Z531⟩,⟨(R u93 Z1070 93),(R u124 Z2973 124),Z6134,(R u93 Z1070 93)⟩,⟨(R u124 Z1452 124),Z3455,(R Z6798 u104 104),(R u124 Z1452 124)⟩⟩,⟨⟨(R u65 Z128 65),(R u39 Z1996 39),(R (R Z5134 u56 56) u120 120),(R Z7697 u104 104)⟩,⟨(R u12 Z581 12),Z2435,(R (R Z5704 u56 56) u120 120),(R u12 Z581 12)⟩,⟨Z1148,(R u124 Z3035 124),(R Z6262 u104 104),Z1148⟩,⟨(R u29 Z1506 29),Z3531,(R Z7061 u108 108),(R u29 Z1506 29)⟩⟩,⟨⟨(R u72 Z287 72),Z2203,Z5284,(R u72 Z287 72)⟩,⟨Z724,(R u49 Z2587 49),Z5954,Z724⟩,⟨(R u93 Z1287 93),Z3211,(R Z6450 u88 88),(R u93 Z1287 93)⟩,⟨(R u29 Z1556 29),Z3639,(R (R Z7145 u104 104) u108 108),(R u29 Z1556 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u93 Z1580 93),Z3649,Z7206⟩,⟨Z298,(R u12 Z2249 12),Z5312,Z298⟩,⟨(R u80 Z757 80),Z2681,Z5978,(R u80 Z757 80)⟩,⟨Z1321,(R Z3261 u128 128),(R Z6474 u88 88),Z1321⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1736 u33 33) u36 36) u42 42),Z3758,(R (R Z7504 u88 88) u104 104)⟩,⟨(R u106 Z503 106),(R u45 Z2332 45),(R (R Z5450 u56 56) u120 120),(R u106 Z503 106)⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u39 Z2807 39),Z6066,(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨Z1396,Z3359,(R (R Z6602 u104 104) u108 108),Z1396⟩⟩,⟨⟨(R u1 Z100 1),Z1943,Z3875,(R (R Z7570 u88 88) u104 104)⟩,⟨(R Z560 u76 76),(R u45 Z2386 45),(R (R Z5621 u56 56) u120 120),(R Z560 u76 76)⟩,⟨Z1108,(R u124 (R u106 Z2988 106) 124),Z6178,Z1108⟩,⟨(R u93 Z1485 93),Z3464,(R Z6893 u104 104),(R u93 Z1485 93)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z2083,(R (R Z5179 u56 56) u120 120),(R Z7733 u104 104)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u49 Z2492 49),(R (R Z5748 u56 56) u120 120),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1187,(R u45 (R u29 Z3115 29) 45),Z6366,Z1187⟩,⟨(R u93 Z1528 93),Z3572,(R Z7087 u104 104),(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1592 93),Z3684,Z7311⟩,⟨(R u72 Z329 72),(R u109 Z2313 109),(R (R Z5343 u20 20) u84 84),(R u72 Z329 72)⟩,⟨(R u80 (R u72 Z812 72) 80),(R u113 Z2719 113),Z5994,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1356,(R u64 Z3280 64),Z6498,Z1356⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1789 u33 33) u36 36),Z3767,(R Z7523 u104 104)⟩,⟨(R u12 Z513 12),(R u45 Z2339 45),(R (R Z5495 u56 56) u120 120),(R u12 Z513 12)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R Z2836 u103 103) u115 115) u120 120),Z6086,(R (R Z960 u17 17) u20 20)⟩,⟨Z1408,Z3384,(R Z6634 u108 108),Z1408⟩⟩,⟨⟨(R u65 Z115 65),(R Z1971 u104 104),(R (R Z5057 u20 20) u84 84),(R Z7610 u104 104)⟩,⟨(R u12 Z567 12),(R u45 Z2398 45),(R (R Z5648 u56 56) u120 120),(R u12 Z567 12)⟩,⟨Z1120,(R Z3022 u60 60),Z6194,Z1120⟩,⟨(R u93 Z1491 93),Z3495,(R Z7001 u104 104),(R u93 Z1491 93)⟩⟩,⟨⟨Z247,(R (R u106 Z2183 106) u108 108),(R (R Z5199 u20 20) u84 84),(R Z7774 u104 104)⟩,⟨(R Z692 u16 16),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z5813 u56 56) u120 120),(R Z692 u16 16)⟩,⟨(R Z1196 u88 88),(R u109 (R u93 Z3150 93) 109),(R Z6402 u88 88),(R Z1196 u88 88)⟩,⟨(R u93 Z1533 93),Z3614,Z7093,(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1606,Z3716,(R Z7362 u104 104)⟩,⟨(R u80 (R u72 Z381 72) 80),(R u109 Z2318 109),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u80 (R Z826 u76 76) 80),Z2768,Z6014,(R u80 (R Z826 u76 76) 80)⟩,⟨Z1368,Z3325,Z6534,Z1368⟩⟩,⟨⟨(R u65 Z70 65),(R u116 (R u100 Z1860 100) 116),Z3852,Z7535⟩,⟨(R u12 Z522 12),(R u109 (R u106 Z2360 106) 109),(R (R Z5528 u56 56) u120 120),(R u12 Z522 12)⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),Z2942,Z6118,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R u12 Z1425 12),Z3451,(R Z6767 u88 88),(R u12 Z1425 12)⟩⟩,⟨⟨(R u65 Z125 65),(R u39 Z1983 39),(R (R Z5098 u56 56) u120 120),(R Z7680 u88 88)⟩,⟨(R u12 Z575 12),(R u109 Z2420 109),(R (R Z5694 u56 56) u120 120),(R u12 Z575 12)⟩,⟨(R Z1142 u88 88),(R u124 Z3029 124),Z6218,(R Z1142 u88 88)⟩,⟨(R u29 Z1501 29),Z3501,Z7039,(R u29 Z1501 29)⟩⟩,⟨⟨(R Z270 u8 8),Z2197,Z5246,(R Z7813 u104 104)⟩,⟨Z696,(R u49 Z2531 49),(R (R Z5864 u56 56) u120 120),Z696⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z3206 u128 128),(R Z6422 u108 108),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1553,Z3633,(R Z7120 u104 104),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1654 u88 88) u128 128),Z3729,Z7390⟩,⟨Z406,(R u109 Z2324 109),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),Z406⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z2782 u114 114) u120 120),Z6050,(R (R Z907 u17 17) u20 20)⟩,⟨Z1391,Z3351,Z6554,Z1391⟩⟩,⟨⟨(R u1 Z90 1),Z1924,Z3861,(R Z7542 u104 104)⟩,⟨Z538,(R u109 Z2365 109),(R (R Z5583 u56 56) u120 120),Z538⟩,⟨(R u93 Z1082 93),(R u124 (R u106 Z2975 106) 124),(R Z6138 u104 104),(R u93 Z1082 93)⟩,⟨(R (R Z1460 u76 76) u84 84),Z3456,(R (R Z6822 u88 88) u108 108),(R (R Z1460 u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u39 Z1998 39),Z5137,(R (R Z7705 u104 104) u108 108)⟩,⟨(R u12 Z585 12),(R u64 Z2452 64),(R (R Z5721 u56 56) u120 120),(R u12 Z585 12)⟩,⟨Z1154,(R u124 (R u116 Z3080 116) 124),Z6274,Z1154⟩,⟨(R u29 Z1508 29),Z3545,Z7082,(R u29 Z1508 29)⟩⟩,⟨⟨(R u72 Z288 72),Z2209,(R (R Z5299 u56 56) u120 120),(R u72 Z288 72)⟩,⟨(R Z746 u16 16),(R u49 Z2588 49),Z5958,(R Z746 u16 16)⟩,⟨(R u93 Z1292 93),(R u64 Z3216 64),(R Z6454 u88 88),(R u93 Z1292 93)⟩,⟨(R u29 Z1557 29),Z3641,(R Z7148 u104 104),(R u29 Z1557 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u93 Z1581 93),Z3651,(R Z7207 u104 104)⟩,⟨Z300,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R Z5318 u20 20) u84 84),Z300⟩,⟨Z776,(R u113 Z2708 113),(R Z5982 u88 88),Z776⟩,⟨Z1345,(R u64 Z3267 64),(R Z6478 u88 88),Z1345⟩⟩,⟨⟨(R u65 Z63 65),(R u106 (R u100 Z1749 100) 106),Z3759,Z7513⟩,⟨(R u106 Z504 106),(R u45 Z2333 45),(R (R Z5460 u56 56) u120 120),(R u106 Z504 106)⟩,⟨Z936,Z2828,(R Z6070 u104 104),Z936⟩,⟨Z1400,Z3373,(R Z6610 u104 104),Z1400⟩⟩,⟨⟨(R u1 Z101 1),Z1948,Z3878,(R Z7597 u104 104)⟩,⟨(R Z561 u76 76),(R u45 (R u39 Z2393 39) 45),Z5624,(R Z561 u76 76)⟩,⟨Z1111,(R u106 Z2991 106),Z6182,Z1111⟩,⟨(R u93 Z1487 93),Z3488,Z6897,(R u93 Z1487 93)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),(R u109 (R u106 Z2110 106) 109),(R (R Z5188 u56 56) u120 120),(R Z7744 u104 104)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u49 Z2496 49),(R (R Z5749 u56 56) u120 120),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1192,(R u45 (R u29 Z3121 29) 45),Z6368,Z1192⟩,⟨(R u93 Z1530 93),Z3578,(R Z7088 u108 108),(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u93 Z1593 93),Z3689,(R Z7312 u104 104)⟩,⟨(R u72 Z332 72),(R u109 Z2314 109),(R (R Z5347 u20 20) u84 84),(R u72 Z332 72)⟩,⟨(R u80 (R u72 Z817 72) 80),Z2731,(R Z5998 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1357,Z3317,(R Z6502 u104 104),Z1357⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1817 u97 97) u103 103) u115 115),Z3823,(R Z7531 u104 104)⟩,⟨(R u12 Z515 12),(R u109 (R u106 Z2356 106) 109),(R (R Z5504 u56 56) u120 120),(R u12 Z515 12)⟩,⟨(R Z962 u17 17),(R (R (R Z2838 u103 103) u115 115) u120 120),Z6090,(R Z962 u17 17)⟩,⟨Z1409,Z3385,Z6682,Z1409⟩⟩,⟨⟨(R u65 Z116 65),(R Z1972 u104 104),(R (R Z5069 u56 56) u120 120),Z7625⟩,⟨(R u12 Z569 12),(R u109 Z2409 109),(R (R Z5649 u56 56) u120 120),(R u12 Z569 12)⟩,⟨Z1128,(R Z3023 u60 60),Z6198,Z1128⟩,⟨(R u93 Z1494 93),Z3496,Z7005,(R u93 Z1494 93)⟩⟩,⟨⟨Z256,(R (R u106 Z2184 106) u108 108),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),Z7789⟩,⟨(R Z693 u16 16),(R u49 Z2528 49),Z5816,(R Z693 u16 16)⟩,⟨(R Z1198 u88 88),(R u109 (R u93 Z3151 93) 109),Z6410,(R Z1198 u88 88)⟩,⟨(R u93 Z1534 93),Z3615,(R Z7099 u104 104),(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z1624 64),Z3718,(R (R Z7370 u104 104) u108 108)⟩,⟨(R u80 (R u72 Z384 72) 80),(R u109 Z2319 109),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120),(R u80 (R u72 Z384 72) 80)⟩,⟨Z883,Z2769,Z6030,Z883⟩,⟨Z1380,Z3328,(R Z6538 u104 104),Z1380⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u100 Z1866 100) u104 104) u108 108),Z3854,Z7537⟩,⟨Z524,(R u109 (R u106 Z2361 106) 109),(R (R Z5538 u56 56) u120 120),Z524⟩,⟨(R (R (R Z986 u81 81) u84 84) u115 115),Z2946,(R Z6122 u88 88),(R (R (R Z986 u81 81) u84 84) u115 115)⟩,⟨Z1440,Z3452,Z6768,Z1440⟩⟩,⟨⟨(R u65 Z126 65),(R u39 Z1984 39),(R (R Z5111 u56 56) u120 120),Z7688⟩,⟨(R u12 Z579 12),(R u109 Z2421 109),(R (R Z5698 u56 56) u120 120),(R u12 Z579 12)⟩,⟨(R Z1143 u88 88),(R u124 Z3031 124),(R Z6246 u88 88),(R Z1143 u88 88)⟩,⟨(R u29 Z1502 29),Z3505,Z7054,(R u29 Z1502 29)⟩⟩,⟨⟨(R u72 Z276 72),Z2198,(R (R Z5254 u56 56) u120 120),(R Z7825 u108 108)⟩,⟨(R u80 Z709 80),(R u49 Z2532 49),(R (R Z5865 u56 56) u120 120),(R u80 Z709 80)⟩,⟨(R u29 Z1255 29),(R Z3207 u128 128),Z6430,(R u29 Z1255 29)⟩,⟨(R u29 Z1554 29),Z3635,(R Z7129 u104 104),(R u29 Z1554 29)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1712,Z3733,Z7492⟩,⟨(R u65 Z434 65),(R u109 Z2326 109),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u65 Z434 65)⟩,⟨(R Z908 u17 17),(R (R Z2783 u114 114) u120 120),(R Z6054 u88 88),(R Z908 u17 17)⟩,⟨Z1392,Z3352,(R Z6570 u104 104),Z1392⟩⟩,⟨⟨(R u1 Z91 1),Z1936,Z3866,(R Z7543 u104 104)⟩,⟨Z551,(R u45 Z2383 45),(R (R Z5594 u56 56) u120 120),Z551⟩,⟨(R u93 Z1083 93),(R u124 Z2976 124),Z6150,(R u93 Z1083 93)⟩,⟨(R u29 Z1476 29),Z3458,Z6876,(R u29 Z1476 29)⟩⟩,⟨⟨(R u65 Z130 65),(R u39 Z2001 39),(R (R Z5144 u56 56) u120 120),(R Z7708 u104 104)⟩,⟨(R (R u12 Z588 12) u16 16),(R Z2457 u16 16),(R (R Z5739 u56 56) u120 120),(R (R u12 Z588 12) u16 16)⟩,⟨Z1155,(R u124 (R u116 Z3087 116) 124),Z6278,Z1155⟩,⟨(R u29 Z1509 29),Z3546,Z7084,(R u29 Z1509 29)⟩⟩,⟨⟨(R u72 Z289 72),Z2212,Z5302,(R u72 Z289 72)⟩,⟨(R Z747 u16 16),(R u49 Z2589 49),Z5962,(R Z747 u16 16)⟩,⟨(R u93 Z1293 93),(R Z3258 u128 128),(R Z6458 u88 88),(R u93 Z1293 93)⟩,⟨(R u29 Z1565 29),Z3642,Z7165,(R u29 Z1565 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u93 Z1583 93),Z3675,(R Z7257 u104 104)⟩,⟨(R u39 Z320 39),(R u45 Z2306 45),(R (R Z5322 u20 20) u84 84),(R u39 Z320 39)⟩,⟨(R u80 (R u72 Z805 72) 80),(R u113 Z2713 113),Z5986,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1347,(R u64 Z3268 64),(R Z6482 u88 88),Z1347⟩⟩,⟨⟨(R u65 Z64 65),(R u100 Z1751 100),Z3762,(R Z7514 u104 104)⟩,⟨(R Z506 u76 76),(R u45 Z2337 45),Z5476,(R Z506 u76 76)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R (R Z2834 u103 103) u115 115) u120 120),(R Z6074 u108 108),(R (R Z957 u17 17) u20 20)⟩,⟨Z1401,Z3375,(R Z6614 u104 104),Z1401⟩⟩,⟨⟨(R u1 Z103 1),Z1949,Z3879,(R (R Z7605 u104 104) u108 108)⟩,⟨(R Z562 u76 76),(R u45 Z2395 45),(R (R Z5639 u56 56) u120 120),(R Z562 u76 76)⟩,⟨Z1114,Z2999,(R Z6186 u88 88),Z1114⟩,⟨(R u93 Z1489 93),Z3489,Z6950,(R u93 Z1489 93)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R u109 (R u106 Z2115 106) 109),(R (R Z5189 u56 56) u120 120),Z7761⟩,⟨(R u109 (R u93 Z663 93) 109),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5803 u56 56) u120 120),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1193,(R u109 (R u93 Z3141 93) 109),Z6382,Z1193⟩,⟨(R u93 Z1531 93),Z3589,Z7091,(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1594 93),Z3690,(R (R Z7336 u88 88) u108 108)⟩,⟨(R u72 Z334 72),(R u109 Z2315 109),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u72 Z334 72)⟩,⟨(R u80 (R u72 Z818 72) 80),Z2734,(R Z6002 u108 108),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1359,Z3319,(R Z6506 u108 108),Z1359⟩⟩,⟨⟨(R u65 Z68 65),(R u116 (R u100 Z1847 100) 116),Z3830,(R Z7532 u108 108)⟩,⟨(R u12 Z518 12),(R u109 Z2357 109),(R (R Z5505 u56 56) u120 120),(R u12 Z518 12)⟩,⟨Z979,(R u49 Z2895 49),Z6114,Z979⟩,⟨Z1414,Z3427,Z6684,Z1414⟩⟩,⟨⟨(R u65 Z117 65),(R Z1974 u104 104),(R (R Z5079 u20 20) u84 84),(R (R Z7652 u88 88) u104 104)⟩,⟨(R u12 Z573 12),(R u109 Z2411 109),(R (R Z5659 u56 56) u120 120),(R u12 Z573 12)⟩,⟨Z1139,(R Z3024 u60 60),(R Z6206 u108 108),Z1139⟩,⟨(R u93 Z1496 93),Z3498,(R Z7012 u104 104),(R u93 Z1496 93)⟩⟩,⟨⟨Z267,(R (R u106 Z2185 106) u108 108),(R (R Z5218 u56 56) u120 120),(R (R Z7801 u104 104) u108 108)⟩,⟨(R Z694 u16 16),(R u49 Z2529 49),(R (R Z5858 u56 56) u120 120),(R Z694 u16 16)⟩,⟨Z1200,Z3183,Z6414,Z1200⟩,⟨(R u93 Z1535 93),Z3620,Z7103,(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1627 u16 16),Z3725,(R Z7373 u104 104)⟩,⟨(R u80 (R u72 Z390 72) 80),(R u109 Z2321 109),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z904 u17 17) u20 20),Z2780,Z6034,(R (R Z904 u17 17) u20 20)⟩,⟨Z1383,Z3335,(R Z6542 u108 108),Z1383⟩⟩,⟨⟨Z88,(R u45 (R u39 Z1873 39) 45),Z3855,(R (R Z7539 u104 104) u108 108)⟩,⟨Z528,(R u109 (R u106 Z2362 106) 109),(R (R Z5573 u56 56) u120 120),Z528⟩,⟨(R u29 Z1044 29),(R (R Z2967 u42 42) u60 60),Z6130,(R u29 Z1044 29)⟩,⟨(R u124 Z1446 124),Z3454,(R Z6772 u108 108),(R u124 Z1446 124)⟩⟩,⟨⟨(R u65 Z127 65),(R u39 Z1987 39),(R (R Z5123 u56 56) u120 120),Z7693⟩,⟨(R u12 Z580 12),(R u109 Z2424 109),(R (R Z5703 u56 56) u120 120),(R u12 Z580 12)⟩,⟨(R Z1145 u88 88),(R u124 Z3032 124),Z6258,(R Z1145 u88 88)⟩,⟨(R u29 Z1503 29),Z3506,(R Z7060 u104 104),(R u29 Z1503 29)⟩⟩,⟨⟨(R u72 Z285 72),Z2199,(R (R Z5264 u56 56) u120 120),Z7844⟩,⟨Z722,(R u49 Z2586 49),(R (R Z5871 u56 56) u120 120),Z722⟩,⟨(R u93 Z1281 93),(R Z3208 u128 128),Z6434,(R u93 Z1281 93)⟩,⟨(R u29 Z1555 29),Z3637,(R Z7137 u104 104),(R u29 Z1555 29)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1734 u33 33) u36 36) u42 42),Z3735,(R Z7493 u104 104)⟩,⟨Z459,(R u109 Z2328 109),Z5432,Z459⟩,⟨Z926,(R (R Z2786 u114 114) u120 120),Z6058,Z926⟩,⟨Z1394,Z3353,Z6582,Z1394⟩⟩,⟨⟨(R u1 Z92 1),Z1937,Z3868,(R Z7544 u104 104)⟩,⟨Z556,(R u45 (R u39 Z2384 39) 45),Z5597,Z556⟩,⟨Z1095,(R u124 (R u106 Z2984 106) 124),Z6154,Z1095⟩,⟨(R u29 Z1483 29),Z3460,Z6887,(R u29 Z1483 29)⟩⟩,⟨⟨Z139,(R u39 Z2032 39),Z5163,(R Z7709 u104 104)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z2482 u104 104) u108 108) u128 128),Z5741,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1158,(R u124 (R u116 Z3093 116) 124),Z6350,Z1158⟩,⟨(R u29 Z1510 29),Z3547,Z7085,(R u29 Z1510 29)⟩⟩,⟨⟨Z290,(R Z2236 u108 108),(R (R Z5308 u56 56) u120 120),Z290⟩,⟨(R Z748 u16 16),(R u49 Z2590 49),Z5966,(R Z748 u16 16)⟩,⟨Z1307,(R Z3259 u128 128),(R (R Z6462 u88 88) u104 104),Z1307⟩,⟨(R u29 Z1567 29),Z3644,Z7177,(R u29 Z1567 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12125 ok12125)
