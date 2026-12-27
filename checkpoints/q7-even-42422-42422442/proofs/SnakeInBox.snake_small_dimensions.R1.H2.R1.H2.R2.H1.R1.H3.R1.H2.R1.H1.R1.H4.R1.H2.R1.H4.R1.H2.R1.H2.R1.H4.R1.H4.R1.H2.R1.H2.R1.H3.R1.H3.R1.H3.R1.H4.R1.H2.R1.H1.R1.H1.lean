import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 1130533262801600592) (lf 57349)) (node (lf 7046897713) (lf 15033720928) (lf 6494001593950499291158) (lf 7046897713)) (node (lf 97926090784102505085681668) (lf 1116992773749653534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 1144030862041055308) (lf 7449976939) (lf 7449976939))) (node (node (lf 40133315338245) (lf 138551552344080) (lf 7674593206973476683784) (lf 40133315338245)) (node (lf 7010555477762724118670) (lf 864785690750451728) (lf 7305739406784581795878) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 1116998272247398444) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 1071941932593037320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 13087637548) (lf 8707601870102859120652) (lf 1220629)) (node (lf 30239992635415) (lf 1008922871206674448) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 16644423726) (lf 6510272585) (lf 6510272585)) (node (lf 2089087) (lf 828747553519894548) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 1008913531129298998) (lf 7674638246268285353998) (lf 34636696838159)) (node (lf 9224227824150015983770) (lf 9298023790048298139676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794705) (lf 16644489270) (lf 794705) (lf 794705)) (node (lf 3326251) (lf 137999850209318) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3277175) (lf 1099008061853302892) (lf 1335435)) (node (lf 1417261) (lf 1135023665269669972) (lf 1107967979624923158) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 10603823134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 138552827412566) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 10940022812) (lf 882780300735184904) (lf 1155085)) (node (lf 4362477585) (lf 136351119163408) (lf 828759095439196208) (lf 4362477585)) (node (lf 5839167571) (lf 16644407340) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386258998) (lf 1130500272888872972) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7822230220957683957892) (lf 810743601377476654) (lf 9002803818478277361676) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 711654508132024348) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 8264961099116549947444) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 747682760361295894) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 954870336271843392) (lf 9076861011850404134926) (lf 303139)) (node (lf 12685058221) (lf 16644276252) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 136352327368768) (lf 1925349) (lf 1925349)) (node (lf 3211577) (lf 1062946279485440048) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 89620666875920) (lf 8707493781512778776584) (lf 11074084997)) (node (lf 97318390243469) (lf 139654621323390) (lf 8707655926492527198244) (lf 97318390243469)) (node (lf 44535120453641) (lf 9371909846634584522782) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960209) (lf 1135043459901522006) (lf 16040960209) (lf 16040960209))) (node (node (lf 17043571204107) (lf 864777994370547742) (lf 9076870015751124008968) (lf 17043571204107)) (node (lf 1482805) (lf 954863182198259728) (lf 9002893914660080746552) (lf 1482805)) (node (lf 134704470319301) (lf 1144050656337707052) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 1098963530625744908) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 936825695286984716) (lf 14429905047)) (node (lf 12416639157) (lf 8264916049926136627228) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 1135006070465986612) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 1098963531296833558) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631049378) (lf 109956263641123) (lf 747678908983590932) (lf 1026919682631049378)) (node (lf 8523341871) (lf 6641602572536254922782) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 1130533261190987832) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 7231799291609604079624) (lf 4764852231)) (node (lf 61026184060943) (lf 1144000075715018768) (lf 9076689887159191650340) (lf 61026184060943)) (node (lf 114912455614601) (lf 9297942734051098345516) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577880243) (lf 747682759421771784) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398543) (lf 1135014319085289502) (lf 8707529812508821061644) (lf 44533509398543)) (node (lf 101716973625493) (lf 954873077803057168) (lf 9076861041537218084932) (lf 101716973625493)) (node (lf 7986667543) (lf 7896071250339426730030) (lf 7986667543) (lf 7986667543)) (node (lf 1040507) (lf 1130511268139532302) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1008905283517022260) (lf 6125057700878335901710) (lf 237595)) (node (lf 94905178124558540946620442) (lf 7896017197248293535772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 105565330604086) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 137999715991588) (lf 3391773) (lf 3391773))) (node (node (lf 3825524773) (lf 116561319460940) (lf 936830093333495828) (lf 3825524773)) (node (lf 12953575601) (lf 7895990176750040891422) (lf 12953575601) (lf 12953575601)) (node (lf 7449944167) (lf 1117010368754532424) (lf 7449944167) (lf 7449944167)) (node (lf 3178841) (lf 1098986071620747332) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3162479) (lf 1107999867945271376) (lf 155655)) (node (lf 10920940892388130586632) (lf 2031683) (lf 747680008495218710) (lf 10920940892388130586632)) (node (lf 125908377215173) (lf 864777994974527518) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 136354475016268) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 734173611149213724) (lf 6789194527430081380360) (lf 13490004101)) (node (lf 8781505959783715618958) (lf 954857684640038928) (lf 7305793449980110340134) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 109962706092076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664461525) (lf 1107970729612066824) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046450943836164) (lf 963864884028997667) (lf 7231871351402665394188) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 136353803845648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189121772027976) (lf 1117009267498057774) (lf 189121772027976) (lf 189121772027976)) (node (lf 1148555360443678942) (lf 1130512368053829652) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671546511) (lf 1144014371850010678) (lf 7231952417295469838350) (lf 10671546511)) (node (lf 4362575901) (lf 7822320292945868685340) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1117009268034928694) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 1098969578946330662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1130537662861443182) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 1135024764781297750) (lf 7231871364596804927524) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 116558836432926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135037413930598572) (lf 139653010145376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 1008895937198424092) (lf 9076680864566774104072) (lf 42334217707533)) (node (lf 12953460909) (lf 864790088797028368) (lf 882802290967740464) (lf 12953460909)) (node (lf 16309215443) (lf 8265096202707324796972) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538391) (lf 1130511268005314572) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256632915856606773254) (lf 107214061273134) (lf 7674674273965792755724) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 8264852999531353325596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 8265006135112823734324) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 828747553654112278) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 1008911876090232867) (lf 8707538824106122330132) (lf 1351843)) (node (lf 16980091053) (lf 1117009266290098204) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 117660629778496) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 1130537658700693552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 94562496643088) (lf 6051171642093026263048) (lf 13221601413)) (node (lf 103915460010125) (lf 711654505045000208) (lf 7231952429390097743908) (lf 103915460010125)) (node (lf 5436416069) (lf 1135043456143425566) (lf 5436416069) (lf 5436416069)) (node (lf 15973843152) (lf 1144050659827368032) (lf 15973843152) (lf 15973843152))) (node (node (lf 9961448974183116652550) (lf 13087522846) (lf 6789041407241773760524) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 1135007169977434128) (lf 936849884542795832) (lf 64324987412517)) (node (lf 134705007206549) (lf 98967723868206) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372063017957968363702) (lf 698139315632504846) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237141) (lf 819754099167117364) (lf 1107962482066784268) (lf 1237141)) (node (lf 16711622839) (lf 7084333436405832597532) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 16644472884) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 747687708499165220) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 13423370312) (lf 7305703368091958116372) (lf 1368103)) (node (lf 12953575583) (lf 774706002426953758) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 954873077803089992) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 1130538758749208632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 548880) (lf 8781325793804024987656) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 819741997224149008) (lf 9076734923155465437220) (lf 91277957943850287122169894)) (node (lf 936859236700815496) (lf 7822230229749414133804) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329169461) (lf 828747552714588168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398537) (lf 783720904101576748) (lf 6493929530858903093260) (lf 44533509398537)) (node (lf 6936804533563976614036) (lf 622608) (lf 9076861042636729712710) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 9371810776238875213870) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 137998239596558) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 7305649321597894688782) (lf 1269907)) (node (lf 1548443) (lf 819740899189112860) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 109963377180726) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 1107975678689460260) (lf 3522845) (lf 3522845))) (node (node (lf 3288653833) (lf 16644333644) (lf 1098959680724336660) (lf 3288653833)) (node (lf 869299194305118384) (lf 7084360459103108497438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 1135043458961997896) (lf 7449927751) (lf 7449927751)) (node (lf 3293529) (lf 936857584546742342) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 130852286480488) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 16913031292) (lf 7231952421693516349462) (lf 90068884478223274941366282)) (node (lf 954873085387358340) (lf 1116998271307874334) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 139654620758092) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 810737553593761820) (lf 792708308187611144) (lf 2885804043)) (node (lf 35737416622125) (lf 1144008871808172048) (lf 891803992664358950) (lf 35737416622125)) (node (lf 44535388905489) (lf 954857684640301100) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040563618513076) (lf 1130481581190922252) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 136350985904172) (lf 8707610877302113878028) (lf 10537312403)) (node (lf 135802102669491) (lf 1144037459110920208) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007709) (lf 9298122879135705120814) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 137998642249748) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953313437) (lf 105564055633984) (lf 7305793436785970806798) (lf 12953313437)) (node (lf 8389107765) (lf 954848888547278876) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 9371954895824997842998) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 882802294390292528) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 5534653800828964536328) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 1144031961552699459) (lf 8707610890496253411364) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 138549069316126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1648386740300103782) (lf 1117010369559838804) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 95118293049477) (lf 1135014318951071772) (lf 9076689871766028861448) (lf 95118293049477)) (node (lf 3557187603) (lf 954862082686615568) (lf 9002902917461288992816) (lf 3557187603)) (node (lf 5704933445) (lf 8265105209906579554348) (lf 5704933445) (lf 5704933445)) (node (lf 140204444672183) (lf 1130517865075179532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671546515) (lf 954858789453594670) (lf 7305793435686459179020) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 6420241642551826022428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 7896107282434980642868) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1130512368188047382) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 136352327295040) (lf 7231862348601457147924) (lf 1351717)) (node (lf 4362592311) (lf 1117010365801742364) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 139650862661696) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1130511270958104632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 98966985670672) (lf 7231763262812585050120) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 864776894657298448) (lf 8707691955289546227748) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 7084333445201925619756) (lf 4899512329) (lf 4899512329)) (node (lf 15973613744) (lf 1130480481410842632) (lf 15973613744) (lf 15973613744))) (node (node (lf 95668115988618) (lf 963857187447529502) (lf 5534689831825006821388) (lf 95668115988618)) (node (lf 33538661720085) (lf 12885426192) (lf 9076861034940148318264) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 7896026214343152943150) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 738668412469018638) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1515671) (lf 98966985867316) (lf 6124985643284297842702) (lf 1515671)) (node (lf 16711688377) (lf 7895990175650529263644) (lf 16711688377) (lf 16711688377)) (node (lf 16980386013) (lf 1117009267900710964) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 828752495148040219) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360903) (lf 136352864952392) (lf 8707691946493453205524) (lf 100617059360903)) (node (lf 17114325175) (lf 8264916051025648255006) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 16644636744) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 936856485035114564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 116561319460880) (lf 7305649318299359805448) (lf 10134610055)) (node (lf 97318524510375) (lf 10603446288) (lf 9003074047650059616292) (lf 97318524510375)) (node (lf 15772246155) (lf 9297969755648862617644) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101521842143284) (lf 891797947497889800) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10035389090457605750792) (lf 864785697394393132) (lf 675616916899020812) (lf 10035389090457605750792)) (node (lf 9002857884217955877012) (lf 138546787221520) (lf 9076897092324469669996) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 11677564974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389500989) (lf 1130537656418992142) (lf 8389500989) (lf 8389500989))) (node (node (lf 10478164998020038606868) (lf 1144021519816441908) (lf 9076536752677232869390) (lf 10478164998020038606868)) (node (lf 1564827) (lf 1116992773615435804) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 12214435894) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 828753601303609382) (lf 3473695) (lf 3473695))) (node (node (lf 7046750217) (lf 139646433067075) (lf 6493992586751244533782) (lf 7046750217)) (node (lf 680003) (lf 8264952079822667284510) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 15033172044) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 1062958374113345606) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 135250333057128) (lf 1204359)) (node (lf 11745452171) (lf 963886874261880867) (lf 8707745990788493377558) (lf 11745452171)) (node (lf 1630279) (lf 109961766567966) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 138552693194836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 900809546141335580) (lf 7674674271766769500168) (lf 13624254603)) (node (lf 35737416622097) (lf 95662612267024) (lf 1107976775717945382) (lf 35737416622097)) (node (lf 1513262256791027728) (lf 1135001672419475500) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9298276040562678857908) (lf 738675560435449868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474325) (lf 1135014320024813612) (lf 7305703363693911605260) (lf 14295474325)) (node (lf 101717107859607) (lf 6346391615862070296604) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 9371954891426951331886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389402689) (lf 1098963531162615828) (lf 8389402689) (lf 8389402689))) (node (node (lf 1581213) (lf 12885450816) (lf 7674737325460087685134) (lf 1581213)) (node (lf 12953559221) (lf 1134992876326453276) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 7822320312737077985344) (lf 942187) (lf 942187)) (node (lf 3506485) (lf 936845489918836784) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7231754255613330292744) (lf 4630683653)) (node (lf 97318390292621) (lf 1144037463741677664) (lf 7231916400593078714404) (lf 97318390292621)) (node (lf 57729259987013) (lf 1117009266424315934) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 1144050659022061652) (lf 17114718439) (lf 17114718439))) (node (node (lf 94568470126730) (lf 783715955963707422) (lf 1071931485487693832) (lf 94568470126730)) (node (lf 16308936883) (lf 1144013269854748688) (lf 7674728341350577111096) (lf 16308936883)) (node (lf 5704818709) (lf 1117015864433705004) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421719) (lf 137998105378828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224791) (lf 1008913530592428078) (lf 8781532961585907662860) (lf 12282224791)) (node (lf 4362543159) (lf 774704902915325980) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 954862082686812212) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 137998776467478) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 1135014321366990912) (lf 6494001592850987663380) (lf 99517413499013)) (node (lf 4228309039) (lf 9371954881531346681884) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1117010368217661504) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1130517868027969592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 9076437670186895654920) (lf 2617319431)) (node (lf 1433647) (lf 954848888546885648) (lf 8707745998485074772004) (lf 1433647)) (node (lf 57729796874249) (lf 7822203208151649861676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577896691) (lf 1130484879457419272) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 136350381883422) (lf 6789068428839538032652) (lf 26939175854093)) (node (lf 93091568025196665124454420) (lf 1135012667535654928) (lf 936856481612562500) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 9371765740242601426990) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 792718756098211854) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416360585) (lf 13087703092) (lf 6051207674188580175886) (lf 12416360585)) (node (lf 516147) (lf 9371729701549977747484) (lf 516147) (lf 516147)) (node (lf 1135030266232471708) (lf 9371954894725486215220) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3277079) (lf 882795697320525860) (lf 3277079) (lf 3277079))) (node (node (lf 1035923583015338118) (lf 622659) (lf 882786897804951572) (lf 1035923583015338118)) (node (lf 9371810785588483047582) (lf 6715398556030482104350) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547813) (lf 8265096218100487585864) (lf 16443547813) (lf 16443547813)) (node (lf 3178833) (lf 1062957274601717828) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 9002749773083725561864) (lf 13355901063)) (node (lf 131403519221903) (lf 1134993975837704208) (lf 792724800862027814) (lf 131403519221903)) (node (lf 59928820162629) (lf 864785691555921964) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576213) (lf 85221278810120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 94568939356204) (lf 7231862344203410636812) (lf 12013707411)) (node (lf 31339772796951) (lf 15033171984) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553853078) (lf 1135002771931103278) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703804) (lf 747682760227078164) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684861581) (lf 12214362166) (lf 7674593210272011567118) (lf 12684861581)) (node (lf 2056371) (lf 864776895462899740) (lf 2056371) (lf 2056371)) (node (lf 6510338129) (lf 1135007169977614390) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 1130512369261789222) (lf 3162407) (lf 3162407))) (node (node (lf 3825508361) (lf 14228676692) (lf 7674584207470803320854) (lf 3825508361)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 963886874261880908) (lf 16577781927) (lf 16577781927)) (node (lf 3195235) (lf 1130538759688732742) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 1130534362313244752) (lf 90117)) (node (lf 7046832137) (lf 15033172035) (lf 6789149499130388987926) (lf 7046832137)) (node (lf 97926681079912863791333380) (lf 9297978755151535980574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 1008923970718318668) (lf 7449960491) (lf 7449960491))) (node (node (lf 4899086345) (lf 139648916504592) (lf 747672311913824264) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 900814488306286608) (lf 7674674288259443916838) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 9298023798844391161900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641205973) (lf 1130534357481406472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004465171) (lf 954857689941966892) (lf 9002749775282748817420) (lf 29139004465171)) (node (lf 65424633159703) (lf 136353669611536) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 138550143057966) (lf 6510256201) (lf 6510256201)) (node (lf 8523800687) (lf 1130504671472320532) (lf 8523800687) (lf 8523800687))) (node (node (lf 10551816850382935736334) (lf 136351656992822) (lf 792711606722494478) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9371810766343270563868) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 138550679928886) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 1062940781927301158) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1130537662727225452) (lf 1597579)) (node (lf 26941055131685) (lf 1144030864524427348) (lf 9076861016248450646038) (lf 26941055131685)) (node (lf 127008023060679) (lf 1008893184392658974) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 139652339056726) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888523) (lf 10469531676) (lf 8707745983091911983112) (lf 24740957888523)) (node (lf 106114751783085) (lf 1135002771930857488) (lf 8707691961886615994416) (lf 106114751783085)) (node (lf 14430150867) (lf 138550008840236) (lf 14430150867) (lf 14430150867)) (node (lf 13798700558169410289718) (lf 828747552983023628) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 819750800632234030) (lf 9076590794773249785868) (lf 1237015)) (node (lf 135802505322663) (lf 86871887822876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 1116992775226048564) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 1130494776001740822) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 963875884313002048) (lf 6493929535256949604372) (lf 319523)) (node (lf 12685058205) (lf 138548935098396) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1135012667535753280) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 1130533260654116912) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 85766403489808) (lf 9002641686692668473352) (lf 13221568645)) (node (lf 130304007577765) (lf 1144052854756982908) (lf 8781442902787499622436) (lf 130304007577765)) (node (lf 7047028807) (lf 1117015863494180894) (lf 7047028807) (lf 7047028807)) (node (lf 16040960177) (lf 1144050659156279382) (lf 16040960177) (lf 16040960177))) (node (node (lf 25840603766799) (lf 89620801486878) (lf 6051171644292049518604) (lf 25840603766799)) (node (lf 31339638579237) (lf 963870381587218448) (lf 9076680890955053170744) (lf 31339638579237)) (node (lf 117112149942421) (lf 9372080991117006307372) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 1130537656284774412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 1144009973803499566) (lf 8707800028486463782924) (lf 118209782145171)) (node (lf 136901614297269) (lf 1116987276057215004) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820749) (lf 116560312827956) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1130537656955863062) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284114751620) (lf 109964249628744) (lf 8707610881700160389140) (lf 1026915284114751620)) (node (lf 8523341855) (lf 6715389548831227346974) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1135043458425126976) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1071957876786708536) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 10939367440) (lf 7305586267904576503816) (lf 2617434119)) (node (lf 25841409253391) (lf 774706000279355408) (lf 936838889426518052) (lf 25841409253391)) (node (lf 114912455598217) (lf 9371729710346070769708) (lf 114912455598217) (lf 114912455598217)) (node (lf 16309182643) (lf 1130494775062216712) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 1144003926154002462) (lf 8781316788803793485836) (lf 26939175837705)) (node (lf 134702591025317) (lf 963880277192015888) (lf 936857581124190278) (lf 134702591025317)) (node (lf 65426780905495) (lf 8265006131814288850990) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 1130512367651176462) (lf 1007731) (lf 1007731))) (node (node (lf 253979) (lf 1008913530995081268) (lf 6493992582353198022670) (lf 253979)) (node (lf 1564861) (lf 8264952078723155656732) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 7822284278442500816950) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1062939682415673380) (lf 3440925) (lf 3440925))) (node (node (lf 2617548809) (lf 117658683621452) (lf 8707800032884510294036) (lf 2617548809)) (node (lf 12953559225) (lf 8264925058224903012382) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 1117015866312753224) (lf 7986815079) (lf 7986815079)) (node (lf 3211609) (lf 1130537660042870852) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 1130538760359821392) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 2031811) (lf 8781397859094644441110) (lf 1400875)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 1135030259721961548) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 774708756574732316) (lf 7231916385199915925512) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 1008900880973791248) (lf 882796793409601574) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 7822320301741961707564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461493) (lf 1130538755527983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645553156114) (lf 963864889196724268) (lf 7305658327697637818380) (lf 10182981059645553156114)) (node (lf 93696104730988573316399126) (lf 1144031961552699408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 189122443133000) (lf 9371900848231422787630) (lf 189122443133000) (lf 189122443133000)) (node (lf 1148555360443678910) (lf 936833944576983060) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819095695) (lf 1144014369366499382) (lf 7674674275065304383502) (lf 12819095695)) (node (lf 8389140541) (lf 8265042150715703230492) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 8265105215404137693238) (lf 876645) (lf 876645)) (node (lf 3506477) (lf 1130537658029604902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1130538762373087342) (lf 1089541)) (node (lf 59926403915789) (lf 1135024762163740739) (lf 7305658340891777351716) (lf 59926403915789)) (node (lf 963880284776317062) (lf 117658348077086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 16913465468) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1008913529384468508) (lf 7674737322161552801800) (lf 42334217805837)) (node (lf 105564995961004) (lf 900818886352863248) (lf 8781532981377116962864) (lf 105564995961004)) (node (lf 14430134419) (lf 1117009267363840044) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538359) (lf 891797947766325260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777031044682629126) (lf 11678277678) (lf 828739304229896204) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 1116979579475705884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1116998272784269364) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 1130504671606538262) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 6125057704176870785044) (lf 1368227)) (node (lf 16980091037) (lf 9298113862040845713436) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 123158187999296) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 1107982275759226928) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 107213926793232) (lf 6124958618387998687240) (lf 11074183301)) (node (lf 130303739076749) (lf 783712100156669968) (lf 7305739405685070168100) (lf 130303739076749)) (node (lf 57729796874309) (lf 1144050655398182942) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973843120) (lf 9372081019704308629600) (lf 15973843120) (lf 15973843120))) (node (node (lf 783713206178758790) (lf 954852741804097566) (lf 7231763265011608305676) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1144014369366392848) (lf 8707800052675719594040) (lf 31339638464533)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968232630) (lf 1130485979371716622) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10134659209) (lf 864790095440904244) (lf 9076861010750892507148) (lf 10134659209)) (node (lf 12953526453) (lf 783712102170083356) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 138550545711156) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 1130494776941264932) (lf 3457297) (lf 3457297))) (node (node (lf 3691372583) (lf 963880277192015907) (lf 7231952420594004721684) (lf 3691372583)) (node (lf 17114341567) (lf 94568603549726) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 116561655005256) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 891820488761327684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 1597456) (lf 6125057697579801018376) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 864777994168942608) (lf 1062939679261524004) (lf 91277957880799342247591950)) (node (lf 110514207752328) (lf 7896017206044386557996) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936101522781798484) (lf 1130504670667014152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035244958226898321416) (lf 878297596391964716) (lf 6789077436038792790028) (lf 10035244958226898321416)) (node (lf 9002857885867424759972) (lf 116553870311440) (lf 9076861048134287851600) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 109962840309806) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1062934733740933134) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1135014320561684532) (lf 7674584203072756809742) (lf 1269899)) (node (lf 2056381) (lf 100066027552796) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 7896107283534492270646) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 792724804284579878) (lf 3359007) (lf 3359007))) (node (node (lf 7046832167) (lf 138549404860492) (lf 9003074038853966594068) (lf 7046832167)) (node (lf 565315) (lf 7379508364282998194206) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1144050658216755272) (lf 7449927719) (lf 7449927719)) (node (lf 3342681) (lf 1130517868967493702) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 138004682096744) (lf 1335429)) (node (lf 11745468587) (lf 17046986878) (lf 828744801788035094) (lf 11745468587)) (node (lf 1026930679425286276) (lf 9298023791147809767454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162339885) (lf 1144052852273938508) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5033287691) (lf 819744752848519196) (lf 9002803816279254106120) (lf 5033287691)) (node (lf 26941189365777) (lf 819750793317302288) (lf 936839988938145830) (lf 26941189365777)) (node (lf 53331750395921) (lf 963864884029259820) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298276040563618382004) (lf 698139315498287116) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 136352529481772) (lf 9076545758776975998988) (lf 12147925139)) (node (lf 105015777091751) (lf 138555109113872) (lf 105015777091751) (lf 105015777091751)) (node (lf 778323) (lf 9371909855430677545006) (lf 778323) (lf 778323)) (node (lf 8523849825) (lf 1062934734143586324) (lf 8523849825) (lf 8523849825))) (node (node (lf 15100797085) (lf 105558217089088) (lf 7674728318260832927758) (lf 15100797085)) (node (lf 4094009373) (lf 963856087936237596) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 1135043457754038326) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 1130511270421233712) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 6051162634893771505672) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 1135030262339436640) (lf 9002758795676143108132) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 139648580960286) (lf 1646665) (lf 1646665)) (node (lf 1648378493627318318) (lf 1117015867118059604) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 774704907278172292) (lf 1144003926019784732) (lf 936823496263729160) (lf 774704907278172292)) (node (lf 7717953587) (lf 1008905279020367888) (lf 9002947953457562779696) (lf 7717953587)) (node (lf 5704933397) (lf 1117010366875484204) (lf 5704933397) (lf 5704933397)) (node (lf 136905775440087) (lf 76972793487372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 7674728317161321299980) (lf 12282159251)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 8265042163909842763828) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 936833944711200790) (lf 3211529) (lf 3211529))) (node (node (lf 3557138469) (lf 136352529645632) (lf 7674584206371291693076) (lf 3557138469)) (node (lf 4362592303) (lf 9371909845535072895004) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 891813891691561016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 98960543219728) (lf 7305550239107557474312) (lf 1105927)) (node (lf 8707709976289488486540) (lf 900805692213133328) (lf 9002839860469435924516) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 7379481350381815316524) (lf 57729259970569) (lf 57729259970569)) (node (lf 15839396016) (lf 698136016694919176) (lf 15839396016) (lf 15839396016))) (node (node (lf 95668115988614) (lf 963857187447791646) (lf 6051198665889813790732) (lf 95668115988614)) (node (lf 93089501971846011145191444) (lf 954868679756480528) (lf 7674737355146901635140) (lf 93089501971846011145191444)) (node (lf 1098995421161226388) (lf 8264961095818015064110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 1130493675953225742) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416376969) (lf 98961147322420) (lf 6493920524759159963662) (lf 12416376969)) (node (lf 1116998273120780468) (lf 8264925057125391384604) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353237) (lf 1117010367412355124) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 828752501791981604) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 8781478922788425629716) (lf 127005875364007)) (node (lf 12819226783) (lf 1116987276191432734) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 138551887888456) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 1130517868833275972) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 117658683621392) (lf 7674584199774221926408) (lf 11208351879)) (node (lf 105015240155303) (lf 954849988058529808) (lf 9076861023945032040484) (lf 105015240155303)) (node (lf 128656485138570) (lf 7084369473998944649260) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104933028083) (lf 1130512367248523272) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389090457605734408) (lf 864785690951942188) (lf 6125057699778824273932) (lf 10035389090457605734408)) (node (lf 9002857885867424645268) (lf 139646433067024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 954858784151928878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852565098911132447113276) (lf 698140415546802196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606860) (lf 864791194952532022) (lf 6494001589552452780046) (lf 10478164998020038606860)) (node (lf 2056383) (lf 9297978754052024352796) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 963870381587398710) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 1130504672680280102) (lf 3490079) (lf 3490079))) (node (node (lf 3825606693) (lf 139651063988300) (lf 6789140491931134230550) (lf 3825606693)) (node (lf 1614019) (lf 1116991674238009374) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 2031692) (lf 16040911047) (lf 16040911047)) (node (lf 3539291) (lf 1130533262130511942) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 138005219033192) (lf 1335431)) (node (lf 15772016811) (lf 963886881576763476) (lf 8781532967083465801750) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 7822320294045380313118) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13429720636300764741676) (lf 139652204838996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 89620667269148) (lf 828737105206640648) (lf 11476787339)) (node (lf 4362477613) (lf 11677319184) (lf 9076861025044543668262) (lf 4362477613)) (node (lf 12396644407632368042000) (lf 1144008871808434220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 747682759690207244) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 1144008874291871788) (lf 7674638245168773726220) (lf 12147925125)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1135043457217167406) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 1130537656821645332) (lf 3162371) (lf 3162371))) (node (node (lf 1843357) (lf 13087801408) (lf 891790798524825614) (lf 1843357)) (node (lf 12953559213) (lf 1144000075715411996) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 8265042170506912530496) (lf 942147) (lf 942147)) (node (lf 3359031) (lf 1130517867491098672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 7305541231908302716936) (lf 4630814725)) (node (lf 95119232770189) (lf 138555109433468) (lf 7305703376888051138596) (lf 95119232770189)) (node (lf 40136939708425) (lf 9298113863140357341214) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 1117015867252277334) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 810737553727979550) (lf 1098953083654569992) (lf 774704907278172292)) (node (lf 12282388627) (lf 864791188308672528) (lf 882806689014251576) (lf 12282388627)) (node (lf 7852433429) (lf 9298167914032467279916) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421687) (lf 1062934733606715404) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429708439) (lf 136351120121902) (lf 7674737324360576057356) (lf 14429708439)) (node (lf 4362543157) (lf 94568469331996) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 963869282075770932) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1062934734277804054) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1144019869408149568) (lf 6789149498030877360148) (lf 125906229502117)) (node (lf 4228309023) (lf 1135043456009207836) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 9371909865326282195008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 101165472481336) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 107215269134352) (lf 7231790284410349322248) (lf 4764803079)) (node (lf 26941189349415) (lf 1008892084880637968) (lf 8781532974780047196196) (lf 26941189349415)) (node (lf 7047028745) (lf 7895990184446622285868) (lf 7047028745) (lf 7047028745)) (node (lf 16443662547) (lf 698140414741495816) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 136350045593630) (lf 7231790286609372577804) (lf 44531361898509)) (node (lf 101716973740197) (lf 1144019866924613648) (lf 9002947964452679057476) (lf 101716973740197)) (node (lf 5839151127) (lf 7379562416274619760686) (lf 5839151127) (lf 5839151127)) (node (lf 16712122552) (lf 828747553117241358) (lf 16712122552) (lf 16712122552))) (node (node (lf 1515657) (lf 954862082686738484) (lf 6124994650483552600078) (lf 1515657)) (node (lf 516139) (lf 810733699934355484) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1135043457619820596) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 891802896575283236) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981061849222) (lf 1597516) (lf 8707745989688981749780) (lf 1035927981061849222)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1117009269242888264) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 1130533261996294212) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 16644333584) (lf 6494001586253917896712) (lf 13356032135)) (node (lf 96218744414351) (lf 1144001175226662928) (lf 9002803832771928522790) (lf 96218744414351)) (node (lf 44535388872717) (lf 105564659515436) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 137997836943368) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 107213927055404) (lf 7305649320498383061004) (lf 14161191059)) (node (lf 34638441930775) (lf 2031632) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 1144009971320061998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054572732) (lf 1130494775867523092) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14832345229) (lf 13087719478) (lf 747675610448707598) (lf 14832345229)) (node (lf 1400987) (lf 105563585773596) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 1144014369366573110) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 936839992360697894) (lf 3260711) (lf 3260711))) (node (node (lf 7046897701) (lf 14362632278) (lf 738672809240461334) (lf 7046897701)) (node (lf 1613893) (lf 7822239229252087496734) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1008922871206674508) (lf 15503777959) (lf 15503777959)) (node (lf 3309923) (lf 114359612014672) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 1098992668690514000) (lf 155653)) (node (lf 7046897673) (lf 15033983072) (lf 7231871356900223533078) (lf 7046897673)) (node (lf 97926681115941660810297348) (lf 9371765731446508404766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 136353803845708) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205138888510980100) (lf 139646432993296) (lf 8707610875103090622472) (lf 9740205138888510980100)) (node (lf 8781442908838841073806) (lf 94563100622864) (lf 828753597881057318) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 9371810775139363586092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641205941) (lf 1098963530357309448) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190509587) (lf 954857684640227372) (lf 6494001588452941152268) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 1135023662652096528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054145634376) (lf 139649654702126) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 115457101795695841518534718) (lf 882790749048438804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 136351656206390) (lf 8707655914397899292686) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 900805692481929244) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 139650191573046) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 1130533259983028262) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1108015261108060268) (lf 1335443)) (node (lf 26941055082509) (lf 1144030862041055299) (lf 6494001601647080685604) (lf 26941055082509)) (node (lf 118210990497927) (lf 136350045667358) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484269) (lf 16644833376) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740957921293) (lf 954852741669879836) (lf 8781532959386884407304) (lf 24740957921293)) (node (lf 11879702701) (lf 1144009971319816208) (lf 9002839867066505691184) (lf 11879702701)) (node (lf 16309199059) (lf 139649520484396) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086115580952630) (lf 1130504670935449612) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 30238650327059) (lf 864786796906020910) (lf 7231952416195958210572) (lf 30238650327059)) (node (lf 135801968320663) (lf 7822131141761518780444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 7379562419573154644020) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 792718756635082774) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 963875879145463872) (lf 7674521155976508391444) (lf 352291)) (node (lf 16980091061) (lf 139648446742556) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1144019866924712000) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 1071953478740197424) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 89620801110032) (lf 9076428662987640897544) (lf 10000375941)) (node (lf 103915728511117) (lf 1144052852273938499) (lf 9002803831672416895012) (lf 103915728511117)) (node (lf 4899528713) (lf 9298167906335885885470) (lf 4899528713) (lf 4899528713)) (node (lf 16040730801) (lf 9372081014206750490710) (lf 16040730801) (lf 16040730801))) (node (node (lf 25840603750411) (lf 10940039198) (lf 6124958620587021942796) (lf 25840603750411)) (node (lf 31339638579221) (lf 1008906378532012048) (lf 891813888269008952) (lf 31339638579221)) (node (lf 134705007206597) (lf 7084360467899201519662) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 1107970729880502284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782210711) (lf 1144009971319988270) (lf 1062926485121990668) (lf 118209782210711)) (node (lf 12953526455) (lf 9297933718055750565916) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 117659824472116) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 1107970730551590934) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682161262724) (lf 13423108168) (lf 6789194534027151147028) (lf 1026919682161262724)) (node (lf 12953575607) (lf 7084324430306089467934) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1144050657679884352) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1130534360702631992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 13086851088) (lf 7674521149379438624776) (lf 4764917767)) (node (lf 61026049777679) (lf 783713199668314128) (lf 8707800041680603316260) (lf 61026049777679)) (node (lf 114362699792580) (lf 810742496027377708) (lf 114362699792580) (lf 114362699792580)) (node (lf 9224480056519836713138) (lf 792718755695558664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 1144001175226966046) (lf 6051207673089068548108) (lf 44531361882121)) (node (lf 134702859460773) (lf 1008916274136809488) (lf 1062958370959196230) (lf 134702859460773)) (node (lf 135804116164807) (lf 1116998272381616174) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 936833944174329870) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 136351522775092) (lf 6789140487533087719438) (lf 1286299)) (node (lf 1548467) (lf 1116991674103791644) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 8265006136212335362102) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1071946881670430756) (lf 3473693) (lf 3473693))) (node (node (lf 7046750245) (lf 123156241842252) (lf 9002947938064399990804) (lf 7046750245)) (node (lf 12953559217) (lf 9297942726354516951070) (lf 12953559217) (lf 12953559217)) (node (lf 7047274567) (lf 9298167929425630068808) (lf 7047274567) (lf 7047274567)) (node (lf 3227993) (lf 1107993270875504708) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 129752774836328) (lf 1106053)) (node (lf 3154485291) (lf 16912769148) (lf 7231916392896497319958) (lf 3154485291)) (node (lf 125907571875973) (lf 7822284265248361283614) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 1144037459110920268) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 878296495806578716) (lf 7305703361494888349704) (lf 1006739467)) (node (lf 1450033) (lf 136350984929296) (lf 8707745999584586399782) (lf 1450033)) (node (lf 1712209) (lf 8265042159511796252716) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 698136016963354636) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645083369476) (lf 1008900885470511148) (lf 7674593209172499939340) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 136354475016208) (lf 101717107957927) (lf 101717107957927)) (node (lf 189122443116616) (lf 8265105211006091182126) (lf 189122443116616) (lf 189122443116616)) (node (lf 1148555360443547838) (lf 1130517865612050452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140077751713934) (lf 900825483422752832) (lf 828740403741523982) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 9371846795140289593372) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1117015865104793654) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 828759098861748272) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3416479) (lf 5239505895649074839560) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 1144031961552699427) (lf 7674593222366639472676) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 123155906297886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324271) (lf 17047683198) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017446539126980612) (lf 136350381867036) (lf 891787499989942280) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 98961147199504) (lf 7674737344151785357360) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9298113870836938735660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672231) (lf 1130512367516958732) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10256777044238822162438) (lf 11677491246) (lf 8707691942095406694412) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 9297870667660967264284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 900818886621462580) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 882790749182656534) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 1008911876090257472) (lf 6493992585651732906004) (lf 1400995)) (node (lf 9298023808193998979228) (lf 9371900838335818137628) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 16644571200) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1130538758212337712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 95668450738192) (lf 6493893499862860808200) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 810733698323546128) (lf 7674674287159932289060) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 9372080983420424912926) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723101360) (lf 1144052860461236348) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 86871016292486) (lf 954849988058832926) (lf 7674485122781442850828) (lf 86871016292486)) (node (lf 64325255864357) (lf 900825483422728208) (lf 1098979471933636664) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 7084369475098456277038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 738668406630473742) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376981) (lf 864790088998453300) (lf 9076897039547911536652) (lf 12416376981)) (node (lf 136902151184565) (lf 95667980976156) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369885) (lf 139650057355316) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 792723704772952100) (lf 3178773) (lf 3178773))) (node (node (lf 6912663591) (lf 963880284506996808) (lf 7674674278363839266836) (lf 6912663591)) (node (lf 12819292335) (lf 7822194193255813709854) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 117661166649416) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 891820486613844036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 116559171977232) (lf 6493992579054663139336) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 900806791724777488) (lf 1098968476817358884) (lf 91277957943850287122169870)) (node (lf 114362699792520) (lf 8264952087519248678956) (lf 114362699792520) (lf 114362699792520)) (node (lf 13724936101522781667380) (lf 882790748243132424) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 7231799293808627335180) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 123151745384464) (lf 1108015258624950376) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 7822320302841473335342) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1130533258372415502) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 738668411193950222) (lf 1286173)) (node (lf 1564851) (lf 7822239228152575868956) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 8265042165009354391606) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 792724802137096230) (lf 3408159) (lf 3408159))) (node (node (lf 3825524745) (lf 138551552344140) (lf 9076861015148939018260) (lf 3825524745)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 14227767372) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 108862053875782) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 134150821412968) (lf 1597573)) (node (lf 11611234443) (lf 17046683715) (lf 7305793441184017317910) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 9371810767442782191646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 117661971955796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 7231952413996934955016) (lf 9597722763)) (node (lf 4362477615) (lf 864786790262095888) (lf 1062940778773151782) (lf 4362477615)) (node (lf 53331750363153) (lf 1008900880974053420) (lf 53331750363153) (lf 53331750363153)) (node (lf 9150688575524852891828) (lf 666609718919331852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10537312389) (lf 1135001675037114412) (lf 6789194529629104635916) (lf 10537312389)) (node (lf 105015777091735) (lf 139654620758032) (lf 105015777091735) (lf 105015777091735)) (node (lf 778315) (lf 1117015864567922734) (lf 778315) (lf 778315)) (node (lf 8523849793) (lf 1130533258775068692) (lf 8523849793) (lf 8523849793))) (node (node (lf 1581215) (lf 107215269232704) (lf 882783599270068238) (lf 1581215)) (node (lf 8389107757) (lf 1008892084881031196) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1144050657008795702) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 891809493645049904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 6124949611188743929864) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1135030264486920288) (lf 9076545771971115532324) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 7896161313535881281566) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 9298167936022699835476) (lf 17114718443) (lf 17114718443))) (node (node (lf 85771370446980) (lf 1144021518205829148) (lf 9076734907762302648328) (lf 85771370446980)) (node (lf 12282405043) (lf 136351521865744) (lf 9076861030542101807152) (lf 12282405043)) (node (lf 46734814781461) (lf 9298122878036193493036) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775440055) (lf 85221547245580) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429642899) (lf 963865988708352046) (lf 882782499758440460) (lf 14429642899)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9371846808334429126708) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 1130517865746268182) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338053) (lf 1135012670153392192) (lf 738671709728833556) (lf 29140078338053)) (node (lf 4362592287) (lf 1117015863359963164) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1117009268706017344) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1130512370469748792) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 107214463729680) (lf 7674485120582419595272) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 85767007469584) (lf 7674728330355460833316) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 783720898263105580) (lf 7047094345) (lf 7047094345)) (node (lf 7986913395) (lf 1130481580922486792) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 963877533244899358) (lf 6124985642184786214924) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 1008911876090232848) (lf 891820485338775620) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1116992774823395374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712122612) (lf 747682759824424974) (lf 16712122612) (lf 16712122612))) (node (node (lf 1220745) (lf 12080930868) (lf 6789068429939049660430) (lf 1220745)) (node (lf 499763) (lf 1116988375568859164) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 1117015864970575924) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 828752499644497956) (lf 3162391) (lf 3162391))) (node (node (lf 819750800901554310) (lf 622627) (lf 7305793440084505690132) (lf 819750800901554310)) (node (lf 17114325167) (lf 9297933719155262193694) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 139651399532616) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 107762542248004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 117660831105040) (lf 738665112659066888) (lf 13355835527)) (node (lf 97318524477583) (lf 1008893184392282128) (lf 6789194543922755797030) (lf 97318524477583)) (node (lf 59928551710789) (lf 100067101294636) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641320661) (lf 936833943771676680) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 878307491996762156) (lf 6493992581253686394892) (lf 1543675923)) (node (lf 1499191) (lf 14227767312) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1008901980485681198) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 1130485979774369812) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663780156267462668) (lf 100066497495094) (lf 6789149494732342476814) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9371765730346996776988) (lf 1466539) (lf 1466539)) (node (lf 1144037465621446814) (lf 1008906378532192310) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522847) (lf 882796796832153638) (lf 3522847) (lf 3522847))) (node (node (lf 3288637449) (lf 14228414548) (lf 7231862349700968775702) (lf 3288637449)) (node (lf 1630403) (lf 9297969747952281223198) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 16912449612) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 1130534361642156102) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3162487) (lf 1071986464089030764) (lf 1597575)) (node (lf 15771984011) (lf 1008922875703066708) (lf 891795196571336726) (lf 15771984011)) (node (lf 12027664485213765386246) (lf 8265042151815214858270) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980484331) (lf 123159664394326) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 85767007789084) (lf 7305793433487435923464) (lf 13624270987)) (node (lf 3288702993) (lf 954858784151683088) (lf 7231952435987167510576) (lf 3288702993)) (node (lf 15101206729) (lf 117659287601196) (lf 15101206729) (lf 15101206729)) (node (lf 69826975031351) (lf 1130494775330652172) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295408773) (lf 1144008871808360492) (lf 792710507210866700) (lf 14295408773)) (node (lf 135802102669463) (lf 6715326497336932417564) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1144050656471924782) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 1107970730417373204) (lf 3195139) (lf 3195139))) (node (node (lf 1843393) (lf 954868685058244672) (lf 936826794798612494) (lf 1843393)) (node (lf 12953559197) (lf 117658213859356) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 12885524544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 96767425970224) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 7674476113383164837896) (lf 9463472261)) (node (lf 130303739125901) (lf 138555109695612) (lf 7674638258362913259556) (lf 130303739125901)) (node (lf 5436416071) (lf 8265105202209998159902) (lf 5436416071) (lf 5436416071)) (node (lf 17114718383) (lf 9298167937122211463254) (lf 17114718383) (lf 17114718383))) (node (node (lf 94568470126724) (lf 819744752982736926) (lf 1107960283043528712) (lf 94568470126724)) (node (lf 16308953267) (lf 100060658843664) (lf 8707746009480191049784) (lf 16308953267)) (node (lf 64327135043605) (lf 9371954890327439704108) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1130533258238197772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 891789699013197836) (lf 12282159239)) (node (lf 1405158271937331252) (lf 7822194192156302082076) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 1008905279020564532) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1130533258909286422) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 1144019866924638272) (lf 7231871355800711905300) (lf 125905692565637)) (node (lf 8523341879) (lf 1144050655263965212) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1117015865775882304) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 138001058168888) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 109955994902544) (lf 666607518621007880) (lf 1543626759)) (node (lf 26941189316623) (lf 136349911056400) (lf 7674737337554715590692) (lf 26941189316623)) (node (lf 114912455614661) (lf 8264925065921484406828) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662515) (lf 1130485978969063432) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 1134996726899245086) (lf 7674512144379207122956) (lf 26939175854089)) (node (lf 134702322573477) (lf 109956263641104) (lf 1062957271447568452) (lf 134702322573477)) (node (lf 7986667591) (lf 105564793733166) (lf 7986667591) (lf 7986667591)) (node (lf 16712106168) (lf 1130504671069667342) (lf 16712106168) (lf 16712106168))) (node (node (lf 101165137297544) (lf 954870335466537012) (lf 6493929531958414721038) (lf 101165137297544)) (node (lf 417835) (lf 98966515908636) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1144050656874577972) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 1130512369127571492) (lf 3326231) (lf 3326231))) (node (node (lf 8486322024707295297670) (lf 116559171977292) (lf 8781532965983954173972) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 7379481342685233922078) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1099008066820014244) (lf 9298113886230101524552) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 1071964473856475204) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7305658333200028598407) (lf 138549404860432) (lf 6789149491433807593480) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 783720896249823248) (lf 9076590809066900946982) (lf 105015105872015)) (node (lf 59928820162573) (lf 7896071249239915102252) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028069) (lf 1062934733338279944) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 11544059948) (lf 7674584201973245181964) (lf 12013723795)) (node (lf 31339772698647) (lf 16912449552) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 117659421818926) (lf 6510272597) (lf 6510272597)) (node (lf 1139548160517701820) (lf 792718756500865044) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8117414155484147122316) (lf 954863187500105782) (lf 6789194530728616263694) (lf 8117414155484147122316)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 6510321745) (lf 116560447045686) (lf 6510321745) (lf 6510321745)) (node (lf 3309863) (lf 1130517866820010022) (lf 3309863) (lf 3309863))) (node (node (lf 7046733833) (lf 14362001475) (lf 8781388851895389683734) (lf 7046733833)) (node (lf 46734412161093) (lf 7896026205547059920926) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258185) (lf 136353669611596) (lf 7047258185) (lf 7047258185)) (node (lf 3178857) (lf 138002668781648) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 1130537660848177232) (lf 90119)) (node (lf 10920724719606016802824) (lf 2031779) (lf 7674593214670058078230) (lf 10920724719606016802824)) (node (lf 97926681115943859833552900) (lf 7379562407478526738462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 1144031961552699468) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 139651063988240) (lf 9002758780282980319240) (lf 13490004103)) (node (lf 8781505959783715651726) (lf 11543085072) (lf 9002839861568947552294) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 900814488574951468) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905641074869) (lf 1130537656016338952) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 954870334929666092) (lf 6789149493632830849036) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1144030862041055248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189122443133012) (lf 8265096203806836424750) (lf 189122443133012) (lf 189122443133012)) (node (lf 140204310388927) (lf 1130511268542185492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960982613777399822) (lf 1135007172595253302) (lf 9002803819577788989454) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 8265096208204882935862) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440941) (lf 1130534359494672422) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1130538762238869612) (lf 1597587)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 6789149506826970382372) (lf 59926672416805)) (node (lf 127008023044231) (lf 1134993975838081054) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 138553498501216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143965709) (lf 963856087935901724) (lf 9002893888271801679880) (lf 42333143965709)) (node (lf 12953460911) (lf 819754091852234768) (lf 7305793455477668479024) (lf 12953460911)) (node (lf 14295916691) (lf 7896161321232462676012) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672243) (lf 882790748511567884) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832447049751) (lf 95668450983982) (lf 7305739392490930634764) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7895918118056491204636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 105565196386356) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 1130500273559961622) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 963877535526600768) (lf 675621314945531924) (lf 417827)) (node (lf 12684992669) (lf 8265096193911231774748) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 116561118134336) (lf 1876131) (lf 1876131)) (node (lf 3440955) (lf 1130534360165761072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 94568939094032) (lf 5534662808028219293704) (lf 11074117765)) (node (lf 130304007577741) (lf 1144052856904466556) (lf 9076590807967389319204) (lf 130304007577741)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906513073) (lf 1135043460572610656) (lf 15906513073) (lf 15906513073))) (node (node (lf 25840603750407) (lf 10603749406) (lf 6493893502061884063756) (lf 25840603750407)) (node (lf 29140480991253) (lf 136351656099856) (lf 9002902921859335503928) (lf 29140480991253)) (node (lf 121510330671253) (lf 7379508373079091216430) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363734) (lf 1130538755796418572) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7896026205551422750854) (lf 1144021519413788718) (lf 1098955282677825548) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 9371720694350722990108) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 123157382692916) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 1130538756467507222) (lf 3408145) (lf 3408145))) (node (node (lf 8412526040113556504708) (lf 13422362691) (lf 7231916391796985692180) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 7379472335485979164702) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 13422395464) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 1130537659237564472) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 1335312) (lf 675614717875765256) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 810734797835190288) (lf 8781587017975575740452) (lf 91276186993368266130636814)) (node (lf 936859236700815496) (lf 98967589650476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 1130500272620437512) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 1144021518340046878) (lf 6124994649384040972300) (lf 44533509398541)) (node (lf 134702322458773) (lf 1135017065582231568) (lf 1107994367903989830) (lf 134702322458773)) (node (lf 118211661586583) (lf 9298023799943902789678) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 85221681463310) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 136352529547316) (lf 7231862345302922264590) (lf 1302683)) (node (lf 1548459) (lf 9297969746852769595420) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 9371810780636921724982) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 1130534359360454692) (lf 3490077) (lf 3490077))) (node (node (lf 3825606695) (lf 123158389325900) (lf 1062930883168501780) (lf 3825606695)) (node (lf 12953526449) (lf 9371729702649489375262) (lf 12953526449) (lf 12953526449)) (node (lf 7047274535) (lf 9371954905720602493000) (lf 7047274535) (lf 7047274535)) (node (lf 3277145) (lf 1130538759554515012) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 138004547862632) (lf 1138821)) (node (lf 7181033515) (lf 16912449603) (lf 8781442895090918227990) (lf 7181033515)) (node (lf 1026937276696404162) (lf 8265006123018195828766) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9224444023324234301610) (lf 138555109113932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 7674638242969750470664) (lf 5033271307)) (node (lf 3288719405) (lf 1135001672419213328) (lf 8781532975879558823974) (lf 3288719405)) (node (lf 53331750395977) (lf 11543347244) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298276040563618513108) (lf 639588121155059724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645553156100) (lf 1008913530458210348) (lf 747674510937079820) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 1135030259721961488) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 1117010367009701934) (lf 761931) (lf 761931)) (node (lf 1148555359906676926) (lf 85222084116500) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302685) (lf 900827140743299136) (lf 8707691943194918322190) (lf 1302685)) (node (lf 4094074909) (lf 10469605404) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 9298167919530025418806) (lf 827459) (lf 827459)) (node (lf 3408175) (lf 1130504673351368752) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 5460866824533992112136) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 1144031964036055126) (lf 747687705076613156) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 16644292638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 139654889193596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049483) (lf 1134996726765027356) (lf 8707754990291166740488) (lf 95118293049483)) (node (lf 3691421747) (lf 12080021520) (lf 891809490222497840) (lf 3691421747)) (node (lf 1744981) (lf 9371900847131911159852) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 936833944040112140) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044239291965446) (lf 13087653934) (lf 8781478918390379118604) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 9371657643955939688476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 109963242962996) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 1130511268676403222) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 136352328081472) (lf 6789140490831622602772) (lf 1466531)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 138551351017536) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 882806692436803640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 107214061027344) (lf 6789041405042750504968) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 819740897712504848) (lf 828752498369429540) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 6715398563727063498796) (lf 7047028805) (lf 7047028805)) (node (lf 130857723101360) (lf 698134917183275016) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95667109314694) (lf 954870333990141982) (lf 639588119879991308) (lf 95667109314694)) (node (lf 64325255864341) (lf 105558217064464) (lf 1107986671322595384) (lf 64325255864341)) (node (lf 990909030104334484) (lf 100067235512366) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957162926262) (lf 738675560569667598) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237129) (lf 878307492533633076) (lf 6051198666989325418510) (lf 1237129)) (node (lf 16711622837) (lf 7822203199355556839452) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 8265096207105371308084) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1130500274499485732) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120685952352403462) (lf 1008916280780783688) (lf 828743702276407316) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 123158724870216) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 1130512371275055172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 116553870237712) (lf 6789140484234552836104) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 86866519113744) (lf 1107975676206317604) (lf 91277957943850287122137102)) (node (lf 114362699776136) (lf 1116991675177533484) (lf 114362699776136) (lf 114362699776136)) (node (lf 13724904574675183108148) (lf 1130511267736879112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389090457605750796) (lf 819749701120606252) (lf 7674521151578461880332) (lf 10035389090457605750796)) (node (lf 9002839869819446395028) (lf 16643620880) (lf 9076870070726705397868) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 8265042160611307880494) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566573) (lf 1098963530759962638) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478020865789331144716) (lf 1144013269854871604) (lf 8781388847497343172622) (lf 10478020865789331144716)) (node (lf 1564843) (lf 8264961085922410414108) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1117002670965063734) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 1130500274633703462) (lf 3440927) (lf 3440927))) (node (node (lf 7046897703) (lf 139648916504652) (lf 6125057705276382412822) (lf 7046897703)) (node (lf 614467) (lf 7822230222052832739358) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 14362001484) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 138001997692998) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 138005084799080) (lf 1138823)) (node (lf 15772000427) (lf 17047249022) (lf 882787997316579350) (lf 15772000427)) (node (lf 1026937276495052932) (lf 900806791993557022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788191944845590604) (lf 16644735060) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 878307490923020316) (lf 7305739390291907379208) (lf 11476770955)) (node (lf 3288719377) (lf 900815587817930768) (lf 1098969576328986662) (lf 3288719377)) (node (lf 1513254010118275088) (lf 136350985191468) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9298262528114529304756) (lf 1130484879725854732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147990677) (lf 1135001672419401772) (lf 7231916387398939181068) (lf 12147990677)) (node (lf 135802505339063) (lf 1144052852273938448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007711) (lf 9298167915131978907694) (lf 1007711) (lf 1007711)) (node (lf 8523620417) (lf 1130534358286712852) (lf 8523620417) (lf 8523620417))) (node (node (lf 1843359) (lf 12886237248) (lf 8781532962685419290638) (lf 1843359)) (node (lf 8389107741) (lf 136349911449628) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 109964048269376) (lf 843811) (lf 843811)) (node (lf 3424565) (lf 1130512369932877872) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 6493884492663606050824) (lf 4630618117)) (node (lf 97318390292645) (lf 1144037461594194016) (lf 6789194542823244169252) (lf 97318390292645)) (node (lf 4899528773) (lf 8265096195010743402526) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 9371954912317672259668) (lf 16040943791) (lf 16040943791))) (node (node (lf 94567463469188) (lf 774708756708950046) (lf 1062924286098735112) (lf 94567463469188)) (node (lf 12148170899) (lf 1135006070465789968) (lf 7305793459875714990136) (lf 12148170899)) (node (lf 7852433477) (lf 9371909854331165917228) (lf 7852433477) (lf 7852433477)) (node (lf 136905775308983) (lf 76974069186572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546503) (lf 1008901984982138926) (lf 8707745985290935238668) (lf 10671546503)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 12080218164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 85222218334230) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 8707601874500905631764) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 8265105220901695832128) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 936849887965347896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 100066497314832) (lf 639585920856735752) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 10469212176) (lf 882795693897973796) (lf 8707709976289488437388)) (node (lf 5436416009) (lf 95669054717996) (lf 5436416009) (lf 5436416009)) (node (lf 111830139851395719213236274) (lf 698139315229851656) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 6493920523659648335884) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 136352327270416) (lf 8707755023276515573828) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 9297978763947629002798) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437688) (lf 1130494775464869902) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1515669) (lf 12080144436) (lf 8707529813608332689422) (lf 1515669)) (node (lf 499755) (lf 9297942725255005323292) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 9298167918430513791028) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 1130504672546062372) (lf 3211543) (lf 3211543))) (node (node (lf 1035927981531652258) (lf 1335372) (lf 7674728321559367811092) (lf 1035927981531652258)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 7896161336625625464904) (lf 16443547845) (lf 16443547845)) (node (lf 3490125) (lf 138001863475268) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 123156241842192) (lf 8707601867903835865096) (lf 11208417415)) (node (lf 131403519221927) (lf 136350045290512) (lf 7231916401692590342182) (lf 131403519221927)) (node (lf 59928551710733) (lf 8264961094718503436332) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641320629) (lf 1130517864806744072) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 900814494413422636) (lf 6789140486433576091660) (lf 10134659219)) (node (lf 31339772796967) (lf 14362001424) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 136351119409198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703836) (lf 738675560972320788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537312397) (lf 12215148598) (lf 7231871352502177021966) (lf 10537312397)) (node (lf 1466523) (lf 7379562406379015110684) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 136351656280118) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1130511269750145062) (lf 3309861) (lf 3309861))) (node (node (lf 7046832165) (lf 14227767363) (lf 7305649325995941199894) (lf 7046832165)) (node (lf 1663171) (lf 7084369466302363254814) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 17046683724) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 1130537660177088582) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1130534364192292972) (lf 1204363)) (node (lf 8633859947400709554314) (lf 136353670258772) (lf 1062931982680129558) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 1117002669354450974) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726061) (lf 16644751446) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 107212853313564) (lf 7674728314962298044424) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 1008901980485435408) (lf 7674674293757002055728) (lf 35737416605713)) (node (lf 15034097864) (lf 123156845821996) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086116386390102) (lf 792718755963994124) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14295670933) (lf 1144021519279570988) (lf 8707655913298387664908) (lf 14295670933)) (node (lf 135801968418983) (lf 7084261378811794538524) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 9372080992216517935150) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 738675561106538518) (lf 3219847) (lf 3219847))) (node (node (lf 123158188507292) (lf 954868679756505152) (lf 1107963581578412046) (lf 123158188507292)) (node (lf 16980123837) (lf 123155772080156) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1008911876090331200) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 138000521297968) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 630578721601978376) (lf 10000343173)) (node (lf 103915728511141) (lf 139654621061246) (lf 792723701350400036) (lf 103915728511141)) (node (lf 57729796874311) (lf 1117010365935960094) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712696983726) (lf 9371954913417183887446) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 864780749256523806) (lf 9076861008551869251592) (lf 1171471)) (node (lf 8929043885775664726162) (lf 12214255632) (lf 8781532985775163473976) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 1135043457082949676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 1071933685383413772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642887) (lf 1135002771931029550) (lf 9002902897670079692812) (lf 14429642887)) (node (lf 106115288719541) (lf 7895981168451274506268) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 136351522062388) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 1130534358420930582) (lf 3244301) (lf 3244301))) (node (node (lf 810742502000967812) (lf 1144021520621748288) (lf 7674593213570546450452) (lf 810742502000967812)) (node (lf 4228243487) (lf 6420241643651337650206) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 9298167925027583557696) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 1062950677531951160) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 109962102112272) (lf 9002677715489687502856) (lf 2617368583)) (node (lf 61026184060967) (lf 1134992876326060048) (lf 891802893152731172) (lf 61026184060967)) (node (lf 110514274869385) (lf 1116988376642601004) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880275) (lf 738675560167014408) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 1134993975838007326) (lf 666609717644263436) (lf 44531361898505)) (node (lf 103916265447589) (lf 13422362640) (lf 9003074065242245660740) (lf 103916265447589)) (node (lf 5839052823) (lf 7822284274044454305838) (lf 5839052823) (lf 5839052823)) (node (lf 1024123) (lf 882790748645785614) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 963869282075697204) (lf 8781325797102559870990) (lf 1269787)) (node (lf 1007667) (lf 7822230220953321111580) (lf 1007667) (lf 1007667)) (node (lf 8523620447) (lf 864791189114060854) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 90170356203556) (lf 3375389) (lf 3375389))) (node (node (lf 3288653861) (lf 116553870311491) (lf 891794097059708948) (lf 3288653861)) (node (lf 12953575609) (lf 95668115193886) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 9371900862525073948744) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1130534361507938372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 138546787147792) (lf 7305658325498614562824) (lf 1122313)) (node (lf 131403384938639) (lf 810742494416699408) (lf 7231952430489609371686) (lf 131403384938639)) (node (lf 59929625468997) (lf 8265006130714777223212) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028053) (lf 1130533257969762312) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 738667311682322444) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 17046683664) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167561) (lf 123156980039726) (lf 5839167561) (lf 5839167561)) (node (lf 9335178535360133824700) (lf 1130500273425743892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 7231916388498450808846) (lf 1302559)) (node (lf 2056347) (lf 1116998271173656604) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 123157516910646) (lf 794717) (lf 794717)) (node (lf 3424553) (lf 91269867831334) (lf 3424553) (lf 3424553))) (node (node (lf 3825606665) (lf 14362894422) (lf 9076536757075279380502) (lf 3825606665)) (node (lf 97926681115943860034904130) (lf 8264961087021922041886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1621353597059760200) (lf 1135023662652096588) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211625) (lf 1062963871671484496) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p34192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf729dec3ed281903ee07d8536898f131c9de53e9897a10161f5840483bb01dc0d5832503b94996a1a923d24c649949f4543783de48b2a1ad263040641caa02c1ab280950c602c9431035648b2a19c1ab06364cc2a18c05900ae48b48fc940586324cc29fac075268943f62fc93f4901701ec9a144eb89d65012216c3f5085913be1fa807909de10ba3fcc59d101620a43fc442d886610b220ad16b082a035c02490fc900b20a4402542f8b9a12f4337480d903e20323d1c8390f460d82a16c0f5285712e401c810ca85312ec284542787420bc220ec3ed08394f5627182ff27a950961d282e8a84706ac99844d78d6e0cb2269c4d30a3a135a3f5c75d0f5a1faaa10c6b709ed507e1f98414a83b107ca0dc0c9279e1f2aa0cc52d0a4e13c2a0bc03d01151d564138754a82b0fcc02484128d431c0c3505413a2d6035c87e53f383564fcaa08c7bd097220a43f1850ca81f180430d540d89be1082a05c6610701502607a812c8313062406654078b5a16bc014540589ca14daa01c5e9083d500635385baa7ff016c9f653fd8cba0e02191c31f06460e0240dc1ab03b519ae01984b709f219ac3e1c81b0f852076413881ca7f71ccc04253f9812a033a9fbc00502594fd618d81daa7e70d240ed53f18ec21db29cbc21b07011a969cb87bc8d431a942c986a0a7df00cc27c53ed87da17b426e8420a7d701340ae53e9a7d641cc03693e924594fae0f88083245a01ec92e85e507da01dc8fc805309be4f94210424582ae493211cc24504720e029f4c1ef02b649329f2c7cf27ca17fa932c00d002e16fc9328247016d4f9e2d8863ea7cb1fd440153e3a71a1ff227cc3eb0b9a12dc20244f789ee149427c53e180f64d329efc4a309e94f7632c85d70b754f6e0aa91b2a7b312e420253d5a7a64f5409647b787e61eda9ebc3ed084204ac9ead3cb0f994f4e2f684e308411ce63fa8738865f17dc037842e865b0cb41b6832ea7a31c3431f53cf903e1d0a9e6c6590da61b32214c3f508514f2e407875885e701d421642ef85e60d94177533180f64cc29e4c13b0ae213d29e3c1190aaa13429e2c5210a360f4438653c38d621d4a34cc1a9008e06fa349c6990b461a4a387c36b06c61c3a9e0c8310f13204c3c453bf841a09b29dec4c30a6d4eee04a80b2a773196434843178cb2175c3484311862e0c441c053b7879a0c9a9dac09501951b3e04a80b68d971b2c2d586ce83bb17e40ee448b878e122a9d9c0cf042a025412a53b187e6153c20b479f904a1e7a9d7c24f04ae085405a53ad8d921b1c19284f2a757025405a53a982d6059405a53a7894a19929d2c7c9102f20a440b53a3812a03329d0c1ad042a00a29cfc01b0b754e762f7841f87da107a40cc80f10314e6e15a8380a73306ac2fa85baa72f20a43995395a71a1f629c9c7c7104e1cc29b4c01926d14e4610982808fbf20943ef538f8b761ba432f853688070fac201441b87da106a9c6c8270f8d4e263749388a7170fac2e1844b08054e2632d8536a70f1a3437d5385827615c40c640bd8ae60f5c38740b98172003c05e5383892603ba9c0c6e70ade1b0c386537f8e160c6c144537d8d1219e42dd46fd8dce0f2c2b5870d0be20e7c2a886fd0c0a4de2287c56b26f5122e10982a3050d121e243850f09154dee37383cb0e1d4de637286fb0dfa19642e885baa6ef06a402085d905c6071238fc04d08211c76005871f0e394dd63058472886301e421853738dce1a9c38685250cc910c61fa84ef0bee10c29b8c3d50e211cde9ad8736a6df06ac18c81da8ea70f4438547278e4e1d4a262c3ab033d130626084c50a6d4db62bb819ea6d717e436d427b813609ec0655369803e03323f3c6870db11c8e39187e70a114d9e9798b9701522d0a388c6e70e214d961f981a9009e00a2172c2dd05ca0e029b1c4af0a114d862e98416a64f002400093268e9f20a43a74809904e202240dc72710354d7e2ed804f08254c9e08693270a114d7626c8508813f05ac04f427384e609c41c0535b901e1f9a215c3f508554d661fa842ca69b0fd49a65357854e4d561e383e8a6a715bc9a8c6e70e1d4d3e37381dd0bea17e4388534d8bf610b29a5c5f903b54d260d581dca68f084c143534587ea10c29a1c3f50bf610c29a0c1ab0bf6077299fc7bf0e7f207c39f533d8f821d464078750900f207c403533b8cb21a3a99cd3290a094c9e993874ea66f15441d293358dca1bf2999c8290f794cc62fd81daa65f201c40f87be8f0b20b43c2532d87364c4a995c50926531ef4993c8290fc54c963cb88250ec51c2e373870aa6471ef441487fea643059c0b580cc905f1e5c412882ea63f084c141531d8b3e1b2298dc72d10654c662f886c8a62f0dd41455315835a06bc1c053138426094a988c36705054c3e034808b001e033297fc3b125fd1cae395874b01dd4c363d88761905a1d82985c7b10f2b20b43ca530987ee0fe429b485f90c2217c0145307872a153497c5305856a4c0e10983a107014c060b0854d02e14bfe15783088f6f175c20a4779904e1de2068c0d1002e034a397c72f0f6d1e4640987908f1b20e43c640f781ee00a297ec4a309a120ae416882aa5f71ebc3b5c8390ed51dce3fb8772906f20e441b472d8e5a1d9a97cc161014a05cc97bc0ef25eb1d844168746a5e74bcc64b80a715194bce05280ab15dd) (ReplayFast.packedGroup 6 0x1c743aa8779080a04a42c480c5039d024e001808f0866117c9d6814f00be068c0f7815523e63d447aa83eb235e03d401c87b909721eec3e0871b0ea24d6c049808d285a04242868509071e15040b9857909b64f563d4875ea7a750443dc53ada4ae07bc92453a78a9e133a97fc03725fd4e761f48365064d4e56270924686630d8c19853878b8e1bbc338538185fa502217dc03909f1023e17d806d282e023a9a7c4dd23fd0bee0ad937f269e053c0aa82fb22ca45b40f7916085f70bec8f9943b24950bee17d8dcd2702137c915538180ba0bf40f7925f236a493426f87cd2796502217dc2fb23f53b4667e8127199d3b36292858693970aec07f48299052493c91381eb246d15f603688268967137c2709260865f1f743df42fb83de47ba047c14f2702430c9a7800322da45647668ed1065e45a41f6806509be17944e584210f921f349e5935b0a1615e42be815502b6453c8b280f5006a5024095871d05f614240478187096635ae3ba8518865f4564037832f102a45c48b0830309c235ac6f0834906594e069bf934f029e4e04001538580da022a9c0cdcd270a4e0426f90e4a70b43ec9c0c0db15bd1ede26587b6a6ff01bc21553758b0214329b7c57303194d862b58586a69f000c9a7806f103d4d7e7ad8f5d0a6d002e9e5800aa69f000c215881ea69b100c2c4841ea6971c6c3dd48399072492a9a0c5e5083d10be2f9842ea663179420f939509314bfe23d938aa5f31b7432c86daa367174c2094839a476080492f482d8a4a1342414c829247e079c917482983de0804912482784ee20962fa81d890431d44005481f88aa10f492f48158bf610ba409c5f92759034e03880d2901f01949eb466b88a219aa3fdc3d126fd1fde1c992f88feb06ac9a747f380e6022a3f8c3f327b91fbe1f693d28dfb1b949c3450f8dfa143a0b8c16102e1060e0b18182830f058c0c346f38dbe1bca0dbc1a1036d05ce0b0817282eb05840ba416f82c205ba1ffc3eb07fd10061f58400880f0fac20347d7866a4bfa0c2c1630309073e0d181ce88430fb421047058dc21c123dcc44f23651dd63dc87748ed31ee43b447ad8fee1f5a108c7ad04211ca63d687288e771eb439d47258fea1c923f4c7f50fd11f3e3fa87ce8eb71fd43ad47d590261f523a5c8130e95195e41286568f2f20943cb477f904a1dfa3d3c82d0f4d1c8641687208f5320e43d4479b90721e6a3f6c80f10411f7640f87dc8e7b20a439e471b904e1c6a32bc8150cad16763fd859c8a331fcc28c47ab8fe214623d4c7ed0a311e9e3f7851886c31eac1b047a58f4e0d823c0c7a906c11c863d2836084231e04108400b8e42002a38dc71b00151c96392800a8e531ca400553058be610a2933c06128050cbe1fa832ea4c711149ff42f387ea0bca92ec6e9274d4936033939c8e1f15ac387523d82ce4e121fbc3f726e91c7e1f9871ea45b0fcc9b051f980ee4dba13dc07304f503fe0b480fe8ccb1ba4332421f835a087a384c6e70e111c36373870c83b306ac0ec41d78356075a239c3f708e505f60b2817c838f06a40e341c5835207120e0c1a90381070e0d481c283ab06ac0ea441187e6104220bc3f3082d183e375860e8df71b9437d46f98dca1be237bc6e50ded10be1fa842e857f06bc15f44ad87f212b20dfc1a9037d06360b3818c8dff1b9437f441387e6104a207c3f3081d1d0e03b874289df17dc277516b87a24e0205ec6e701791ef603d93408d430fcc9af41db894613c2001c003029e076a069c1ab01a604e40ea442d8cb21b420edd2630d424934001922d23f2076c02e916b00ca49742fd923d04af01b40d5827503b1076e3508003245a01b40ed87bd0bf610b2128c25106ce095a932c6b70db148b6350922ca4ab113c9ec522da45a498c0f7924c8f7b498c92694370006076c03785fb26b249940ed800308be495493185c30356076c2fd800300de076413b92670bc217fc3ff88290f7a46cc9ed526980de4d62932d263249a48f6100923ca36700e49ec507380de208e2f993588fd701bc9a647c78ba650523b3c3cd26091d763b383610fee1eaa3acc06d21f9076e001815503b61a860ad800283b7498c926943724ba498c9268443236617941f68003035601b43ae91f901ea137c350842124d21f342fc880f0eb2502417a81da8ebb053c001474383560c949a546a187da4f5220ac71d0f91000e9319073040a4934001805b28624972122c46f26b105363f5812c800709148399263040a49340f8922d000601ec87e9269280a47e42709435247a06ac2fd81d904ee499c99882f528121d743d688230d41000e20a91b324c649742f283ed20e6111ca1e84d908421f2c40f87430f8e209c39881f1245a0814926814d00ee01cc93284f722d60214a20800304b203220a6d26320e607c49168205249a43f40a684f6882b498c92e85e507da41cc223943d09b210843e388270fc21cc43e488290f7a07c491681ab040a4934a1a923d005e11b49ec808524aa0fcc93290fd09ee0c649b7850903aa167c257827508294996931907303e248b40399265282550f69319073040a49340a8943ca88306ac18d85f903ad50f6a1e91f8848b46cc9319073040a0912a1fc1ab03b607641868272a87b498c839925d088e11b4a1dc4df1b9943f60d590fca7b30fac2e193d8a87305fc0cf540da61a)) (q (ReplayFast.packedGroup 6 0x4ad4939804f0096011c97091ed2296114c39992e90fd642fca0d91a104ea033a399c5c30fd642fc22981fd24e6080c95a820525a207c494d9027204a50dc2fd91a1287e015406b823f05be02140e087330bb24ccc9f492f084934bbc3f590bf204e4094124914b28624ef493992ed03e20814101844725364b4495a943d25d14ef63f593bd217d50c63f590bf204e4094a1892e925da07c4102820303fa4a6c96892b524e650f603d85fb287e50ee11f82df037d50de03a87eb217e07c4101929b256a09d4a1ac5fb03b150c63f590bf204e4094a0d91a125da07c4102820303fa4a6c96892b524e601cc13a81d503b20c34189859f038a070c16f82370701506e01680d7275909263f590bf049249cc9dec1fd25d94eb602a93ac84931fac85f93bd25a209249edd29b03e24bb29dec7eb217e081497642498fd642fc813902504924ad410192ec8493092412081c30d32167c2d082db287e09cc00b81d7043e0c4c1c053ada4ce4e4e9c9808484930b7c124534f8bb207129a6c2b5079a0caa975c51b09e949061d09312a3ff04d407f4b0989721012124c249037d1fae58492ed0fd6080495a5165903607640e28767038545662ed81c4a29f0dbc12947eba29e4a6c03687eb22b2488c970844f25d9456697587eb08aa4bb23f5d14f253615f4977806d22ca46843f592e900c2499c3e593cf23fe452c046924125d6036c064825903aa0bd48ac5241a29e4a6c036922325c205548f691ff229600d48b291a10afa4bbc3f592e924ce1f24999925525d9488e0218463011547fe8b291a1229e4a6c2be92ef0fd64ba493387c9266601b40aa91ed007a022c8ff846325da1ee497051ffa29e4a6c036803d24824bb40a7815b24464b448ff81fb05ea49cc0ea82a524c3176c0e15159a2b247fe8b291a1229e4a6c2be92ef0fd64ba493387cd279605548f680f523fd49068a7929b00da00f404587eb08c947fe03084df02591fae8a7929b0afa4bbc036815523da1fac8a5803d0116117c97092ed0bc247f62e193808fd7453c94d942305ea01b40aa91ed22ca468404680350fd6118440a808b09b2010c020814125c249cc91183eb03420174005c0f5001604b23f5d14f253605548f6916523424bac06d87eb08be4b8497687b908f60cba8b8c2410385453e8a792eca2df47cc26f87238e461f3220ac0f5011a00d41f6841523e545a602081be904300e41f580f5104250b28b2cb0900d2409c812916524e6010497681ef2536095c13a859f03aa070c0e282b5047e08dc1c083cf01a145960fd92eca2b3053c911514f83de2c260ad92d0904b2c2458685e989fa2c0a097c27f0bea4d22049c27f1049023e049806d025e023c9a19168811f04bc049808f086647f48b785e9029e456403284df23e61f349e5806d02aa056c8a7916528120bd417f881b0bf245c28fec06d086617d440d82f502aa053c8a7915900ca137ca0493cb0f9a47cc2f2916ca3e701949de4f5d8caa13e435187ed0f813d5626f91f2825f056c097423d847a18249d6480d878a0fa20bcc03708f605e23ecc7890f0105e624b87db0fb24ccc9c6934c825f04bc0bc806100061064047843308ca010c40680e1247e179420f87cd271a4d6c3fe8f512482174c20b84af029e142426f91f090730184933826128352036406817915ee137c0a791fa901b05e4097814f15ee137c8f8820123e5162e15a82e8825f024c036815502f210644138003011e10cc2328043029e04bc41c441d8bf20762097c061083a1f349e5812f249e47ec8da84df28120bd417f881b0bf249ba097c5e5083a4e343fe87cd0fda4d6c9e587cb101a3d442ff858b0b1a04bc12c863323fa137c7aa412f80c207640ea85f905ea3d7426f812f23ef030c67e4f5da3fe4d3c3514839904e10743e587dd093105e60ad817889670af492e417982f24f6c41c4239843616ea0bcc15b000612cc06d809300da053c9ed8f5b1eba47dc87d943124c217e40ec881b079a09c418f8323047205e405c54318d36138436d8e1ea827138435154118ffe17fa259c14f012601b404793db08ca492c259804315f617e40ec8155054e2b4419d8aaf05de500e3438685082d12ce8fb84b315ed10760309267083a137c8fe53ffa7ca107a9eec4cb082d3d567aa8508a7b7024c0369342a7b317843ec87dd10122004319858b0bfd4f5e30693ad812e087a9c0c7b9267f4c8c2ff44998b021262407c5c9011a00dc11480ad267e100a02fc5ef07da017c0d180f500721c74060880ea6eb11e49c55363a7160cbe1978496a4e312e428451ef89be502226dc3d10701024e04984db22c11de69ad87cc8a1b4fb426e850c8127023c0498465008610cc3bc922f245601842f2841f0f9a4e349ad87fd1ea248c42e9814f23de137c926d363082d1de60ad8778a357154437b4f55895e105c2e985d7236e12ec93847798126023c2198779249e497c92687cd2796017c0a7815523f646d426f93809ea316fc2ff47798126023c0a78433000607bc92591f3249a137c3e6935b0b02142a2bcc4df15ed14363e6935b0a15024e049922f011e117c9148003086614340aa91aa8a1b16049e940938126136e8b681ef02b64592094c5f32689024e0ad808f08be4eb40018433029e024c0aa924f23f60bf48da80f5007212e49ba83eb00be068c3f187e12666) (ReplayFast.packedGroup 6 0x1f145c88dc90e760294042805b00b2015c7ca8f6b1e4a4d0c2118141103522361148e9f1f421204425836906f6094c446804b1dfa0fec44f488d87f608a474f8fa10902212c1b4837b04a6223402881571cca3d340fc8f8c911b3d3401f8efd111a0b2c0ad8f8c911b0da41bb94f4901f2a0c59b80a7190d08a6114884b101e39f4020888d1ec523ee9908eea911b07dc806480f8452080c806422990960da41bd82530a4614c4407888d11f6010c020803f099e53b4114848119222a14a7c80d926423b22a7cc16516720da41bb810729eb31940ad82e8a9db53cc0fb8fd4a9d7023406c80ac91f7212c407888d29d6120447d54eba9da53ca47dc84b101e0da41bd8253111a08a49908e5301b22a12446ce4f0082223244fc5230a62133c25c8c90901f53ac44f884b06d20dec12994f511f6203c10193211dcd203e101880f1faa013ca7bc1f51ebd203e071843b101d23ee47d82031fd953c62408453080523ee07185f326b210cc22e88fb264208a4a788ede91f7038c40788faa9eb53d423e82031ff553d6071822906d20dec1298a84901f120440754f3a9e6013c0218e5ea9e739b40208f58a9e31204542489f86f60dc444f8929a6420a1a44fc929113e53c472f82031ebd53c644f81f529db07dc73c4f9980ae502244fc929113e22364468e98913f212c1b4837b04a624a444f804329da3e647ac54ed808607dca7684811fa953b662a8297150924a60b5816926ca212c020836906f6094c4948e4f29d7080c75a4929845224a47ccc481191d24a673688fb84063f5244fc89f29d63aea44fc22504523d8a425c36906f6094c4258fa11d3e227c7a6822b02d205aca79847d09023e647c883f3005206ac2d38f6b0826118c0f18e64913f3a7c7d0836906f6094c0b4816502d606a49b280291f22120447d889f014a2192425d4ed06d20dec129884b02d205aca78822704523a640d4802904523a6c1bd837126420a0474694f504ba185449454f59d360dec1b483710a460a04746825d266a2502a78c36906f6094ca7854f382d205ac47c88fb005153c60b4816b120223f401454efa9de07dc0f58f48a9df3d7c0ef8f7ea9db0da41bd8253109605a40b58f8329da00a40d494eea9db0da41bd825310963e0ca7694ef83be3d8aa76c5a50385212e0b4816b035600a42d2884b1d7653b40e18f62a9db059411294ee909753b411388fb109622360fb8eb490970594113888d014e089c42554ed8b4a0594a76822929df23ec44680a7109553b60e18e98a9d7089c74c46fd8aa60e9437e472389ba1c8c9f654e985c60702a73c0ab02e553961fc83f509e5538e2e985d1099905162b886b7028a13d2a70c3ab0aae52fc99a867329a51ece3cf87b2a9bf1baca6ec60b0a6d536e0d681ab050153662af86e102c215043d354d78946133aa6ac2e72985534e310861d0b75534633d868b0b75533e2d5859f0d2953362a094ca846b14b429384f4846308d41ab8230a9970e4c0528172a993155433f94bea98f181c23954bf87561beaa49c557292548c61c38291297d41de83b926b03e248c2a62c5b10d2d530e2ec81c6a9830f54144c6af0ade1c32142c28906de0a12a5fc20d046552f631e94b8a94f1b0ca5354bb8232133aa5cc3d526a152de2a89334a96b17e40eb54b38cd20b5aa58c111295f12ac07f54ad873e4cd2a55c51d09e952a603981d4a94f050419554a58f2e0b52a51c56f26f51e0e2ea81c2845f1e8c3c1822ea9431a04175549f8baa0702a4ec6b10e1920be41782d4a9370d7416a54998f1a09b2a4bc5d90baa1bfaa4ac6150a921bcaa49c3ab266952463cb8786a91f18f49e1548d8d021bea0e8c1d1276d522e311861f0b7551fe1d4947ea91319fca43c3a9290b154437d5483823e1342a40c79f0edd51fe2a89468a8fb175c209547b8bea075aa3cc63d07aa0a0ca3bc073050d51d60f19278a8e70934a38c5d5038951be08b82eca8db128c279546b83960c1aa34c62526691e0615781cb0f021e4413454678bee10a2a32c375049d518e25184cca8c30dbc12754578156515aa2fc3c7050d0b2616487a2a8bb0abc3d1545787fa5164a2b8486a8b7515c2425459871a150c055810702e9515e3ea8764a8ab17dc93447ad8f5a20caa29c5d9038151462398536a89f1344266944d809a46caa25c04b037d51260558615208244040fc912ca88f07040df859f001a0762a22c07908554e0e05480c30526061c9c194438e961dc2a1fc4b900724cac202543d8082070a07bc07101ed03e607c82be825f01cc097543b87ae15cc38654378ad61c32a18c07510450b96007809b05ca0712049c07301254f6e03c84f4a17f00bc2288b088fd71fac85f824927b54bbe2ed92eea7f300340e253e98cba0afa976c1d90ece206a968c00d03854ad602585d905ce0712939c0490821409e2ed804f082d0c3604c83f68493092495a830d25d90c4e38a8ace861b1fac10190be849309242fa87eb217e409c812827703b2075c00b800d25da08140fe92d124e60c4c186943b070208dc306821ea77b16c42d08694a5e30b8c0e252ef809e507a974d32308054b8613a93f8a5370904326418980e206223dbc04d0f6d1eae3ea87aaa3db13649a251a185c207128a5c5cf08051cce08f82ec84934bbc12492ed0056003400787eb217e07c410181fd2536))) (q (q (ReplayFast.packedGroup 6 0x3e927e8d3ad04063e527e5c07b28693e46295853110eb01ec2fd940510e93dee87e84f49ecb3d940fe90109e67295c54380ab15d13b969798a5c9d5f3b9475780d701b639d2757ce4f01be3aba772ce531d1a03947724f2594f229ac785c71514f53a6e0b28d2d82ce067a21fc43f26612cde3208a1b82ca14ac29181670b0e067a056c0ad1ed6080c7bf40ad83d202b24e0ce650146286c738807b1382398250dc419044a028c29585311436398403b8e5b0af313cc2bc4a1b93823992425c6af09e10896112884b1436036406e8e4e9437212c11280a31436393c746807303d23a6a50dc84b044a038c729822501c6028c039884b1cc208944e0c1eb1cf1212e11280a300da01a40ad884b01b23b6c0f38ed490973a8c0f38e9a844b028c1bd852b06e214c474f82251db2035c732806b00da01bc79282811f2a13cc26f815b1ed63c941b8837702ce3e3419382fd17fa030c668422580d201cc7328f6b015b07c47ce40a38452028c056832f044917162d38028865f174c0218463082508962e2832f0146212c02082250b8a08040fb815b1ea5212e11280a30b8a05a40b5802904021a961fa852b0a4614c40aa814f02b6133c78084f31e523ebc7d984b90803137c50d4225814610043ed822488031714197c1a9035653ba112c22529f602b2112c0a30b8a08a41979321202217141bd8371050e3b9c1308eb5014617141bd836903b2212c020824d1ebe089462b432fa0223f541bd816906e2148c298816b1efe0a0c12f94ef03ce175402081c51f7600a49bb82e1202a135478784bd126502b61978ffb014602b40d587db065e3f4432885f50b8a08a40b4852b0a4614c40b5881b0802175402081c500520fd47f482011f6e43f48fc937705c20d0c8048f3309f6401478584d509c612f47184401865e17140fb8002865f028c05681ab0fb634b47bd832f087e112c7e5432f9ef634b405686510bea076412c85c5166e039c31580a303561f6c0e4832f1f9610042f28061011a5072197c16b02d202b40d5832f005217143528b36865f171469680ad014606ac3ed8b3701ce270423d832f25fd3dee05680a3035619442fa816902d60fd4014808926b1270602089c09a5b02b405181ab0fb6171459b80e71faa321e23d8ae8966f3ad42e280ad0ca2024c74680e1014606ac0b4816b166e01044358028966f07dc74c49c19faa07dc7ac4875a1fa2cda427c3491073050435b832a800f11ec00347db82d205ac1f9804300511cf656e8a5301562a0a056c0ad29de1712056c0ad014617141bd816906e205ac0d49365008200a439e932105021f6c073892f10723dfc76a8f75087e01840bc483984ba07ac77347db9d363a3412e892e8e7b0fd42e28eab1f961a96073847b10c9125e0d48041005102b675785c5015a03649908ee4815b4c847bd8eaf014617141bd816906d20dc40b582811dca0974427884d005201041268003044a29f2003c435006e125c0bc87db000e1cf405640a38b8a3e4441c8875014510067ee8edf01263dd2051c16902ca05ac75a8e791ff63fb4016927108820fb402d95030d4a08947af81a926ca11a47ea8b851382270c051802900963c3c082d3fb26661c7408284008d4b3ad473c8ffb1fda49c4a81805b088200b40b4816502d607d47af81a926ca11a47ea8b85190e270c014804b03723c3c6968107010a1a94200550382d205ac23d8fd526ca53daa80c6730cc924a60a0815c907320e443acf911cf21714295853103d207fc43a8f7f1f7617eca028b3690733e44a7d837b06e23fb44948838a9ff07fc7dd48399f2239e4a7d90110b8a3ad40b58167088a20e406a8ee6a9fb00b40198ea6a9f7190411454d580965352a7cc0150b7521d60f481ff1efe43f47dd487190ea13f443854f588a211147e54459a9ea114c22c8fd0a9eb39d42258e6c9f2317141018f911f561712a76c4431ce13e467c8816902d64d9422d844f1cd9501e0558a7ca72716c4314527181d2038c7574fa185222a0a41cc08d01b220e27c8c5c502d205ac7c88fa11cda4d947d5c1f71cbd3e8610185c49f23171410182010b86393c734803703ee07ac72f8e611f221ee427c8e57256a3a127c8d0fd1d12178c99f4efd85ce04822e2cf9d0b8a3e3477e82051cc93bf67ce85c51f1a3bf40d48faa9dfb3e742e28f8d04523e84938816902d600a41f983f51f223e542e18155029e3bf479284df287d49c60208fab83f63d327d0c44f2726501a4e6c3f307ea11aa2e2cfab1f3a08a42e2940702a23c940b4816b02b63e8401483f307ea3e5423584df13993e867d08f9c9f573e742e2815102d214ac0b594e500523e860d481ab1e9a07947b545c59f3a14ac2988fa11ed643f47d594ed1e4a13d42e28433088620547ca45c589c217140ad8e648b8b17140b4816b03fa3d349b2804b1f223bf485f932924e153b60b4852b0a62059c18cc319028e501427854078866113c8d98f90a727010c7c84fa183ca07c47a680411cc92cde27a9344950b4e4c3f745c58b8617147c8804f1e99016602d805900ae3e547b594051e49227e33f86fa909705a40b594068cd71734335422b8b5218a2114c84b045208ac7c880431cca013c446cf4d03fa3e72115c2291d3e3e84425802b02ca148c29883fb0b921204446822b1e9a01040258e651dfa133c22890bf0972) (ReplayFast.packedGroup 6 0x7847bf44e389c607ec0f78f4889c73d4c0f28f70836f00f40208043005606dc2718f291e02003401e80a30afa3f0c2f080431f5e00ac92a844f0f764e343aa91f31f6650d4a11934304ea0bd426c8edb0af30174a0444e3801a010403f81fb1e3e3bdca7985c3089e50fc26c84df26863d6a0dbc36906ee0ba479b8f0f1f763d7c75a80f505963f542e78f0f02ca148c29884cf285612e43938ab116be1ddc05281b68803056c0b483690a460ddc298816b08023c3c7dd84e304520ba47af81e105963dfc0d5806d0fb600a47ea84cf09722572271c15b1f76138c7ce81e71efd10060ad840109c615e47b581ef1f1915e610081eb1ee1138e03684cba752028a24bc465011510060ad816902d608a420081fb03ca3dc40d5806d0fb61a9401444018a6a05a429585230a6205ac78f8ef71ea607bc7a481ab00da1f6c01484cf1eb20fd4a7284b908024d7a124c2651da22f7a114c041007d040e2718cfc807f090c3c1400b84923ffc0058433007e3f640818f630076173c1148e7d08c240347f885e503f63efc0a98f3b23e61f249998b0902b23c4a114c579020700fc7ec800b0866040c006802b008e010402582291cfa3c4c24b8ff1201a1ee426587c50e7607c40428f8300aa50d413a8eea8997040c0208e7d001a011c75d80d711f5125e081800b0082106401f846a820740340d4803f1fb2002c1248fff02d214ac291853102d6040c73e84611fe2125c81084cd096e132c043814b00523ceca728400899709247ff800b020639f424b803f1fb211847f885e50b8606a4219816906d20ddc0b58f1300722c243dd938d23e63cec03580290b4a07140a982ec892f002c1248fff020639f42308ff1007e3f642e1843326ee3efc95a8f13287e07bc26e84df1f0640943a18f3a8207040c7f883f529de4022081c03f00fe002c20c846a80bf1764978403f91ee09247ff800b08ba3fc42318e7d00b640342f2843302d214ac291853102d600fc7b19365009e176c02f8f132012081403980771f7e3bac79d84f325e2137c20a902109a212ec50c405f807e017c7b1408189963bf202fc5db009e09247ff800b08c639f48068205038a0b847df403f84923ffc00584632839002e01f849700163bac03a806910bd002e24b803f00163cec035807910bd002e02f8fd9007e003400580811cfa00c47b185db082502060058103092e017c7ec808129fa39f475d803510b9040e01f806f11323fc40918f830a560dc41bb853102b613cc7df832709be0bf4561400b807e040c73e806f1fe20fb444c8f830346017c7ec805329fa3aec046815b02aa3efc78984df05fa002a47bd4fd1d75226624b803f00f601b442fcff1088a39f224bc05f1fb200fc02981031cfa01a4036806f00d63bac7c18ff11e7653f40aa81a30bde3aec20a8f128207403402f8fd9007e0034291853103fa08147b18fbf0bb607149789323283d017e081803f0a5614c424b8e7d00d201b4037806b1dd63e0c7f88f3b09e617bc26f91f315c61f2402f885d82aa3c4a24bc10307f600fc29585230a622cdc7c1807b00ee3fc479d8a851f7e055c2798f13099e137c25c8dd68207040c2288e7c820700fc03784371fe100fe80688991fb2113ca818ebb201a22647ec849726423bac04685c3006e0fac1bd836902ca00fc73e80d70e7a294c42e8255009606e47898aab020e040c2028055269500fe24b88991fb2148ca818ebb06f60da40b28531007e01042678f1304aa12e45c48dc90156322a24bd32111323f64a818ebb201a0dec0b4836902d63bac42f843908a63fc473e83f5104600a424b82552039217ea818ebb02d205ac42f80d7011639f244cd5031d7640341bd816906d205940b583f326ca0954a838029264240744118ff10886217c44c80a511ed407677581ab1f060dec0b28371203a0a2c132884d2a13223c05288e8aa0f05ac0b493651ec6403402181fd1cf9541653f80ab1559540e806816502d653eca8180b304823d8c0fe94171cf9540e01e80471cfa07f47b154fd80924ea2a7dc37b06d205940b580b50172011c12754f58876107aa77c16902d606ac03d8028a7f700f405a4579a7f63d8a124c5791ec6092475d93a9007a507673e93fb83fa40327f4c27901a115e61248ebb008e4ea2124c0a104923bac2bc8fe91f0515e62bc8b371cf93fa60b5816700e608a4643c2750195035613a80d48af309247f48eea892f05a40b584968493092473e80db0a5614c4643806f00d63fc42bc8f3a990f092473e80db190e02841bd816906d205940b587db26ca22844eb8255015623f2643cc871fb1092606d80a106f60da40b2824904a63cca124c2491f7e2a16102900c8493036c804802d0a5614c4124901d10ea3fc422093ac8493015422b85f504ee47e47e594411e763fc45428248a6634bc40e2932385c21342938c567030d40267c18b3783e2403206ac16b02ce01cc06a4a1b966e191c50d50058bfe4c8c97f4fe980d24c827eecb0d1db32c5438b8ad6966f059c76c837b06e22cdc0518073050603427e8c52b06e24d427d2cf9d088e3e5276cca1b0c8e028c006837b166e0dc4143822502ca148c2988167033e12740ad81572366270426794fd1db23e7477390111faa3c3c13084b908a233b276cc37b06e20a1c7d282031db13e967d28fcb01593e96a7a8fd10406)) (q (ReplayFast.packedGroup 6 0x8c2643c6ab0d6a16ea61ac0a904652e26136878d0f5d2cde0bb82e89617063c6234b0987420a940dd8ae38426093a561c6370c7616ea172c16b05c92ac61df938282f310d40bc473b878e1cea0dbc45b036d10fe070843e950b113c9e94a538bae103a516c5e11ea128661e894a693ab128ca5d46e3874651ba32bc039161108463718656834b069410849c187262082398c3a50e611ca61cb872892bb01cc97049098076452a47dc5d929d123de22893ee91a30e54a4a47ef80ca1fba0d3c5d7034d229e027926091330e7ca5b488d8aae52fa40ac07b10292176a4d822c9043152ca7347db8a965034a7347d18d421f1c12647cb874a047c34682ec8f8b15ac1e8870c8f070e1c14f83dc8eef151ca65441f8a96107a3a6c63d01791d060c3944301e11cee153931107d11cde34394828e6b04e41e783268e631a0437c47298a9a05ca393c6af0dad1a961e58d9689f71554a5d44e3823205f220fc0a702e510561ea863d0e1510063569400863b0f5c2b980bd0e1a18e4a00431987ae4dba123c3b1052208341ee836105ee099a0c5c18b07aa03420dbc5c3267e4fba0d3c04d27b906062fc881a82bf057c0c0820303e245ca0c0d18303d245ea0afd04b209a07ac82b4125a096077c8244105a2c645cc0f1904c8207059c0688eae819300349ac40ad829e13d202cc0732745015e00e939e807f11748d9402f801600bc08280ad024a0154051807b020a049402a80a300ae02b4039807706f614ac1b8853100b2080c7f68f371dce032401f8287202213ec80c82610205016602c8104824b223410194f6820b06dc4e08e651cf201547d540c98c0a0ddc29880ad0bea015c8fc8059040607d47f68ee71e6e3d7c1f6805b01ba175402a80a31d6a0074006802d011a4e640e282e105c63c3c33280f5288209640648741279e1c743e587350b2e53d40428fd501ab10cc350405980ae3e947ca8f9d00b207f42f28f4d083e01543e882251d3e1cec016808480af015c10282031f19015ea7f8f9c80ab011c200403f86f60dc4a20947721f900c6027803e805f002c0db816902ce041401781b10baa00fc121804b29d20034015804f03820b04018805529e639e472b8e850b86113c58484b90f821d449ad8819285a50bc72d86551d120c749ae814680ab015402b81511e6d015e0f881511e41015602a8f0f202a3f542e6812480ab07c422d8ef91f12015c7ba4031801600bc2ea824303820b0408294e9007e013c02584d30056003402381b1051a06dc29583710a620c6406a90fd104e1c4427a803102be01547738ec91dde3b7c22d805780ae4fba0afcf371e5a3bcc7a282471e81015602a84e120323f9478e85c3024b42fc02bd33d285901560af816502ce01540d281a71212229c4688a2d07260604370822e80ab015478e80571d89015602a84d302ce10547878f191e0a3a4c22d85e327de12dc7ae83eb011a1f1461a81250e51105602b8eb51d823a9c123c45b27de19543e1405780aa035c04688211faa3f8422d94290e6e0212018c52b0a6213d401594f31cae393c72d8e531d120faca1684b901ea023402e84e10e9a286438d402f820a06dc3ed802f1cbe39e40d08057036e0c6472d80d51ca6017401881b70632396c29583710a6243f441387111d1213d474084e10e062c2a02bc1b700ae03547294057836e059412380bf0c8e3aba018c00d00f6138c73894ed1c9e179420a81571cad00be08281b70fb60c6442e802f00ae003403988fb0062035c2718eb4806304140db87db06322174017805700f63fb4222807311f63d7c01893ad0c863d9202bc105036e1f6c18c885d005e3d7c01880570a5614c487e901909ea1a943938731010a10cc22288151fd91c9e9c6926326863fb2352c105036e1f6c18c885d005e059435288fb01ae3ad4123c24701710c660b4852b0a62059c03b8743063100be0fe81b70fb60414393845b005e003402488271d323d943bb8f911eb51ddea0d86a51d9d00be02b81fd036e1f6c08287270eee3bdc01783f308b606ac29a81690a56148c298816b29de00a49af80730bca23ec8f987d10e76021406b84e31d311dde2e983f308b606ac29a81690a56148c298816b009a53bc014935f00ee179478f84df23e61f349ad924c8e4f07f43ed8f590e4e055c77b472788b607f429a852b0a4614c43dc84b90f761f049c6935b0e4e3da487e944100f601cc13b935f11f6499c7b2472788b6498c7ad8509280a138478f4105836e041422cc4590e4e226222cce690eee39e2082c1b7036200fc121804b008e013c323844d00560354082444d8f0639e473081ef1cd1041622c81051f6e08147fd4105820a3b9c1028eda820b3abc0b2805511ee3ad47ea8f0f011a11ec1f5844d13aa04145c748f79d5e05941028f331d451166757802b1cea53cc727847b1cf211649b1485f91ee397c73081e11cd1138e0b2816b09c51f6e42f87db1cf11f0e3e1942e91f73b9c0fe8ece90bb3cdc0fe8f1e8f071e0c42e48f791ee07e40f68f4891ef3dc40f18f5291333eec0fe8f528e4f0814393485f90be3dfc0f18f5e90bf07c40fe8f4890bb3eec0f88f708fb739840f28e5e8f0708140f68f7e8eef07ec1028e5e8e4f39e40fc8f5e8d4b05ac0b38c8689c7091c05944018baa092c0e141b7829e05540ad8401008206dc2718fbb1ebe) (q (ReplayFast.packedGroup 6 0x35fc67f838b0dbe193c64f8b9f0ebe1d8410681610f1a1e8c3d8826905ee0f72098c6ed074204c415a872f07a20ad41d086e7033e059408b8fa507021ac459b93c502f904c61d082470c7218d4098819f02ca045c09b89371272345480485bb057219dc176413781a23a7c1d086390c6a3894804813706da0ba417681a90cee51ec2dd89811e6e072c8ba413787421b9c98a8f45140a16ea098c24702621fd467f413187ae0e843738167262a091c2b986390c6a02fc502818d247a3ccc09b81311df20ae476f90090b753be61d0838105d206e49d047f585320f5c3738167031e3bf431c86350c560e2c3fa923d1df20f74a1d86af1f853be61d093150f5e1ec43c6876104da082c1c082b91df23ebc0508729173d1fd614c83d707421b9c0b39315031e3bf431c86350c560e2c80a87af07ba50ec3fa8f451e6e40623fac7f50d99405614c83d707421b9c0b393150ae63bf431c86350c561e34136820b07020ae476f93d10d36405480ccf490b7540567df8980a01306ec34282ee9dbf0ae431c86cd2875091e12393c31c49092e80487ae848f02f474f824b1afe02f477e8edf202a1c242ad824719fd1cae3958770848f0e2c36f90190ee21dcc3c88c2d02c6091a80cc1871859405676f80bd1dfa1ebc3b5901517c6061c2ad8708a02b1ebc3b58709185a15bc8064edf817a3b7c7128cff0d5e40461c586df185a058c80687710ee61e44123c247193d40263b5900d18593b7e05e8efd0f5e1dac71286af20122f8c76f8d0ca013389435787af0d3602f47898efd201140367d58e1c9fb32f447298b289ee331747298b529adb3f6463b464f993e394c5cf424b9ada1bb41608701025e02f4385870906da146c0cf83a1022e05f4174824b0482127c3274d6d854202f474f8d6c9b174bec0c24d6d9c4a1abc34d86ed05821c0409780bd1dfa0e2c7b88efd20121ebc8068d6d17fe362c04185650e8212446ba500d87163e0a804c76b1f7e2ffc7d58d8a9f7f1e6c3c681cb06723efa7b8ccd317c634347b181271ee20f727ffcb291f562eba7fdc4a3278d3fc61df81868617099c1ae830a9eff45f4a5492749e3b0ad40b283a3022e1b8c17485d91e3a070c9b880471efd3eae06183bf1cd11cbe1e886e702ce1cd409c83810632085403980ce8e0f36ac097cf0f1a8e38a43978fab025e1c1a7f6c0a51ca63f96918890f8f121d92383ce9f0e0e3c4c7f28e250db61ab406882ab03ae243a7f2c0d1055645f2383c6e707423f947e186db0dba1ab43538685033e059408b8f371fda18d438393150b753fb60b283a10dce3fb498a9351291616ec2938e609fdb0e841b6836f05d206a4a4585bb0c96183c120851f02f93f960688e9f1afe389436d86ad03ae45d47f0c1cb19fd04be0978e249fb3394c5b74fc3867236327dfd46b06ba099a7dbcb6f083e35d27b2cb53083e33d23fac38b057219641c082ed04160404136878f0ec21fd2487d17303de460a097c3d70ae63d1405e86dd0c6a18e409786670d0a3edc1d083a31e26243c7df8e530ed220d446882ab1ec93efe05e8635115622a418e4fb7a8761abc05e863907ae3d14342863500ae4d142b981670dce4c5477b87f1031a053c2354fb38caa1f0a59bc3a104762cda7d7c3a10c4606ec12a4ef7817a18e431a831d00ae3bda7d5cf891c493e961d083d1056a1b9c0b281170dc60e0417481bb047605f42aa868f0b561aec194832b1f3b01dc0ec4f9580e607627c8c68f05d93e36997861a9e5b3c4c68a8cb9176a0ecc1068f2d1ca53e2635886da9e770a945848f3a9f070ce41ee4f7f8a3605f27bad31f0bf23c7a7b8d2fb03051cbe3978e249ed70ad431e83d50dce0a9410993031de651e4990472f9c523c3c6a38f6b1ee20a3431e874d27863c641c588350e5e3d6c1ee4f71854a1b743338df111a2327a7b5c4150d5a18f49e183d50c963dac36e86850c52086c78f4f6b882a1ab431e93c307aa084c78f4f6987660ed45f147f5a6022ed2097c12f0fea01dc0c64f659aea3d6467a4f638672334a7afc0a10e513d6e19c8d7e9eb3072c19c927484730dd41b3837b04713d4e15c86648f871f0c17d4f4d85d60bb402581c2921f243448785ba9e931a1436e4f45857219dc9b94f419d023c8420b4f3b84260e8498f82872482093c0d5809500e653ec0dc9165260616b415b80289e6f0ce44c041378ae604dc0c64f338ae605240c64f2da9321d7a794c2670602060a3fcc6c10ff13c86740800d00864d142364f1f85063c041434f1d87aa1b9c36086bb04734c5411c83809e330ed41d88bfe9e270a6414f8c5c9dfb0ecc77e4f0f9d82351a782c07508d53c06039881a9dfb0ec46694ef980ae16ec77bc023019d3bce1ea93469ddf0ae41c04eeb87e60fd42324ee78186061a76fc12703053b465d3841f1bf53b2668a80c318853b162d1859f0d99393e72782f09d830d3c7124ebb87024c5410b85ba9ceb0e8473a4e9f9d3e33fa753c1bb04a13a7e0618c2c9d134bec1ee4e858092105a32fc65f0b753a06237846500de4d1273ec06d03a9026e04d821e9ceb093c16dc2db07011fe635d85ba8c631fe43184e718c2a30d2734c565030d39963d783dc9cc3085c3074e5f808e45c272dc1270aca061272bc11f09a5394e2a694ca83a716ec64381d30651393e1ba825499fb18241c04c8b8362) (ReplayFast.packedGroup 6 0x3dfc1029182a5f741ec8b980d722090b9617280caa5db45cc82681ed22f94b860689172a4ab45f48ae82fd22e549361548f3a9f2b17e47ca512f82020ba280ac0690116003c0654fc3895a14da7d2c72925ea03aa7b1c14f06553d1638380831b353cee39a8daa9e670ad435883289a5b18ac9a841318e6a36fc1a587351b7e0e8409883c506af0aa41f441319a5a311439a8dbf0742363c1dd8f3307d20f2c1e38e4b1a2e04c439780c3052e1db43b887610f22099c1ab8199176e107c7054f338e6a0aa46df4ef7a8f652d43854d2d8e6a06546df4c8b80da107261ac287050217d4584c06d10351cd61ed810e8a871ac4a1d44b5a96a1ef40ea807709ed0c1e3978c44826304c46c7410f821e3bdc44686811c4904be3708d871aea2ffc2a184b508ea159c28c410f85421cd4584810f076e0c1c199834f1f4a1ec43b0812e9683083461a43078e6a3bdc1838e25056a3cca183cef7021e1cd469680b919162e545a08b6f01522ed439886210c222d0445488ab076e3ccc19c82ad05721e0c56187af0f6244bc3cd878522561c0c11881e5060d322e77b810f0e6a0edc64587b11f4a3f0c773c6810db934b677b810f0e6a0edc1558ee7056a3ccc6968bb49e670e9434087310c423d32696c735021e0edc77b8c8b0f623e9437e8f450eca1e2415a80b90556089458483a50dca345465c92f31a5a083411683cf03f24b840aa90369dcf02e47738b6f172a2d0419c80a922293b9e64587b11f4a3f0c7b18f33067231da645c761161249346454b0987120e1c5a0473585423bdc7ba8735021e0edc19993108e6b3bdc584810f1dee3b9c79d82b50c4a0e943728d2d02ce04e439a83cf065606ac1c085f9042e4bb400e807329a2063428d86fe9e7704041db8fc325f62ed41c4940d02dd3b9e77b86e526423b9c77b83a526420ad4176868b0cf61b9480a4d2d876e2ed468a8e0918860e2492a872e961334b410983a50dca18941528b09049e49040d481b9033e0f4c98182b91e7602d40118ac2a643043c1db8fc326232ed4704838922954bee5da80a71c114bc61a786dca0331a1c59bc11f05dd28e62f886d0946b1a6c3158704821f38940878ef71c521a041d286fb0a3652f23e5c139033d043e712834f021e28d415a90190d020e943e586e305da0bac08081a925e228e45dc8d191c6e0e242a381710eca1e2439886110baa38340539231166e32f2978c6b1278a1bea80cce4b1a2e0f4450c86b105320ecc71e832b065204e40e48c4501863eac3b8879104de18ac9e14a359c4a28d477b90098d02223277bc10f1c4d28d677e8a351b223bdc68c4f33814a1bf43988f450c223f9277bc29917720e247069009083d28d651a8e250d020e9437d85230e620d3c08790190c424bc40cf943b07ae3ccc35393151ded4bc6398861d0c421a041d286fb0a360bbc17681a906da1c3450284009eeb18943984a359dfa38940878e4b1b1e28d468b829906723dd251ac10f1b1e3bf468b8299176e0e2451a92f120131d843d88f82946b043c1a79009146a28cc0cf831d817a18d418e52f18202047c0b885471c694b8617483810362082c116529f8c4a524a930c18f1889145e3b580c31272145c0c35255a7e2107a85fd30926f1322e3b090bf0712107c3c283a51e8a325434680a519154936080811f02e205bc2a380a5195145c61d8914ba81a107a85fc5531e89322e37f82ef0c22322a812c0a725ed408604180eaa03b0dbc12a50198dce1b947255015833e059c09c8735079e0e0419585f9042e015c0ec501187120a7c3ed4fff8e9a067a7d7c2a107b93dd67d28e270dfa3dd27d2c3dd0f060e245a04f758f621d845cf8f4587123b4420f877719293cde1c4841e8263072c68b410f8e2a043a097cf451769043e0988341069e0ccc1c586ed058204bc6f18d8d1c920ec415083dd0f6a1d2c7ba8bb51e6e3e943a6810e9f4b063c7644f7587160a846c683b107ba1ec43b08f45883e382279bc08301e2124470441318e2a04c278ed3e109ed1d9e09f842509ed04c679b876702623c747a24f6b9062234278ece290c7a0ad437183a3022e0ba42ec8f1d002a070a7a2c1311e6e063c7a24f5b89220ff42434f458716043e71482a11e3218f4a5c855b0ade30b46bf8f5b1c3a0f740938d8a8217043c002810a9e6f04c438a819f0e9a38a2794c14f0632067a3b3c6ed05821c5409781311e521c543b382a11e6d1d9e08b816507420ad41e68f6b0ece1b8c1748a371472392437486eb0bb2074a79bc715054a3cb46f38e0d1b22124419c849f253d3cb615282131e593ca615081310e2a3ca41d082b51ed628dc51c8e4903762cde59b819e9e530a941098f291e5b0f5431e8f7508293ca61c58bb91b220ce479483b128193ca620f8e0c9df3120495c4ee79d361d9a76fc32d1f96508259bc167079e04e41958c8713031bac10b838083770e840dd868505d524e60b1876b0f1a3ca43d147f59d3e49c2397c5671dcd193e65e8e53177104c609882698e2a38a2125c0690115091e7ff8b52826f2ca40618b528263091c3158131026e092c15a83d10c6a1b9c0cf81650746045c3718381262a0ba49eb821f0bb205f401187f92789092e1e882b50272063c18c832b017e1ac4796413799fe04c409b8e251afe1b6c74f86af0496404209bcefd02623c4c123862b031e))))) (q (q (q (ReplayFast.packedGroup 6 0x2943fa875f0eca1e343a58789045a3a7c13381e301d50bde5da83c50172193c106829302c20e4c05287931d921fd43af878d04ce145c6238bff0dc20bdc3d145178ed6145c3978d908feb0e4c3bb8ed08f270f8488a4459825e327a1b0c5f90d910cf6487822c860f07ec93c42dd8ed24d0a123c3cb07d1040e0ca82dd07320cf415a83c505d2091c0818149056a49347ca832a848f0b741cc833d056a0ba408f83c5025e1b9c0aa8149249a0cac36086bb0d62076434780170b42087c22c8380820704bc123833d078a0d8432783071d3e0b741cc82b505d2047c3fa81550292493419581c903563f2c2fc865903b200746b68b8b020611b44d48793135a1a3c64386eb19fa19225c5c48d1716069c2354d6da09a45f40fc91628c9f0efc1e08c4686c304bc1b0433d85ba0cf41e58ef71d3e034467f864f1afd0cf6068833c8f2718ac321826f1d821e4c6b687730e5d3b065e88b292892308a5c5c0ef01e2020c64680a5171535b65dc8e0d289232f24d6c5d10c9126a66f29021197602945db4801a0fa41ac0fd9082867b0b740978e9f067a35b432781d703aa52d403b8e7d0b3e05742d5811f0db61a3a327c1cb22ea4584226c1fb22f5091e0ca8246883b05843ae4247825e0b741cc844d048e0ad4174811b0166005c0a4924d083a0caa123c44d01420b7409787f51d3e200477b80d119fe35fc4d48e250c9e0a2480682471f4a31124d4c7710e96193c075480185ba3a7c09780a10fea0cf46b683b9060e03ac4d4800f001a032c40049a9814204bc3fa833d1ada0ee418380eb277602cc00b880183aa193e0e5917503f24582183c7450ed6193c1838e4a8c9f1d1c3b087450ed63f64397864e867b334c68c83bd06791e86106875c889b04bc16e87f507320db41d783cb078a0ba408d93bb0166005c0ea8e9f067a04bc1e283cb1ada0f840a49254867b345c68c8be31ee24fc493842dd832a04bc2ec82e70386003c0068041008e26a400a82dd114e06a40658801089a3a7c19e87a103b217d4360870a8f430ca435d87f90d1e18d49bd85250a36133a226c8010bb204bc0e1800f001a032c1738041008e26a416e88a703621fd41cc83611e1e0cf422681d90b5616a4347821f0d6a0e042988523099d1ad62978521099d1136097924d0652050432c86c70b52087c22686b51dba0e0235ac44d1d823b5c1c0433d87b60cf40ec86b50db50cf617a82c1067a46348aa8a8523110cf619e87a1266626b4760c1ef03da415a4d6d15122ee1ee48bd43619a322f8c1e183609003176409781c3001e0034065804103aa200474f8d151afe072c7a29174900304bc2ec81c30082011c007800d01960b9c00889a90056229c0d888010512051c0ae480183aa20043fa89ad0c22191c8278f0f1ada072c760504f9a2e2d4c62e8f71014a1d943c48230935b07543fa89ad1e1e35b47a2918f231a4324827918922ea16fc2f384530bfe3ede24092e89adb363c6b68d9117fe3d963af83c10ed61cba7a2c1cb22f608148254f0f826e030c6228fd917a20e5c3b280a5041a1e241164ec1a18a45e4072904a935b334c68c83bd06c126a61e283c903aa032c1f088018fea4bec4008b5318ba029488a81ed206d20063fa92fb03962002408c0a5218d20065ff80c325d90d8668b8d1917c60d847b847f5852e0a7462e477fa5ea03ca3a4d3b5001a4eaa108c211247e51d48484211842207c40fe92248e6b078c8864707900e200209ec13d03a118c61ba82dd049d17f6372943b017a15cc2f890be825f04bc79d451381ae42221abc2a1052e338a17cd46107d1084683681e520f504be1a583a1025e08261e382a307d104be0ca83a1025e07361e5835682630e8434586270df104be1548131025e0e8431283e929260dbc1e2824f04a62ffc0dc80b5039a005c0ea412f8412058c09883a10c4a1bf41f494930df20dbc1d783c5049e094c6698d9103720b9c81380c30e5e0a5c9d591530eea4614097917e84130bd4104813128f6083e312864a841304c40e6c199074218947ba83e906de093c12981b9275634540e581cc82633b040988735078e36aa0c0c4f700da0602103c397083d06960ff820303d24a12098c2c11e1e3b040d283cb07ae067c39a8ec1034a0f2c098870105821c1c6cd8ce307a235940e58f45052e0f5c60780c3135a26a41d7836d0742045c3718d9f05d2199c24881b10e8203c428987450e921dac3c6877f030609bc133820704120bfc17c85e1041e17f410886308c070e5c98041a58e6a36ac76083df1d820f140d281c926be04c4a548e7d078a0f241d781990c063a7c14b9182834b3b041e483c5075e04c40d28cd317fe3644397876d0ec206645b783971f6d069676083c926be06949b183af026206640e686039a322f8c7b283618ebe1dac3fa430189521aa433b8f52839b0a5c9ae41a59d820f241d781310396073468c8be30332159c0b186df04422d4c7b283970ebe1cb43b5883724e20614060830306021c141b086030c6606944084f6596a60e5c7b253639d820f24068535f87c23b02926c2b5064d3b06760924ca6bb3a7c8b9534b83964b8606192e0a68720d4379533d816a0932926c7351b5649341d083e8a303413486380e523014cbe9908e6b040239ea990ce671f1e08147cf5311a09a40dc06d908ea6071a3c1755183a09a) (ReplayFast.packedGroup 6 0x103a742c5d31d09493e1b6836305e130066008c10a45f028c29b522780de41be020808a964302a40528b2085bf010412542db85be0b6a26dc6e7056a136a400d22f244e41bc0f281fd1001489e917820503de2002837d06f03e2489a917d22f249e07840fc8800a49f4a140f1909aa45f493c91781ed20e9547e2eb868e9c9f0e84024804d1c9d2f6ea8f8bdaa4f354a493a9279040a41eaa94d529212207bc844552983e207b4950551baa3636e2a93c2b7022603faa92c13b09e52cd60538b34aa270a4c6704a7d94fa544a5edcbc517b60a4c5355513aa26314414e8a9494fb0a8453e55238b56167c3475303835206bc981407180e201a40ae5521aa460a84a90552394ca0a545355521852e2f6a981c5b90b4e4c0aa8fd51f177e0a64531551f85220a7c532551d978a0a745354c0186723002a35c3b928d5546e27e8db4aa330bb432c8f919ada3e4253ec295053629f2a8bc38707162a3aa8ac5b70b5a1b32a89c297051e2a02a88d2d12a1f4fc472d550d803200340904263877e058c13151858cea4612a85c5b70b4a1a52988c5532621541e1db83b5188d03f60b380fd03194d7e291935f005d540e2a9937d0df553fe083925525a1098e3b5879b0f46060c1318304863f0abca1a4273863e09caa7ec5d90d2127562aa89d484f709ec1914057a802015c2dd45fd8baa071a07ec0fd07010c861eb81650dce0eac2fe40fd864203f2976c3b125d953e69a781c50baa1be23ecc00f0fb153de0ad8210a613003c00680cc8cbf4c2432f8536a9eb0cec6de405780ae008c06551bba376473c0f291ae80bf017c2ec94f8a9e70efc3a042bf857e0e02313c62729df19f437c54eda8a6527c37b54e9a20a40dc0f8911c86130eec19b82af0611539e1a283e881fb03f4a72c661057d536e34d94bf855e52ee1dd8308a973154c99a54b782c2058c59454b38aa61332a48d4910461529e2e88696858b1a1c39942c382c20b0c1628174a94b048c9db549d8cce1bdaa4dc3c705464f72a4cc15b08d552560ad86daa90707948594f95877a3e52a40c0c30e811cbe1e0872ea8f3514ca4f86f8a8ef0e7c9d5c3c5275551d6157918aa8df0e7c44f42d7870a0b5aa30c385070e31b2a2ec6a9095213c2a24d09108864232a21c6670da9510635486b32915096e12d8304a71f17dc9c75435841a0e34390542f87221bcaa15c5ab27cd50a60aa817c8aeb15d429b541d866a3a22806c02100364032976c33525d9462e1c7918b25a1506e9f88faaa803008400d80ca813b027423953ef8d5e4f7a992c3b928b94bd61c792d1264a4bd2331c66309560afa9eec35107d14f5e31291830df14e7e6de939f1b194f4e15782d4988b1c54622442d885a1b729e8c2bf279f007c00880b49f2b158c7ca53c18c22199c379518f855e0cd48c753b58d3613da9d6c6b70db541368268a32a7570d1c1f4489f8aa6227a8c5c10723154ea6067818ca73f0cd46aa539787620edc6c85383a94a1e929b8c7050c560a2a9b7c13906314d8e32c86c8a6bf1844a56535d873e1bea9aac67d0ded4d0e33f86dca62319fc37b47d9801a033a162c2cb058a1f6411642c3871a0b0a985c659299e1b22410c2af0eba2082980c2c704594bee315864a8447088c3d142c38ebe1d943d1878904df0d74161822c84d709bc1ad826a9dbf1adc0a08edea5db4bb43eb52f5820e52ca976c7b307b94ba634186dca5a30e3c2a3810702e1396e1dd8e5aa4e3167c3485159809e456292ac7630f2e0b4a184c1270aca0c24a408184a31f0f7498582d4a31b4634690833b1ac9463619b83391a51462e99282d6a30b1a0c2dd42dd8a9a0e5c16e8728a307094c1279099808e4d3a338c021002602d2336c047008a0ba22c6c6710b1a19b206bd1292132035c8c54513a22a144c8be5181802e003405b51798ace0f0c0c2468d874a1a342a986fea2eb0f0c93851519fb20104174490988662422886d30d0f05413e3af8e529e8b3a1c3778e7e9e77108c236410f87620f72081cf3b021e0a9c081410fa09e3d14087834f1b79413e1a58f44a09b26ac38a8a36a04352041824059850e0164141500d819a536a7ecc2e91ada070a7a2cf451e753e5634e87049ee30ad4342867703a53d36375939680ef3c3c03b82809e8b040c789c39926a93bbe3748eee9e1f0a1c14085f510353b461d2948c99fb33f472345fda62a17f2764d3112302035c06f911a8bfb155c0b294930bfa181405e4cfd99fa3922081c10306963cea760c659263a1a3a74fc9e513ce00a2747c3d1293935b617485d905d934b62488dce8207040c08781031b5533f638a8dbc8a2f3c4c28b8ce29717367c70587151c1926a665d8715197924e617585d51e991fd6054861504611e4e10682e48c9f510c07541038332040a28bc299052631fa119c90f04651166106822c85ef1ac419541039c4a1b740818f3a85cb0e5446893c11ce104de2fb86c882070654081412f87720f046c8410382061a34097845919fe0b9409b426d877e1dac3c6818704da156c69642e59d3e034405c8c2d173e0efc0b1820d05260e4c05287f51d1e1d7c49c87a30ed635fc1568a19201904de22c8cff0d161a34340812f0c9e083414986e501720bdc28b8bb9165204dc5ca872f01521dc43a5879101d6099c0f681e3219243dc96882e48a2f193c10682930726)) (q (ReplayFast.packedGroup 6 0x3b2a9ffc5e500a64f929e5cfb11fb60804ace46e38dc602e2991c1ff0bca4f928f7ceed1fb601842e193fea34339fc3238e66a217012c8d0506f9f82081473f504183e23e2a3bdc4b91e3517be2978521099a14a420c869b09e23e4c06a8fa8849314bc29084cd0a52106427890231fb61fac06ac4b709ba38c2029c24900a6035473d84451fdd092602980d508b6110c739405381aa014c8ac824920823fba124c0d500a6456421b90411fad014e06a843300a61a84acd405381aa014c7f7906f01aa01b47bc81ef0491014e22180528493035421985210a5e410488592ef26ee4c8a029d06f00d201ac036805301aa568c7c08f3904920964acf85ef05fa073c3bd93cb02aa47bc78842498c8a3ce47c08ee906e614a40c683790a5e404c0ad832709e60922ad1d06f00da3e7c0ad8f8103ce3ef2837c43320dd566eacd8449086e3faaacdcfcf087a3f4a06ac43301aa489cacd55a186fa0dac0df81c50baa094aacfc15b1f79563e7c081e91f3d035622d958f01aa3f5aacec6471f25566eac784330d4239baaccc1ef1cd5563e227958eab2f398c0f58e66ab1f114473d8433244d488e3229222848b12342fd807b048955560199374a9e31bac37483f52aa904de37486e7026d4e1621c82faa4471bac1be83730dce17cca1882810c7d1b3e02382410d9d02060278080a28b07bc7c2402d805a16fca7851118902100a885c4431f694106221844f1f9d40ee0a78f3899133df40338fea8b8f1bac37481a907e6176c2dd442d8b8e12dc23c83fe844f17942f38f7883ff170c2e08fe283bb12743228641017207fc0ee9145223a40fc839913d085a43fc1138c89017243fc81d8043086e44d281dd03b270a443a81dc1df223910b688e849d223e443c0f3815b225507760ff80b9093a10b488581dd2082110c81d41dd83fe02e4885842d093a077481d9041a7c210ee0f5903483bb07fc05c8641221641042df842d0bca10ec81681eb00c240d42fa85ff0ffa4e3421091f327da1364818904503ba0c9431e86cb0da2054497c443b83fe02e4885842d03d610ec81a510ba446127483980b903fe10b4320910b20e6444435081f703d643ca888c443089e44c2885c0b9221607ac888510bab1e07ac885558f8bca16fc0f593e5029e47cc8735223893a41cc05c81ff085a190488f92232b1e17940fb91010b7e17fc3fe938d23e6053c872558fa23e07dc87d522380da110c22792232261447e036906e885b191424e903720e644642218645093a41cc88c8641223e16fcac791050876431c03095970bea17942ff87fd271a10849f684d9224607743ac83250c7a10b436555978bca565aac7d58f20e644642f385ff0ffa4e348f9814f21d1565e8749595a7ca47caac7d073088644620ffc0b90c8a07fcac7911d03e24412ac9c00d0821563e10180b903fe07a48874ae78bae55e20ffc0b90c82191424e93e103fd10ee13f958e83ff024cac99145219e447489e80dd03ea07fc87f912b0d4223ec89a914708761bbc8d58ae6ab2707f41018205222a43d488c88fb0d42179489081b7222d1a8e1a693568bdb13742f686a2ab230b8434c4263876a0e1415783dd04c61ebaa46c3a50aa2523284cc2e321310dde1bb8371064d563e0cb80d0ab1b0904453558b89be1422ac4c7610c05561e1b1836509de20541935585a11610dc84655838ad251b2ac0c54f1d9a1332abfd557282d55f640a86b728450be61cd82f8aaf70e7c37c55798a9e4bf2abbc3510db955d630193f1030955ce1ea870aaae306cc001556f871e05c29fcc1d703aa167c9fc556d837e0704006859f10353cce1a18f329a5b124c696420f8552083a21fc061087d19b61c4866c8c4f0ea4313556b86f600bc308836904a51e061dc878090bb0e3442e47db87261f6aab4cb9309fa2e421dec3bd1999559e1db83b307623362ab2c39302e550860a09420aac70d8c19545c5939a1714237466d872619b2ab0c5f70da140661a79018856f044c15b555f8abe15842ae8c40aabb175c20b4ff181863fc2aadccc3040e2d1aaaccec901ba0364070903c81d303a4073902caaaf005c00680b2aaab17ec2dd55538e8613c284bc1fd03c64a4a10ec21d0c1d425684a8439212d554695d843b2589393e7278410aa9f0a4c642554d85320a7c63142eb86da0d8c175401f803e004405b5531835254c2a32c5570dfd4cbe0f88f6ea6434cbc990466d872e320a0dcc0b50372519433644a7894e051a432c5410a7a2952430c5410fed123e432848f10c14cbe99781ff04063ef293cc671049906960d29278aa970e240b95531835a093aa8ed51d054254c2aa4c5d50c510ade25582b6aa8f1cb44e0554582824932aa1c6a1081e1c7c2eb82eeaa832e0c6d280a715b554fe5488aa505222b6aa9ec5410a7a14ec5c84e4f809e393a61ccc3909fa30fa318c3a10c6141f61c9829b0fb538e672184fd1c7106960d2953d03d6080483e553d834a420c0f3909aa727168c9c9553b8c42105aa9cc0a7163154de20980130b7554d6a9a884d0522211aa9ac29f053223a24d1ce5b134550f62d385b50c5147fe2ea943c856f0adc8ff422b8b3e08aaa99c53f0a8214f45cc553194c60a6ca8e525d86da4972a97c8a7099e0b9c2664ebb87423aeaa96c4a90d7213d277ccef9259517162e28416aa571d844e055298ba6) (q (ReplayFast.packedGroup 6 0x179402982791d6209047cd8203040207ac73b8fb91efa1d642fa900b23f23cd42ff93e30fdd09e6003802d1ffa1bac1be836b0dce0284129849b1efa07c40f78e7702b63ee20bcc5c300a61bac37385d904f23e6c1218e5f20023ac424085890f7e201c21f8221281e400c24d8f7d03e207bc0bc443f8bb2070c47d80411f72081473b4279840608040bcce7726ee3ee2033ceb1090201867c68588800f01cc030847908f6001c80780551d71001e033800700e6018423d86eb0dd21b94373846902f201542ea8ea104f23a449cc87cf087d05e6003806700e6018423d84690bca11e402991ee80cf01cc030847908f6014c121900f1d7a397c36785d91dda4c8c6ee4061800e01cc029806100ce01541218eb902f23a44234c02d0832024c13c804708d23dbc1018e311cc511a6023802d083207c40f58e311ccd09e675081eb1d39019e030800700e600b420c80530dd61b9c329849b00ce05e413c86cf1d3a07c472e8e5084f33b5c0f881ef1caa056c76e41798b8617949f28ddc80cf1b948078eb91cbe176480b86ef1be901860038073005a014c37586e700c211a4329849b02f2403c7748f810b92162413c80670f764e3431f85f127da406a0bcc07300a605e224dc2770bea18fa234c07300c200dc00380530baa090c0bc8f9f01ce11a477480931f0111a603980530a421b94373852f03d2079c73d8fbd26ee442c2e6901709aa3c4420184bd0f7e38046ff87dd0e26126a0bcc5e50b864012030c06101b605e2003c02d00e6106402986eb0dd21484372852f03523a5c02a85d50c52090c11080071d8e522c4e489db08d211ec75082011d4a442c9bb84d501aa3b0c25e89f89d8f01cc02a82430dd61b942ea86290442001c0298ecb08f63a84100820303d63a947288e9d22164ddc02085f901aa3b0c0e28ec71deb0b047d94ecb805a106402984651b8d001e75c8f9f01ce001a74bc02d0c9101ce0398fd68f9f28440ffc713142d01ce02985e500e63b846ee87cf100607fc7c982431ea23f6a3f9c1f11eed090e37586e50baa090c31441ff80a608041018fb11cde4ddc0ff85fe80e700b420c80731f6208140f78e6f1eee010423287f280e700b420c80530dce3974737846903e23ddc03990fd01263f9c7ef87031ba939760208e3180d2125a6eec0612681376e81180551d8517362e185cd202d354e08b80b88b1300dc88840d588f211ec069cf1500aa3a5a016c0530dd21b94069802d1fae39ec02d80d50bb24ad435a8f110d2e12e4171815d0e463ef480d81ed0e863e0206ac02d1fae034c73d841908d6014c29086e50a5e133480b84b711ee37743dd87c1271a4d6c931958b20363ce43a18f8103d23e7c32386ef201d00b62f280d300a600b473781f104063ddc7c986450c8e3f7c7ed8a2d0ffa4e3493191f31fce1d0c797402d81aa179420c80d308d61ba43728589005a25762ec92b50caf0b8c35a8696805b034c20c846b0bca03542c485c300a600b42ea86472216195c7438e590fdb4cfc17d4657840606dc7d4402d8a5e148426680d3083211ac029802d0cae3a1c1018fa88caf195c3e4ce7f04063e8a016c5e501a600b481181b71cfd00b62978521099a034c20c846b005a1f248208e868f93014c32bc6e50bdf12dc3778ddc805b14bc29084cd083211ac02986e50c8a00b474384b71e8a3772016c0530bde40a451687ff0ffa4ccc9c6802d24ce3b0c4ae8ef08bdf17940db4589a64239ac323906f0b1206dc7e3458980a6176495a8e5f0d6a3c0c2c48ea481ab179420c80d308d6014c199820503de08049908e6f1cc6468406a85d9256a397c35a8e591ca2162625c84811b9103567378333083211ac290852f099a3a1c25b916f1bb639743a186d881a7014c02080d50bb24ad49bb81c30b12034c2e185ef1e0607bc1008efb1dfe191c2be82411e2a3c5c74b8a2d006e3eda069c05301aa4ad49bb85890bca3ec49e581ef04023ddc7c9857d1fbe28b43fe938d23e6499c7978ee104ea034a2f7c05301aa4ad42c485e523f916267eb8f110972053c79c84df22de1624a1f424989ba4c9c39140d580a603547eb90172076173426f943f02aa3c4206ac0530bca07fc06a8fe3049247cc7a1815301aa014c2f281ff1fc609248f98f431f8e07bc1008f8b1f521d0c323857d20463b2c814424980a61f243e793331006195c78d81591f8e07bc1008f8b1f52191c2be9023145a40a206ac1ff0bca014caca80d503fe09240a785ed9e4607bc79542498bca014c124815302b24e0477a424982a63cba06ac1ff0bca14bc29084cd00a63c9c06a91f30f9a1fb412484b709763f9c78386550bda0bd417f8b091f62167c885424989be14a420c852f09e21b5471840d58a5210642978521099a07fc79384f101aa054c7a384dd0daa1b947208e310cd212dc25d8d5305c23c1a06ac529083214bc29084cd03fe3c9c27880530db2035410085ef0c8e15f49ff82490f9e200c5168f3e81ab14a420c852f09e23f2406a8fb08bdf17bc7d653ff8db214a420c852f09e2148426686470afa09247658f3fa05603547ef4ecb83fe0104029836b06f228b493386010ffe2014765814b05da07140df859f0442090412b861b1d2212047704ecb86e60de41958ecb04ea39f2793c5e500a61d642fc874327fe47cc79582011e4e15f412b8f3f24ce) (ReplayFast.packedGroup 6 0x17eca1194f10bb2133425e8827205212dc9a28dfd04f220e225ec1a9036e53c42ec803308f2148429784cd097a3ea481480931de203840aa877b15d512f60d481b729e217642978521099a00cc23c806f096e0b860d494f10bb2508c2fd934504f249946fe42798a5214bca028f7a836f06dc7c3815b03de3f120dbc03308f216fc1fa86eb0dd206a42f985bb0bb20564039c0731f1505662f381ef03521ba437583f50be616ec2ec803300a6056499f938a82b3014c01c933f00a60ffc25b8f1b02b21fba030c05f0c220fd4019848d00a61bac37481a91cf63a0c73785f30b76176474380611ea21ffc999842c80c339ec2f38e6300f6209c329405f8066014c0308e7b1cde178402f8e67036e3944033d2ff2666019a0dbc0331cde014c72f85d905c23a1a02fc0330c56184402f406180c217842df80330c02014c0db85d904f212f47f18a2d0ffe1ff4402880909aa3b843678ea908fa1bbc30b44d58c6609641328fcb1eed12f602981b70bb201842f0806700a600cc17084790b7e01041bc88052666503c97f87b904423b0c78d81bf02b21b8a170c7c3085909e63158611091a19320dbc061008200cc3158611091a070c94d8041038608842df803300a606dc754847d145a1c1ca0741b78082070c11085e10b7e00cc0298479281e2014033c7ff1ea1018602080330c0218440298fd70b9211e40338f9f036e070c72f822100c23ae20dbc5d9202e00cc7eb847900e71484372852f099a12dc3778dfe80cf18ac019805f891a0a343264033800e019c039803309aa3fba019c073000e3fbc0398fd700663ef40f68f81035253c42ec901700f617ec02988f7096e1f049ad91ed0a1100ce033805f00e600cc80986011fae17243f6901711ee12dc3df87c1100e206437786170c321634240822105821a6475c403380e63f5c019806700be17241fa80530dd61ba429086e50a5e06a42f986450b763e7c2ec9017099a12dc37784f90cd62c143df8599053a201c30c407380ce001c17081b71f9e3f7c03986451cde080c7c941b785c2019c0db800704f212f47fa8fb50402195a25ec0731d0619149904279897a01cc74186451cce1eec13c44bd80be16fc00380531ce6173499987ff0bfe178c11387591ff106de033805f000e014c03f81b7097a1fb42f746578c8a3e5a2f7cff70a421b94297846b099a17ba25ec0070f9d06de1708067097a1fb432b90290f923e1c2f381b68f93508c18d902b0bc606da32bc6450f761626101932e897b0b8403384bd0c8a08147e244bd80fe4c82170c0670cae1f24170932100ce195c17087c90bc2017c25e858926661fac10287ef9f623f1c3dc92b51e051fae033805f0cae0b842f087c9097a1624999820511ee3ec22c4c5e10b7e014ca0844bd80be16fc02994111cde017c2df861100a64ccc40b85891ca2090472f86990bb20b0474384b71e8a1632170c2e10f92178402f85bf00a612f43ff93330fd61fb43dd88751cde3a1c2c482fb1ca21fbc72c48758fda4ccc02f85bf00a607c47bb8f8b0b120bec74e8efb0fdf0904ac847ed8dd21b944ae47eb9cce1eec99744bd80be16fc25e42e18f92178402f85bf000e014c7e78f971ce61f3c99f80530b123ab412090990d323fdc17082fb1e111f3e1028fb48f93017c2df800700a601cc7e78f97145a1ffc99988170b121ee47568f0904824ad434c8ff7058212dc9c347c3a6661ffc51647bb8a5214bc43a465780ce017c308828d25f517360038fcf00a64ddc7fb82fb02b23c2202fc00700a6017c7e78ff30baa191c7cb8fef0b9a39cc02081c5058208040f58fb51ef21d649bb82e11ff23fdc7d98f088b9b3fbc323859384063e5a02fc1a900be403c2ea864729e23e7c7c081e909ab01cc73d405f87ea1bac37481a900be17cc2dd85d50c8a135421fd3e12445017e21f86471fb6407c2f0864700e639fc01980530dd61ba40d4906f03e23e142fd942323f2017c17a831b1e7a408c3f584e11eb910fe0d4843f29e217549f084d588c21f2221fc2791ede07c403991a084f307ac1018e6300e711849134067800e06a47f58ffd00ce40042ea824329e23e6c0f58f7c80cf019c7e98ffd0b86014c3088073200628b43ff93330b124a6c75840739ffa01cc13c8fb880e7001c7f58ffd00e6401c7e985c300a610fc7be9423280a0bd418d8f35201611a632a85e30bfe1ff440e9412887f01cc8038fd3087e3ff40f881591ced10fe7fe85e70b86014c3f68f0c80e7001c7f58ffd0dd21b940d485d9256a53c432b8f7d03de3ee2033c0071fd63ff41b583790352019c7588179200201cc80385d9256a23eca2994f122a23df40f88e7684f3080410281ef1f3639dc2be8f7c82f31bac372954880e73f4c24086ef0cce3f4c29086e50a5e133425b8dfe80cf3ff47e98053008e1a640e182c10bb2401c23482e11e1a00b62e182fb0f864ccc2c99410800f00b403980071ffa170c0bc900704f2019c21f8eb10d3211a41708f0d270a4ccc3ff85e5097b014c2ff4469808e070c34c836b06f2354c6b6443f805a01cc0038ffd02f2401c13c90010bca014c2e1933f0b1109e602980550baa090c7cd8203040207ac73b8fb91efa01043ac910b2b42402c77a8f0c80cf0884039802d000e3ff42e18053200209e4801860100ce00b494d8279800e00b40398ffd0b86)))) (q (q (ReplayFast.packedGroup 6 0x40c4b14053a5fe112c99f40338bc6113c8fe4031899e51f4268402d8aa24d72004c5f70fe1001e003822700ce00b47fe8067005a001c2e380530012400c2f985f50be23fac644872320150026016806700663ee400482011f350026016806700aa4ad4786800722b20b04453822100a656340188eb1200200d42df8a2d0ffe200c402874f0e72503c085810d014e002407a80851e6a053c73b405580ce00b40198fb9000e171c8ac82c100a6401c2e080d32006017c516820100aa400202fc02d00ce014c00385c722b20b0480385c106d600cc1bc82ed0bbe1ffc40b866f0caa402c2fb8feb22de3cd40a5805e81a717cc2fa85f11fd632240ac900a80cf001c069845d048a079c0bc800722b2019c95a85c700a6035481342498d6613c206ac2c1095e08140f78e591ce6398c12485f91d15034e06a8067000e456402986e50dce4bbc34380d2848b079c003915900ce0b8c02780530a520dcc29083790a5e118c16f911f244e022c977873700d651b419385ed031a37846b78127183d079e06a800722b2014c29086e50dce14bc0f3846325de1cdc06941e782f2001c2ed81a9048a3fbca7881e71cf509160bc800722b2019c17192b50b8e1ba41b586e506f209147c8827926d63e0213cc1ed1cf509160bc800722b2019c95a85c70582014c2578f111cf6092480d85f903cf07b47c04179800e456403382e303ce05e47de41e7800e456403382e30b8e177c027805308c6489c04592ef1f6a01ac257916f1e5505e6003915900ce0b8c2ed81a91cd6079c7da94f102f1079e033800722b20b8c735805300b6079c7e48723044f12bc81341e780ce001c8ac82e30b8e17e40bcc1f11ee50356003849d0d41034e6f18deb0e2637a2033c0070bb6148429780d5000e409c003915906d60de4399405580623e6a016c06700aa001c2e3802d01a617e40bc40d3844e079c0039159005a1f9c06985290a5e1a8422f84f11c3d06de246865082f305e41228031036d09167c281ef1f81089e26c8245044d00b60f380d3000e176c290852f26ee00b2122c0d3000e090e22f937e844f034c11384df09ba053c7a342279ff213840a78f3083cf409c00341b79f1e07bc7b7417983d608047b941598caa4fb49d2866e80cf034c00385db0a4214bc033937701ab442c268902680cf034c0038055201e00c47cf80671fde171c8ac85290a5e3ef40f38f810bf2406c27884dd1c3e1f9c81340d380664c840698055000e176c0d480311fe63f04a789145201d00ce0038033204d034e0038419091a017e23686a080ab184402a805e80cf001c22f922680ab001c45382a500ce123481386a10b8e0dcc1bc803308da01542fc8f631cf9015624680070c22171c02a85f10c9101ce27986ca80ab001c81380332b1a45643f38df308fa0152033c007204e1a8403385db035253c422f8e630066566473d40678c22123400391590bb60fcc375853306fe14a429081a900fe017c350958d204e11b401994f1271e1f9c02a847d01ca2bba02aceb91d3a07bc7524033800e176c02785210a5e4cc2016d10b09a1001e0038055005a01fc122803280ab00b402a85892b1d015602a802d0066019c7eb8f8108f201cc0f68fbd0fda405c37286ef15e101ce016803301be039477486cf1d71019e01687f300660154016847903e208147b987ed00e50156016807f006612342378007005a0154121900f03e24f847c2405580aa001c01681a91f3e3e8c0f885d529e23dba02ac00707ea00b437481a9040607a48078f8102f217eca454007805a001c7f780551fe6090c2c94055800e3f3c7f78033005a014c37586e72aaa4ccc10181f10ffe3e5c7bc849b145a3fd2016c033091a001c0168e731fde01040698ead092e001c02a8ff300da089c03340d381a60104019848d0482460424b40678066001c7e7805300cd034e00380331fde015402fc48d0ca501560038fcf0b8600cc0298055048605e47568f97044200dc23d92ff0f7e4ccc39f87ff29d63b8c02f80931fea01862f085fe80bf07ac7bc402d8352017c030802d1cfe175412194f12b2d00b6019848d00de034c1ff901f0be600b47d181eb1f0a08047e082791d0210ba016c0d305f60ffc0db8ebd03521ba437583f5203e17cc2dd85d92046170c03780410066014c41382411f0a06fc05c81590582045c01680d4836f034c17d83ff03521ba437583f5203e17cc2dd85d9204612dc0db85c3006611ec97f93330ffe01bc02985ff0bce0b847c243ff87ea1bac37481a90baa090ca7885bb0be63e9c0f58f8685f70fd437586e903523f6c7ef85d50be616ea069c1a901a63f6c2ea824329e23e4c0f58f7681a7178401980530b8617fc3ff933325fe1ee417d8ddb256a034a17dc0530bc200cc2e185ff0ffe4ccc17d84b707fe055406a41b78a4214bc35a92b50999018602f83f500661bac1be86e906e606a48078fd700aa17541218eb929e216ec7cf847b1f0217cc07390130506097c54c405f87ea00cc02986eb0dd206a402f8061036e3f5c80985f30b76176480b842d0f821d440a7815502b63ce47888fbd059e50b20dbc1b71fbe11a47bb815b03de3ec2234c1a90dd21bac1fa85f30b7617647f185bf00de014ca11857d05ea12f4a0290fd1e5e11a47f344bd9f2608047d841b7806601bc1b9852106f214bc0d48479036e) (ReplayFast.packedGroup 6 0x9343e383f287eb05f426784d1009251f2113c6e526be0e020dcc37506ce0ba2042c1b30461019e70887171b4100761a0934c802b117450280150e2e11740338a04802b00540dc8617010a005400e85ef0b3227320dcc015037226fc00e8084837306e400a89a108ba28140cf83f909fa269a0dcc45d140a005420c822703710c1e2b5870880a7170c02941b9803a1a8a02ac3d126a1009e03f874080470f2c1ff4015804e0aa41cd802300aa066431280150c320d2c0dc8306802b0154013862503320aa41cd85a5002a3dd40e293ae80ab06745028a0b003a01541fe8a46860f453c1f44027804e282a033c01d142d009e0ce8a05004e0e7c1a8819526ae019c4358655119107ce0f0844c838720a40e181f303ee077c94241c3838607841834027833a28140ca8027054e019c1fa4027804e16cc2d286290c9510e61e5870a82a7054c27b43f580aa0fd444043f386fa112a013c02701090b6e0fa81df03ee420a0e1d27503ca4a82013c2db004e070c38b860085b710e42d682a7095e0fcc0e185a5002a008c3728199073e02d49ab82db06a20d2c0e38633000510e601383fd8e2628421fac94113da246455888e085b70a9c1e385a5002a0e6c1099357049a0b6c0e243f383863bac2478493092a270a013c01d13e6070c00a8023110e009c32183fd07ea05b405380b507e50fd600e819911690fce0e1801d13e6221c24983f507e644ec8999141087211944e943fd803a27cc4438493002a008c2f789bf0c4a247c05b829f0152446a013c01d13e6221c24981c3002a008c1fe85ef0d46524c3989311116a02d44b88027144e029c08390dc87fb00744f988870926070c00a8023033222d405a80a707fa247c154932d0cde446a1fec3f3038600744f984932266450c30a8a47295a154c51383fd1dd6274a19fc399067d070e3228641003a070c2f794930d461cc498885ef0d46009c2bb85a5002a008c24f80b509961b2c0e282510d9e225c4ca89a1129e23d40538107053a435a367c71713e622d45138971014e041c19d90d88d97056c4e645ad803a16cc2d6863e8d4726cc38b8a408997216c38b8886838700742d985ad0c7e070c32094ad0aa60e7cabd935706a20d2ca8541c38c8200742d985ad0c7e1a8c00e871313e6169400a802309960e6c1ce83990176070c48f88b512e2185405581b32201132e00e86b509951a8e2d685b3003a18fc265864511021a8c35ac35126ad1a8e4f685a5002a008c1cd839d073202ec0e18919116225ac0558699853a06cc87a466f910e0a5c4a345ef8832291c38c89be88331c5c20c44cb94821c4c51e4497a79a1c32225c007049d0ffe1cf83e885ef1cac0c3421f85460ffa0f3c3990bdd076610f82be82770d2417b401d827607641ed8577003a008c3a680cf031e3ca44e684968277076409d83db0aee067c0f3805508961664508444b939a272209dc13b0996524c31283ab0aae005401180b702fa045c22544cb899607622b8c3d50ae118661d485cd0c4a52e4a85413b83b20f6c2bb819f2876186409d81392a2919ae1eb82888c67259c0d989128c030fd41f981e708ca263a0ecc86b0c66266c464860103b20a9c1548655925e240455889da83b3008c00e80cd0b5a19ac0ec892f052e030c8b986550396091c1a2897a8cd70f2c31e84150ae20a1487e865786ce091a32ac5ad003a07642d2801507360f8c0e1865522c645f40f091728cab0a7414b88ea8c6706544cd4619803a008c2b983d70e9a4ea230bc1e7131d18062b088c88bdf0d341f445ed877e52022f1c76b1fe1177e003916487f30fd41fc84f88b9b0ea431286f88b8f0ea4a3445c187660f722dbc1b3053648da225c88d2a1604642254599802a008c2ab83ab2926189405b9428888f111caa8909a8b271ec43c14027804e00541f983f9024219fca59458d8aa6162631294ac8ae318f414345338c4a2b8a284c3cb0511114e1d5817c867f0cfc40642f7856a0f4417b4447a12a111c22992b689f315c4a92444b87e60fe42a984ce80ab13e402a899a83ff056c36e405580aa021622e8a0480ab065446481ff010a0d4402a89ff0db61a6c358830912f501560f389c909f2266c22e80550e260fcc1fa8465091a11ac03f957706a206542258855110e1a1c04288708897256403383990d461a1c28488e7128e112c14b94f28a13019c12380850552142427e89fe8a13233c4f089331562241a27dc6871cad13e622e84f905821c6402a44f98dda16941fa85b707e60fe427c850909f61a5ca4c86dc8a1313e422e83f507e61c64455846b08ca21e403f848d13ce081c15080a70efd13e622e81e70e32273a033c55b0abe15842ae806689ab0f4479944cb8e3228f225ec295281912be00e80150995126e151932c88bb117424bc1e7139111a62a8936088bb0fd41f9849d08c9112e47380c3128d10be2b484f288331c4c4dc43ff878e4e421bfd2af089e4a9a17dc55105c715a42c341e783ce10cc00e80150115079e0f383f307ea0b86222845b08a24b520f3c3f507e6079c13cc43708864282113c67f044d091640d8800844f0fcc1fc94b2810b15bc04241e7a13a05e622790ac82b3056484e843d213d056622484372155042e1a0954481ab0a9492040d387321a8a042c3f507f2212a033c3f507f2235442588e680bf029ca2d405590f2)) (q (ReplayFast.packedGroup 6 0x26244a18391041a0abc390876d0f82220a410c7130591107616481df07960f2438988e2859302ec48c826303be0f1c1e283cb07920ebc4868a3711ae25fc49b896114660834157839102c61b843d1875f0592066445442c99ca621da05dc91904c6199c0ef83c7078a0f2c1e483af28de223405d890d146e25fc49b8961115252dc50e89e50dc20abc106838d0eba516205dc66712322234009802103be02ec012946f02420f1c1e283cb07920ebc44582c912da2624471894313de22cc511838d055e058c10694590156041c3af8e950f450b2601280130242157c16488bb12422544558885085931b841c682c91186232c45e88b911125164157820d08390b261c686e102c60b24452893112fa277410688208593058c1c686e10352249c491897511260834a2c80ab020e1d7c16490d2924f058c1c686e103520abc481888f124e4b4408380ab04471d7c869822321ad240e1578163071a1b8410694350f461db43af872f25a22102445c1df078e0f2c1e4891b11da22dc474890311164b443af876b0e5e211a48cc91103be0f2c1e283c707920ebc4b28a3f11b2260c49d86e102c60abca1a876d07c71cbc43d41f792361c4c48641df87c606ac0d481df1f3e3d3c0f28f6e83bf06ac0d481f703be3d821f1c3e3123124be0d581a90385247e0d581a9220a40dc0f190f4923306b40d780a30701244e51d891312c90f8e0d581a907c6070a489c669143d241e0d581a90421240687a910503c24452051c013003600840b280b3014523f61e4839f262923de20984ce91930e6c00981ad03520084154933c8e7315a42a784a325fa1b4c27a4263833a1ce45068263132e0a8438a888310e20a54426426384c6265a443c69d2975098e36f89551192066c0cb8841108a1c54441856b0e6652f442b884d055e0cd413192f50246049c436888710e5232646488f691f7066c45948f783362282464c9550e2a23dc1da88c891ef23ec2b58733297a23dc1d883b3124523ee0cb88e291ef0e4439988f70ec21ec41ee8335032e22f247bc207032e230a464c95507220cec46483dc91eb127432848eb876a0edc47148e7855e4bd239cc19b0e712386a3f88d5911602a444d48bf893a161a39cc197118a065c39c88b5117e210446a947f108d23561da88cfa0fa218a45fc955032e1ce445a8013004251fc05988a1076a232445f878311f923263d887611e6e275a45fc3b5070a06b40d494870752093433f828d07ba1ec43b092d113e922d60ce89968e73255439c819d067622fa39cc9550e72067445a87330512232447588ce91931ccc0ce83330eda1d8446448b58e7222d44aa42cb9d260b2c74c48b5916a06740d581ad11aa23842b383c311d625cc473875f0ed620dc8bc91750e5e0bfc05f9371124923ae19a897691cf0ccc464d343119123864dd83351311235619981ab035e0c9c0a78333112d22d60ce833b10b11ce64aa88b5033a2354234899706c6227c1d7833312aa0e14a3f88e10e720f3445089f51426219c47e892b0a8e1b84052820d058523862d785b92a6a0f3436886da91ab0d8c44f85b9004a22d4256855106e21b942da80210b065142467c9a312e52326464833511264b444be48c9912a4b444ce48b583560ccc26b819d116325dc19a899689af050426b48ab8cfe4bf244bc1ab03522002443c56f27dd2206389896090f306bc0d4898329422522299c2a50a6521d645d80c3124121c62b594bc90d715842b38e2890b70d8c1934855853a0a8414b88f111d20f1c806484b915a029448848398d5a1a9c2d9931090530cd4a5f48198c3a20649a8851b0a4e4cd41b3860e90330d8c1b79335102f147c30747538c321d4a406c6bf0eb1202619a947481d33b24aac80e920aa038c86647ff8152029c5a347fd82062b920acc2e102b11fe613c909c8fe7040c58647ef8e46119205ac017001a02d227dc4fb0d4240620e8c2b503a11fb615a834105d91e9e36f85450f4d1fae8d184df23911f9e09181828f9f1cdc38647c98d7e1ae426547c381a2431a3e0c5611fe11eee052823329991dee3d881012b111d662b78708807f15442b48587262219fcabc946328da013401f4751874a1bea39fc56b0aa21c3439b93508e7325dc4fa89fb118a2284a888954812b02240438028808b1bec28d85230e1a4c542004015812a011400a41d38b520d0c15a85ab0b3e074a39bc5f1266a181428647338d621f12391c6050be6132a383d38909821a5a371c89f26220d941b193730e1618e42d942498ad2128c12444db8d9a136c363404980923a1420b85d70dfd03de303809908e5005600a80f68d9f0054a9b46cb802a3aea351c0152a0519be00a91848cab0054a204633802a3dc211cc01504710c7600a831c8c3300543fc4401802a100230bc0152915074e00a81d28c03005456145ef802a321a2ddc01529c116ce00a94d28b5b0054a6845a5802a4e822ccc01526f9143e00a850e8a1b00549bc44cb802a16ea014c015005112be9ac85a908e512562b786af0e11123e0218410889b001c247844d1ead123e00381fb03de3d2a039c5290dce14bc09b807288bb1ba429086e50a5e1a4434985d7099d11360fd81e51ee5112e125808e883331a45af80ab1a710ffe02d84450a1907de00381f703d63d2a1fed4350f61077e0fb81df1f010fe6003837d06d6) (q (ReplayFast.packedGroup 6 0x16e40a781410d8e15ac9a884690c8a241a2e2c983066a2592065c56328fe032c0acc29f1221032ea3f83db0ac60564155887101960edc45689110fb627a2065d47f1166246c0cb88eb019505660d581a90d9d028ea3f86710ac61544372933501464c540ac819710aa17141e694011276236442580c3218d1716a3f8159032e21542e2833306720cec43c45c58ce251fc0ac85c502b61dee4508873123d1716a3f8671222a21cc4704159832e0562295c4ad28a105662a893350c8e158ca3f86fb0b5e169c00d85b9035200840ac869505c6161c29280cd268a14ac44b808f122206cc4b2452b8b4e004c0ad815708da23da0acc551266a191c2b185af0026006c01280210dfa54ec295815b0b8a4d640ac89d08a5706ac0d781a91101028e29580a30c8e161a395d0251e6d1b3ea7b81c28d23190432382848ac7523413144bd82ce1b9447e44678f82030c39543e3a0fe079485643c986923b7a141c3d505050baea55858685930bac1e485b50b5e169c2dc82c907c61a44233854f0946047c26782e3093a1b3a233c5a7059216e434782eb07c60f243488333071220842b184bd147e27a4438907d1276244414a84670ef60f7225ec389148621c449e84bd10ed1a462d385b90d2220444898821143e259451f880922d6260a1f1c2c907c60bac1e48a3b0b4e16e43488013035e208451f89651432260c157833525ea287c2a7946305c612742094563876a0edc2b1819710e2238a1f1c2c914760b241f183a107921c5451f891113d221c430a893b1fda21ea164c19703560bac131834f09ae220c164884d8d5e1b6a164c3c9059221b438a898706722132436c989067221b2441c1ab035e06a41d0888185d20554400487d84aa191c1264873814a029c47c42eb85d6281a3c9d41b1ca5158e1da83b3032e22e2233c1af0352509a175c5630ce20f2443e837106c621c42b58263141a153437383890b6a16bc2d38013035a006c0d781a900424d142398881069e406417582e9082e199c08081550c06119c3b488350de6184412a953510e61e4a440c263004a16e40d4858520323f0a43ec56310e2009400d856b07b6098c37385b50b7206a401093510ce211cc80c84ad10fa1614322922e90fb169c13185af0b7206bc2c385230d9650f4155865290e721f44fa4793921621cc49a879313c521f627f89c490ef27ac79b887c8bc718fc32445638ac60ccc1e48389035606bc2f18a2f110621dc0cb88eb11c615944f7841f0ebe1dac7d58185294a250a43bc3391311178e38a8a0c8ac721141e48263069e06bc0d4819711d6158c38a8a2f11c6159443b85e302460614aba876d02021d8417488830742394c48d48778352098c1a785630e2a28bc0cb88e30aca23ac0d78989024e21b4aba83a1225d178e0d48263069e1c540d581af249a4edc1b1894305d20404301875f0ed63eac4414563832e23ac13183891452290c46e856310ee048c2f18127130d178e0d490191442151c1a781ab035e49349db8363127a0ba408081710ebe178c43e4877830a1dac3d783dd054221f2436ca431312246c44183b1221a394a426c91520fa27aa1f1c1af03520f8a422ca3f10431c5451d43c9915e169c00983c9112622b441087190e2a22a4459826310e20d3c447889b082e19c444b81ab0026006c19c81cb0116441c93f849d08f64a0a410c1a92032098c38c88a887930f24456481182ae55e21f1c2e9023e4c0a1e4c8af0e321c54454873311650d3614883dc83ef059c0fb42ff8e2e22ca164c3b5076222f2141c63d0505088e38989b483f31c6438b8a4283ef1b9c1eb931483bf155c22940cb8fb627ba05dc0bb019606a41a681ab0385032e05d834b0b72077c1e583c50b5e1b2406580bb078e0d8c0d781a905d207dc0d581a91276072c912927d24ea0bfc0fc9201029641ea0fbc1df078e088c49d40cb8176077c1e283cb13120b041b180cb069a21e44c38713033a25fa065c3c5130502ee0ef83c7078a169c2dc81a90176032c37681f70d220b24477894912460a3c0d992448593032c0fb81df01760f1c49d85a70b721bb434881ab039649ec111c28f122107de06581df0796098c0fb83e303be0f1c1e58223059225b2111c0cb04c6077c1e383c907c6098c065822311010f8e13180cb03be0f141e589890e2625fa1e4c713126d032e0ef83c901960f1c45c88b7117608341c683c5117a0ebc15783cb11c61b84422819d0332235c44481610eba5332065c1df078e0f141e580cb12da246c4c482c99286088e0d581a9051e072c0d992248197077c1e3801b00420f240658163078a0ebc11182c9033220844c183e3055e1b843b6943512210b260b1822303be0f1c00d80210792032c1e28013033202cc41082c911de215c40888929043004c01080b311da214444888118526030c40842c98dc2058c0ef83af055e0b243b6872f10fa211ca37890310d90b260ef83c5075e0b24a1a946f1115088e0ef83c700421b841e283af002600940d488e9127a2484491884d071a0abc410946f033224c4090888f01661ddc0528107044520861e3893a883b067449b42c9930e245418f89688177077c1e383c507960f241d780bb05922454521896911ba261c49e820d0dc20e340b182af0e421db4397887c85930b240ef83c7078a0f2c1d786df083a058c410896d1236) (ReplayFast.packedGroup 6 0x163c36f816307e20fbc2ca87a90ebe228c434820713b116562a685491139163e2b38a150aca159c21985770b3616542c78a090a161f843f4881d10061a7c4fe886905121abc1ea818b125a030c2ff919e8cab06744de46338d8613da30cc19b1145180667e86010e321c5c726460199fa18046e1461782062c3a300c7131b8917be10982a5230516ee1dc81cb052e099a2dccc630e2e31422dacd551c6619a472345b38a961fda2d7c7fd1a6516b610c809e8b4f0db498b401380261b8a2ccc0130f9d158e00988748a1f004c41c401580260052286c0130ea5025600980948997004c39144bd80261f22226c0130fdd107600987368803004c39f41d38026074a004c01300110f96009865e87a7004c351439d802619ba18ec0130ca90b2600986328507004c18e42638026186212ac0131115089e00984008447004c30b41f9802618020fbc0130bdd07d600985ba835f004c2d941ad802616b20d5c0130fe106a6009859882b3004c28740cd8026143205dc013099500a6009802880af4ff437d402583662172009c013035606a40e1815b002606ac0d4821100ae004c4088025002602ec42c829b108d015e0668056824b04940f481f522c1033600981af0175015e0fb805704aa004c0d681a910b2056414b892505060e74131819b074249e202bc1f703f20a5402b80cd126d07e60fb81f900af004c141805683f3249414b885883ef06a40d580130d9d06be0cc88c8819f15a49a240cd8e3224f2065d07701964a540f190b6819707f40f29084816f0e1441040b383660cf2010c33b20f9006e0558fe51381004e010801b0166004c15380b700ae1c54164816d11f5008600982a7132d006e00981ad035618f41ea828b003600843a680cc8147150c0cf40138026028c0598719140102ce05b8a0c814702dc12a801380260aa44cb405783f24132009c5b50b5e169c0d585b910ce0aac1f383e107ca004c0b28191262a015c25e8ed7111e078476e40138026008405982ab07ca0f841f38867035606bc0d480cf262a059c42f81551fb2032c05140cf8556008405b83e703ee089c2da85af0356006c067863f089a088c7c082651dd1089e49e89430e2610720fbc2ab07ca219c2da85af0b4e004c2dc8021044e21540fb80b300ae158ca8483d28ac70aac1f288550b72169c2da85af03ee015c0098021044e02cc1f38867035606a42b188b701863b5476781e11db5158e45080a507a712f4746439d908a26ba194c54f117d09560cd82c8844f05941ce8854844722447e281e11f0d02de01280b70ac621ea05bc223035a06bc11382230dca3a6c98a8255016d088e1118025002606a401083e507520e941d58859108e02cc4288841067606cc87b80ab10c509561e983290555088e111819b04460f9c0c780b68447088c012887a844700941f38859004a2104199834910ae19c41d88255119e211a05bc223033e055c2ab83ab02fa004c010929f016d088e0cf81ab002606a4010929f100202dc0aa81de83f307e411189ba9167229c02584d29163107ca668c98915f1c5c58b48ada846554a302c6510c0a194a455c06d008217642ef471b81ea017438d42bb857652ba355c6ab057a0caa416c58702ae20b2454c67f0da92296152931291370eaca3246878d0e1b7241cd3c306921ac431a86390cde1b5a371c8390cfe1b8a444c385111118ce1a1863291070ee44414279888a09e2216c44908590b8e2a782e289af0d2426b48978aa622aa104c39b041122562a7946284730dbc11c43f386d60fca449c46120e522460038f66911f001c76942c387260b0a445c6e5217d0c2e1dc830a91130ec48c74633879a18ca441c2951f7d2206a948e4e86ab0e14976426f86aa09ba43cc3951ce10b161a782c490ef0d249d6423986fa08e243ac56f0f921c323e7c56f073e0f2c3e74873857a19923e7c7cf26f521b6149846682670aec09993b690230ea44084855835a06bc37383cb0701212e1ea838090430ed4a0e8e5a85af0cd415782d690231894a984283835606b41414533875214ca3bdc3350fb512f649580c3118909560d681a90752189412a4453814e119a012c02506530ea40d681a90c4a0954a49867085ff0a6423340258026008405b80248597055c26740a3a80206a47518e8d059621d2012c6e50652114c012839f097a0f8498a8523295a191c15394011d5d009601284530652028c1558821033e1d3440880cb05fe1dec4c842ff85560f4c14681ab035a14f4249884b0c8a0a2c05f87f705fe2252425c1ab035240f439a80029043114c0d581a910a900962298329051a028c0d58013003600940d480210206243474f896101522084425885583be055c400484b935622a44e087650f120e340d9833b045a0d6c3ed4821835a06bc1cf822787c2089a408c8f10e2e246a3bdc71713dd1b1e2b08ab08b8b0e3c20f4453865205540ef80cb02b60554229814f0dca17141cf83e126be4c522e2c1ab035e06a415593b70b8a441c87b81e522551716458894b06722522194c0bb02b20ca40aa815b0b8a077c06545c5835606a44804453835e06a4a1243298176056419485570ef50ca605d81590652114c3bd432982ae24ba0acc2a1053a23c2051c19b014622d2065c87311a9028ea3f8563035606bc0518363074a056406583330b8a0ca419385630b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8243dc3b507662f8230cc6190ed921e6199820889070e6c241486f8a8a19a4a1748698526083443c4863a5ee1ca242fc4650bee3a0242cc7151c451f4e1d88cd08d631ac43e948578e9a1f4a42ac299076608345c4878290a70abca354845892637ba421ce53040e324a26dceef09b521063898e4290730aa40f346b187aa18f4152931f042610546dc85f90d623c7a3efc29f2a251f4e38987191b751f3e3898e408f930a5c14e8c5a8f572f3c1498be08eeb155c2c447218d5a0c1a12dc76d0ede1c843cf825a8ea7185400d46c38366222235fc2a927b91a264e08107055e06cc19b92548a330f2c31e82a7082a4f0c9ee86ad097f0d9c78f405984260f5431e82a5082a4c7c02c86610bf2088c452427b8c7a3f441ea82a5263e3bcc20a86e7073609ec79641bf837e514c459448385524eaa226c351048d0fc62fb87c887df15bc1b1836926a2537c2b143eb8ade128c2a986e50dee4cd4344836306d2158ca6e935080bf017c504435f8aa606a437b405f889a0d7c1f584bf148a1b7c02f87ab0a8205841f883ef06a2221428c891d1ca6120c3af451980be1eac2a0816107e20fbc0ca820911ca20e44a244bf87d61eac226835f00be0fc41f7871329b214643b6876906a21f3ca668917032a082446f87c1127d120e24187a887d70d7ca37844d07d61da428c87630fbe1b0c25f886712dd12fe512805f0f56150425f865f8cce55da28cc05f0f5615040b083f107de1b842af851887d70d7ca37805f07d6277c4e089051eea256c2e2886e87d7113402f92d107d625bc39889f11382189448e44838ac21d4a1f5c05f0f5615041f783f10abe058437087a90fa64b441af946f07d6160442b86bf0cbe120c308873110a51afe433895286bf11341af805f0f5615040b083f107de26f4370855f0e261ea44db875f0d7e215402f85530b8e264c4e088f28d7f017c3d5854107de0fc40b087a90ebe1afc02f87ab0a821bf444b894d020255ba35fc99f25a2219c4a6444d86be1eac226855d0ac2218c460850911a5113635f835f10821dd422686df06be13642848843002621644cf444d86be1afc42087750dbe1eac4cc8a0f28de11323bac84500be05843d5854107de0fc428c877513fa396c4634841832a26623e4d345086201d418c46bf92f215ee1a48f8889131ac4747852509124f149e186390c6a06bc9aa80ba89130af4a80435f8f561c5c02f83890e3215040b083f107de122435f884110be219c4b792d1020e15ec3af87630f521e5c3ef835f097e21dc333898b0b9a0cd43e4486786021cc4340834f035e1acc36b485f891221043d587190e2e1afc42cc6af00be1eac2a0804512ae4b443b187df288612fa244c489089a1eaa022c6e51da21cc41d286810a3a146c310861d008a089c1b686650e1218e40d7485790ae1fc44ad48578f5613f44af87f1869e3b9a361c7ab144a13f451844898f561c5c38c805f0a820fac1f786c3148a154c98885c70c2227c448e80ab09122702361c01310811a1e1a78686891312243b246bf8d7e0a241b18a0f113e27da35fca25148a4c4445486210c3a196e35986a90175166e148877a8b33181c99a457f8c6a206225fc05f07d60fc408384be80bf017c3d543ed842e0854a28405f914621a402f83ed0e2e21621f6c86900be0fb40cc8717133e140c4c643ed80be219c42f8a0f07da21a442f8a0f10920124a4c43ed884607d202fca1510be21a4507805f07da11364fe84fd13ed0fb61d5855702ca15bca4983ed084618740d7888d019a12a49c484f501ee21ea1f6d4930ade1874310888d097a1d642f984cb26b2196c9ed405f80be0c8442b80490ac2058ca49861107d60fc41f683ef1f9a15fc2c087a90fa6120c4ec405f889a012402f83eb07da127c2c092d2889b15bc024859928ba2234a4984950cfa1904226459987da0fac0248fcd0fe2155c2cc89b1031e236c2b083b50b36048c27b86c30d7e11ac584815b25124adc17e898490f705240ef48758ba21a52434c85f14125324507486783321c5c4d8486387ae0a244fe485f83321c644cc48598332215242bc8d309fa233242ac9a509fa267a428c55525f921260fa86b30db5211ea49888d0c3a06a4406c639101921162848998908728ac28489b69083283c38c87aa907315846b587c0904318e424a481d87ae48f2408c69b0ffb0d4436d47f18a7614f44ef47ef853e02da3e7c87f0e2622123e4c2d303662472024c3ab0aae01240ef804d034e105c2e9889a8f57280c02fc19d00be266232fc3eb07e20fbc0b080a70cbd1d4e0ca88e48e7f15a49ef47378ce607e202fc05f13b11c8e214842b0b3e0034209405f8336017a2c7c4131129017e2c7805e8d3f10a4a33869e80bf271c434805f11451b8e2a785870a4a19fc9889581289a1342351c5f705e5017e248805e8d3f18e418346718b4211ca200c37106d21002337c40b29ad19562a885868c331d847af458f8b1e065c46344898faa12222c7c49d0b1e19bc30c84690ca918662c7867108d212344ec88690c32017e1f583ef1e6e152c02f4671942a19be4ec858f0cde159c370816307e20fbc338854b0f521d7ca3f89c1109119c60cd88428cdf159c370858f02c60fc41f7947f11fe18642a593d52995197e3d584848b37058c1f883ef0a321dd40c245958ace1c122c7ca0f0336) (ReplayFast.packedGroup 6 0x1194021846c920315bca5e48ff8b9a15fc40681ac91fb0ec41d98a929103103c2eb888080f3128c278807927bd23ee35786d491f30edc1d88c0491ef0ec41d98cce91e72cbc3e08b588b33124c5c742558b320952478c56f1d1d23be6068be925a22c7a476c0c319b923ae27a84f1027e208a474d2ef04a123969ac88e3aa1a0572470cd9916ee4b4469248df8d2e1b5246ecda1014e2dfa469c8d31605236e19a88e6909734d45c681071bbd1c463738213109509fe1d38029015e09fa305c3a7015e169413fc11502f902c635787670162062e0a886da81f31a8440040b1831e1abc2b786e7074e059446a84f5046a02c425484ab015e05f408a80290b4a027c0c580d10e220e0413f84d701f10276305809c91b334ac6e186691b69235ea1093e109ad02c61d38117056e02c246ac51d25d5234e589866915692146a6b831710a1233e8ac846a919b027c11a84710cb5232e1db83bd87820ef2464c4931bed231e25484f4918b45649a784cc8ccb12a43324857827e215a058c17d015f02bc05848c38c4a2292460c4730b6216a436448b784260a9412648af8926367243dc4931be521a660a87131825215e09a802890332c543898b128fbf312c3898c488fa71f4c38c88ae8fa72b6c3898ad88f531c4c6d746b180b20b5c1cf86250b9a1ac44529357213214ca38dc2a90e1f0f14a7346b18d621c3c02c82d70b12154c2d98af71762381461c8d0f10ae114a387c0590b9a0b5c1548625073e3dd49ee836f23051ac60ca82d68b67066416b457581ee15d2243c69b082911d613184148873089c31c843885af016416b947f15ee1ac440c870f15ee016416b947f0fa602e46d4871b1c4637bc370947f193a2e743ed8e1f1e6e1d943a583330ebe51fc447848708ea1b749a186db0cfa217c20b8f21011212c62fb846c88eb15442c3855b291a152c0b086e30b66184437b867d081e11d42488dcc88eb03cc899847508a21ea42588dd68b6737346a287df1c29121ea468f370eca1f543a5947f111e1544246849d03ba16cc07980bf113a121c37b9335262219f41b18367081e0a2c40a82e1067634c2243c48d0c22121c2288dcc8fbf1244a2b470f95ee016416b947f0fa6223c05c88710fbe206444e80d1218e11a4a3f855103ba191c38793349033065c16b47d383360b5a3e7c3a9113d0b5e16b8e1c8f930ea431285ef0b990b5e16b87c9033d1a9e31e8819297a146c20a86ad0d4e22dc0d793548f9336a438b87c90e9a388a3e4cda90e2e387c7118af700b20b5c6d4871710d221ec3ef888f0f92011424487cf0fa62304aa58b9c91831d843d888b907b921ee6d4871705ae016443d819e917b189c113487b8b9a21a6711943b017a196431c8635017619f470f42d780b22bdca4986210c3a36a438b88bd05ae388c20a82271c3d0b5e42285570b8e1f7c44e887b10d2327461582d70ac20bdc0548e0685af40240fa888d0cce524c30e8621044e122431c87090ab6061c17b876d014202a43ca81df1a7635cc08082d6917b01641908e22916f089cab948b58ec23cda459c785070a0ecc1069301286902c605880288f9f0e241c28b608f93150429e8b9280b32bdc45e80590f920a7465a47c98f92067402c87c915ee22f4459839b0f9e38f213dc74d04f522ce14b8d108d630a8435848418bf21b423efc7df118d016602c819d0f9322f457b82a11b51016645e8af71082016414e8cb080b32bdc45e884100b20a74659405995ee22f402c88410f920a3438988b3053a32da459c6b506ce0d4431e8415116615c2420c059117a2bdc1cd8841052e22dc686484180b20e6c420871300b20e6c45e828d15ee215c1a88247052e344a42bc2971a1d016642b819f117a2bdc02c86b1053e1c6465846b1853a31f202cc8b502ca215c10983a70d62230438a8e3f0dce0f5402c48c18e321ac635888b5917a2bdc46188bd11822bda42bc8bd15ee2314464874d10ae22d2464c8571b6d231e62d829918f9231646088c385321c6468648c1852e33823e7c6b5032a09ec3e78e44917f0e3c0b944538926114a02cc059070122f60c18e2091770a0c421c34f1e91060e421819d0305216605a93a28307210c0c1887110b236a245cc3330db9060e4218da91172387c0cb8af7113a21ec45d8def0716029c79b88631f4a1d7c3b0849100fe1dac3d88c2b1b9a0f740c18333024611bc36e81a702b922ee44e848d10c6029c6f748b99086066c5ce48439086387245ac7151c7d1f4e1d987d290871c644218da9116a387245bc6b51c7522d670f87130a32388a459d3c30e761ab478048418d6a065413d88408e4b0a8c1a58f128b3b1c942ce46b18d6236da30cc2530c321cba451c561185522860e5826b061618ac34d8438913b47dc61548919fe208fe9f894cc846f08dc11f8380908736a442181950332387457b8e050926343c5d88453187d21a66878cb3187e1b1c702484395ee0d440ca8199112222746868e03175e32c4421890f10d122764478c2b23ee2114233886316a1224657b839b0552091c4488d0d1c062ebc61e8e3f11373d94103489191221c4c703489189261c4c6208bb31a26029c0618862911f223c05480a7167d223e64980a51725222e0538862910b03fc014471b876e0ed4620405f80be1c6a2cec05f0b391c9602f87248e3b017c38e487f893a)) (q (ReplayFast.packedGroup 6 0x1c5c528494395021c5c548494195961c4c564493f879a4e6a49eca490156298a49dca4f01522cca49bc3b7189521a643487170e32313249acb810e262e0a495c1b317a5249653089238e26297a48dcb470d8e298248ac7291382330a119c9c1015608ca176c3972aea1ca408080a105da4f04129490782c21d74a65431f87821b8418f48ffaa6651bca9e48fb815254e247cc6231d4d17d62fa8f9c8fff1ffc05380a916611ffea038a4a8cdf1ffc53080ab152116962a9866e8a7b24ac57f43df85520f7a1fac5a50a79049629683f4820b049408244398b5210e21dec3850779230e1da88f8915f0ea446147c99eea1f22358c07d0d61074e1e681d28e0f175c38343f58a3e0fd23ddc3930f7520f61d983b7154920262bf83a50d0a06b428e86f90c4206bc25e8f528fa31c6470747a18e2e232457f466d8cda1252392c9c118f51a2e4578ad08d0b0e940d686fa8cdb208431a88fa896b339c3898ce889370abc3d04471874a1a2c37c4301aa9e33a210ec3010d0a02ea0e3c4710439012e0e3804b008e077a1b0c66d02e502c601789072ad501f6058807d15f502c605883610b1a01f4284840d89362bfa1b0c07d081a0d847ba8afa86c301f424d836100fa2bfa206c36101620e6c154870f081a16242e6863b261612d41f4815111a918ee1cd82a927ba12d61b793d6881b02c41cd82a90e1e0d8403e8199081a126e3898afc881b2ae420683371595103658b8acb160e2ae44738a6086c302c403e850915f50b161e484b485471a843e8824e80fb02c403e82a3058a249448d840d120208241e382a304260e6c245821f0c7647e4387942309ee01cca058360881b066498488590e4a126a1efc39b02b6091a107d47b0c9501f6058807d29460b1410789308477029c45f41eb9a3a1c4c68d41bd907a13da07fc9151a0101f603e80b1032a034203ec0b10736248c38782c500fa056c1f4814f079624d449b84f680fb02c41cd89230e1e51ec0d280b112460e6c38782c5124a01f449a83df28560d2c1cd870f0332054427b85f30c7e088c10b898127a2094a03ec0b1069615dc491839b0e1e51ec492856f07961c3431c863502ae054435c84bd0446194c24f80ff09e601f423584ab101210342d240ff8aee02c41cd89230e1e15bc1e5870d0d7218e41118653093e18d425e81990dce51ec49284e5084a03fc9e794e5070208ec0af86cf05b6037483581eb20e903fe47f8251037a03fa1f9c3f3073639d41f44937912617cc48c4935a63217c49f349319c5a1c4c71540518292053c0288856925f4cd437c8553299d24960178225120f1844a7d46339f9612d40a0863281ff0dd407f85a491e7168c98e48738d8a0cb241ec4a90d91157e2fb936286e312a41b84559892634da1ced3e128aa0cb215dc51d0a362354a2a84f28287050c15d43718d7a21ca162c0b10736526c058839b12460b1449283e906de3dd49eb42c581620e6c491892507d20ebc1b9837106de0db448381950a121b6c18e86b305f2192c12980a1061a24bc2ac82c50739156636d831d0c9618ac329848d0d3615dc2ac902709d611ac03f88f30abe1c4c382883d0e9603b407989311267030c6814931852e245a479c92b01da1d143a3876b0ec223cc3948e2e925f15dc49189250db60c74496c49f0ca524ae61980c31a090e761ce864b04a6093c31f80470b4207121cec61f063a0e7436a4927923e1b72492c3510161248e15480b0923f119448f846c92231b6c48886dc9243248425b84b902aa4792490d2db02aa12ec8eb491f8086557248ec003123a07ec0f09292923b4b240f2928292370654058449b8546084c1cd9473093514c6298880882a7108c36d815308d5246632886050c7d245e5f3871317c910ee21d903e9223176432d4907833202c247fc2530baa0932404c52f0cc60e0229ec029015e027a098c53f0a7a33e2058c577016204c47ee916b0cf618942e6929f07d6199c47f8ad716062b1c52e8809156919ee56b8719162513e627c8ad0826302c456880b10262189c2e68673122213e638b8afe82632bf438c8ad0816302c46d684f901621c5c0a285cd026219ec71685ef8afe12f405d86390eb113e627c80b11b5913e648385cd0c4a0ea42f780b10e2e241c2e685c70aa64ef428e862529260ea42bb8e2d09f2067a48ac0c3185d13e6a1d881d097a17649d9807509f1241e058883b828a36b21dec391071e2e020a2c7191c5502c62bb8915253e067c48a89070162157c2e3851f0a3a3dd43e486270c4a4a7c9e481450d36196c1de82170c1e18ac382883b0ec2367469385c516f520be417942e8163241c0588db0922b241c05887a98f5236c2352cda30e263692058c66b120e15dc457819f1042125435286350d5e15bc05d84a9016223aa352c2890ade52f433580d111da1abc05886a5093e1b5436d919d0bae056c489c45b089e427a483c577120e4a7c0cf89070c4e173433989110b8e14743338f750f9e4a7c38b81451a9a2e9470d88091b092446410857f0175243e19d890a921b1c64486490b876a242a483c719120e243638b8e2e920f1c6448348fb873a23ea483c4950c6a0a241d786af0cd620848b5856f297a241c18080bb0d0a1b52483cc311a96360c4838d0292170a6474487c0920f0a643e08385283924165bd82071b5d23b64768c0a9207) (q (ReplayFast.packedGroup 6 0x19bc48a891a830f1ddc3fd87a3077e1584363892513821d7c3b5818715fe1c4c4c848678ebe270449147a380fa14243d18ca08ff701f43bb88671942219c3d1c6c715f51dde03e87770ff606643d1871318611e8e5978c4d14f62f5c14987a28ff7219c61747778a1230ba33dc67b0ac2019c0c1807d12961ddc0cc953311221c4c5788b991fe24fc43fd489191222e6a3bbc07d0ac2066437e88670eee25dc57748918ac22bcc4488c9a929701f4284819915f61fde5d085611fe21db43b094cd19411f4e14987f68fa336543898d928d4b0a4c9df467b81363082033c2d70306026c033867b043a219c434807d0fa61b1c245467b843a219c33d87190e2e384a33dc21d10ce1a92033c183131e252c03387190d621f4433d8cbe8fa31a143e8494b931e060c033807d0fa21a14640867b8d8e19ea3e8c94b0d8e3b62033c7d10d0a019a4c7c09b13261c5c4c786851895264e04d8c109323030c57e498f98221c6462448398a7e15045964727853a21820c1ccc91a021c9c0c188390e26341245dc71316b120e668186818d0255da0c1c7271a020f2c41c87271a020f2c0f3828d0332142404d88bb17be04ec5a681831536333c72d876d0ec2394c62b48bb917634024c6cb5728de2d3a45dc0451a051c9e45d871919b908761a788210e4e125431a821c9177026c2bb88bb033d18be3178a94917734048048d02896b316c42291f710c10f5e1a081410d8a0cb42fd84f6828b051425a409b87ae026c45d8195198922ee0ca8ce5069e22ec67487131dce339a45dc8bb19c9262e5aa94cd18bd26262d5927087af0f5c04d81951a4d261e05380a518c924d60e1916903490f5e0ca809b07ae24d445d951b0dfa0f5c45d883a926b19ac0ca868510750f5e04d83d7032a36b21ebc195013624d41eb8f750f510f5e56887a918f61cc4106829307ad24d60ca893492bb13f45d44935926a063c5bf4935869e063c77389348f47185431644db852618b21ebc6110f750ac627e8d50828b1c5c38c8d1e81370ac46a482b115f60514158809b00fa1c5c37e895d1c71026e0a282b107b615dc0c787171c5a50ec05e83d701720e940b3857f0d0a18e426d81ad01361be479489790c8203a229dc5410a762ea20a2c2b1028918be38b8aa485630ac43f8871707b618bc16b8d4d00261cee27e8d428c5f19ac6a6462d841a1eea158c2b105671c646a542b191762432156c63d0e7503162b386e1077e08341c689c10ebe1dac41b87a322f245d415682b30562048c195869b0e0a18bc3168261018910ee3a6860083d310ec0f48203221d26161da89689307527c325497f83e245824bec2af0396396c093902092f70d240ae496592ca41e493681f124650cc63c48f6a828f0d941984011802200340a349798c8602f24b2c96503ca07f48434965a52e078c85d491392f2244c4b249798892115422b90a0927342cc22190aa91670134209485b83662f4240fcf212ab920365e881b317e11c2e40f80028d1b4d4438585250a361b4c26846798ba2531431446138be202ea2cec5530b8d0a162a9868c8467105431e86790bf20a120dac93926b1031e1b2885a818b08341c68233067a45d430981b5018e03142ce4809872608ca3d2c9ad0a190d7e2bf943b017a17c41af45118c3a18840d7865b12a106a62bf86bb035105be3b0956502de144445947818aca3872360d4f51aa9012e1d58557292e012a33cc57f082a52f428d80cc8ac70abc37087810f4a1c0c3cf946a84c715fc25985ef0ac612f433c925c835315fc1af81a90c42098c0d74685901a2022238c57f0d0a4f14360847092d30e244b44953866a4f4a08dc4f711aa132c99a41138226046c01444b38946254a131c26309651ab631e84150d5a3c7a4bbd3f11fe125d61508f8292e7153c26847738ee6396a441c88312e31ebc4b6496f8c46194a4b6c3b3052a3e0a45ac8b50f611f1613187c48b27021419d87850b25221e157888692d706bc99a47218c721c824b4d2d1067650321fec69d10510fce10983c705520e6c2c486250b9a148c1f99182867b02ac19e89c0869b0ecc19a82af07fa0d324b3c291016d1bfe2a5954a8d1b0ea437f868d230518c6318918292cb4b6422890b28ff30b843fc49398be64f84142471182ca0e9c38848bd8d5e0c1a3e8c7d11b411a162bf86850d77167c45e44718d76098c0d78470917b18e42864657854e18f432b477795de37f464b8777172d0d0e7ba83428ff73264a658af08beb2e6c3898b9889ab15fc2e385cd0c4e22f428d8964869b0e1c1d9834c82774f0c26a85f502751c963928b7a839b0e6c0e64459851e116223ac39f297a146c23a46578ae21fec32b4343874a1a043988343056a24e241fcbbb0e262ef23b9c773107e3e5223ac57f08ea188499a49658ce61c2431c80ba92c718f49e18f2c92c329644e08a8892bf524c2ab935d0ba210e40fa495d8b9a15fca1d80bd0be206b24adc5cd0b1215fc0d6851b0c724dea49fc219127d25661ae82d292af2a044e08a5092ab4c4445486210c3a07da3d0c6730da91a2e3d0868a92a7154ca7183ea8917122c64287191985122e38b87131905087e1e1876b106e45e48ba8123017e122c10f862b28464ed43824951895254024a7c29d0109253653d871314f1252e6608717190125269f894ca928f33043898cbe928b) (ReplayFast.packedGroup 6 0x335472d876d0a031d844c544bf847e328221cc09d07963bdc068835f06420aa41ef8d0107cb030c0af435f864230ba1aac29722e50c862bd809d08720f2c190863d054e12fc2264321813a0d44190809d039a142402c831906aa315c6818ccf169a14fc4a48e5a86ab14242ae8ff10eda0efc0b181cd06aa08fc4db86df286a0abc5b54355936631d2190c319107202740e6832116362efc5ec8be5299602943b287630f121e5c4b086ef129d0c86618839116462f2c5fc822f82c208ba18cc199013907266058c7b0d8e367204ec09d1b5a02740e4828f002626ba04ec09d15f60c643a6809d15360c640e484d50e9a122404e88fd06422afc52b8a870b362ba218cc09d15f602740e4828f0d4e135424482d715362afc5388967150d02760e4809d06aa06a48b581678d1a0b5a04ec5010e9a0d54680835503921404190809d05ae02f4a1d85f10d7206bc1f5853b103a1ac405f862b07660a6443d893f01de1d143a3878d0ec21a9445f8b42813b140405e862b287617c434d81c906421d341aa857709b23b1436686590b9a02e404e83191a0102762f8857302ce15fc373855306be0f944bc8641013a252a280c3550a020b5c4808d010a020b5c8b58355070a30bc6c0833512151e960d4868c8a03072428081a906aa1a3627e8e168a030d542808c2f1b023404243c487105114061aa8299185e02dc6c0435583920a3c16b8489002613543538501287602f4190869b0c560c6447b8ccf18ae33c45a6833520210c6618c84fd1af90c6614c8335021e0d543d881230ec20c6405f8855191e3cdc59d450183920a3c16b848909aa1a9c2808bdf199e1fbc62b450183920a3c16b84890026135414c850117f231d43638d708a0302dc3d541c9839220ea1f8c76b0f5e0ef61c2833b1f5d07260e4807d29821abc3198a7d05560b04141c6d528a61b3a0e4c57b039201649b6874d28760fc434d850109fa0ef448282830d1a3582141c283159a1e9456949058506336c66f87a592461024a4c468d8b821e743b089051b390ef6a1d869b077a1c646c1868d154625b43d985c08d1b0ec419d82a107ba1ebc3cd8d030b830cdc42943d5854202da182c385067617020e4c059031e13f42c081c912c60f5420a863d297a1a6c292851b137e0abc182833729750c16a8e8337060a304c6048c0d178a04644d1861503661a3491b92510c8e000a182c2c10e322f544c68c3b1112199c9e341c989fa16040e489bb137a0c146af8ccd1ac60a5c23381190aaa0284363817d074e31ca182c719070a243c66b41c99386072419b87a519b9072672d876f0f3e1db43ca812707760abc41480b7066a1a6c18281c90db61b540ad866705b6254a4e1cc0b0e3230c24dfcd610e32360a087c385021d26f65648719157526ee5fb8719180526e672d8cce92a32f5c3898bd48053215ca5880288df70a241b6895106c61abc24a811b11aa19f437d4021853600840d9835b067918c615786308bdf0e343444511a5a222fc65380ab1bf10a3e410828906da0d8c4a8851129de17ba117c28f045d26de59689b316e508be0d9820d0dbe0ee41578337045e1bbc9c149b586ca558a4d9c3370f4926c6106833c92fb2cbc3898b2c925f2dd43898b728f4b0efc4be450d83662c6212dce5b024e058c1c280b7066a0abc12d43d187a215fc9a887a50a1a146c31086f687e30fc4a1d45898666536a24bc3cb073e162431285cd0a3624bc24b4985930a37b24d7cda9135b13f46d348cb919633a41dc8d6693570ad46b648eb8d5e23ac24a42858c4a0a124d3c98f1c09044e1a081128c630e3ca7f4393876a00821bac3750c610cf61c9833c934b0f6ca7a4301aa9a0c0212ac52704a920b62a7882c934754bc0df4953870a254a11bc007046d26861cf9356830f13640c347818ac21e0235dc5a90d75254635489508873167c21c499f8306332a033c2c100cd096e1dc825a90a31554428499d87524f5a12ac51f04a9015e374805693372d142e28c70927724ec5b44999964e13f459241538d66054a4cbc15703bd25861c681b312c12656a11821092b3256411649938232225a4c7c4fd1bf926360d98bf492c30cdc9e945b7867616da119c57106ce08ca07dc12102d203ea4abc3511245252e79480e8927f4d9c77247258e4a3672491d2e905051a0e08c8555278e133c3419414923719bc5794915931a2d2222cc1b308b113be804819e847f08fc7d543a389de1b6a164c1170746059415a83cd05921fb2486ccaf09fa32da3fcc3a50ff1228e5448a8d150213f42848af6904b25745d847fb87321fe61a593568f5713f461447a9996613f465547a38aee20923bbc8fb16422f22170c29d01dd04f6a1182e11035044e15a813d022605ac49f46f992c22baa340c957159d19ee32386f88abb15744514181a8460602170c5f909ed09e648687a882f31fe4170827902f10b267a682c8837b06f4279462d8b46167c3684247980a1c4c60140678d62061c0338183013601640cc8af70172223c123955f0c5a3fc43b687610cf653343408cb28cf72cfc3638b928c5b2f3c59387ab0c5a18443988c3e848f2bdc1a583990796091c238884501a222741468ef708ce43140e58bfc830f019c33d809b03061ddc03e87fb0f4606640c38915151e1c4c548491580fa15847f8876d0ec224543898ca2922b)))) (q (q (ReplayFast.packedGroup 6 0xb04098823b047a1634358863b09fa342211ec199048e04c4a37823b01720e7c06282c128f20ab43ff8b4d18ae1a642e287650e96124c14680f3036608f2156cc55169633cc05281b30d32041c8698155047a40ca123c23b18be33dc3ff80c5092602e4098839f058251e414e81b30d3208f407985010e8d08f61f390f7040a43fa11dc131073e0314160823b055216343ba899d06de0fa4358807d06a206544c7823d0b8a209211ec75f0ed61f0461c423b833202e411d88ff02620e7c1609479018a06541a88309047a1ddc123850d163a0cdc87b4247852e0e3c45f875f0eca1e24123879b055a2f0c40885c0847b0c2411d8351026251bc062809d0f82030c3b68761047a0b1418f86c716660a5c0e583371efd0b162e28324847b03143e0876d0ac20c2411d8351026251bc1cf82c128f20274146823d058a10e418f84930bda01fc400431f82c6224459c831f16d110e63e0876d0ec2114c192d4cd06490c2611d8131032a23fca3780c5079208f43bb8999071e22fc3b28789061213f422c8bce861311645e6424788b22f2211ec8ff047a55a424985890a7d08f63e0876d0ec210e4288423b833202e4098839f058251e4062823b032a08f43bb892b052e43d211dc0c5032a0a3411d823d896a1f043b687610a8224fc45f423b92562cac61289b117a507ae25a823f08a6325a098c199013a08ec0f580c5032a245c11e81310d62120c1238e5b066e1db444387610b8a33ea098c09d047608f405c8130857f199c36e424799ae1c4c66c4131813a08ec15f81b3018a0a7409881eb0582532c05287650ec61d2c3c487972aee199ca29885d21fe08142c080f28477065404e80c50612138c15486b109060d440cc823b048e0a5c0e5833724ea0754a548e7d016a144a11dc7c10eda1d8411d8713136e17144d98d7884771f043b68761136654cc04e892f047635ea271c199018a15cc14984e300b202e404e830906a20f241628599048e1ddc0e58337220d166604e81630f821b1c3b688910e260c7c6bc4573813a254404e82c10f821db43b085730e26266c64c45738f821db43b0955b1121138ea99809d071a0834271897d0eee02cca6544e3847e1b1c2fa4309813a1f7c3e0876d0ec20c244a394cd033220fa184c09d07360aa4358870f13661f4215fcc630e26318211ec8bb16ad0316062818f013a138c06281950c5e15dc7ee859b02c20e3c11e859925a21d7c15f86e109fa0b5c35883c9128615cc1069324857f027427180c5032a166c31785771fba2bcc56d883d057e0b5c35883c9128654fc3bd8572857f027411e84fd0b3108f604e859b071e05842bb8fdd0f9e4c444aa89430c2215cc106823d0dc21c5c992875f0d0108f6579801b15b5031627186e5013a0b042bb80c51fba0c240b281f529920eaca49929f0b56167c2d4859909360f6427e82d71092265c00f823d057d126e1a4833d83ee1b6a184d36d018b06645388a9b15f6138ca3780c515ee1ac41e4830914ae1b841df8163071e0cf4968875f157e4c941068a86867b2b04544849b0df10c2604e8af314c22c1c54885ef159503162718afb018a51bc27e8308818b027457d84e328de1a34a3b828d0d4a031427e8a58818b120c1e28351018a13f454440c582c6083406281a106791a9627e8aea8d1b13f4583459b928a29822cccad30e2e2c1a2b9cacb0e2e2aea2aec865013a24943af88bf12361c4c5788867151d138e04e840c892f264455143198aaa138a184ca9d13662b02117c1b3151102761178195013908be04e822f0dda0e7c18c84970a1251bc35384d512be54f4226828d061215743bb8b23117e1d943d5874b108a2274077455d94e6298c5348a6f0bde2922184c55d07b60c242b9888f108a227423382f7077633422b9c5730b1213f448a458989fa55a43638b3c8ae715cc2c494cd0ebe1dac4dc458998b2544462745739fe24fc421c430986122bda24bcc2f013a0664117831915f615cc24b8e1f120234022b9c497013a15cc5aa8b71082a16244d045738582027423a854125e622fc3af876b097f396c6c04497813a0664160809d092e11d603e8474892f15847f887710f221db43b083bf0186027424b84bf0b3214fca51862b0d4a2d0a29fc88f10da2cfa25fc541117e1714a6692d1111e098c6484497892e12d62cc893f10da2d0a24bc5611fe21db43b0823f0b8a325a23ac49703990c6618c822f22d615740d48489187202741cf870f051a06a41a28199039a11d48b58489097e2d3425a84890f4912fe25f888f108a119a25fcff10eda1d844ae8439871e107c11f8325a5a2324218cc09d045e0e7c23a8489068a066438781cd051a2a8452b8aef151a0ab610681b3067908be1568afb0af60ab457d809d079608bc153844d06ce1ab2117c09d07960c6419082ad0a1208bc1848058845f29e45348a6514c629241c8822e86430e6c35f4309953626cc55f42ad813a0b0418c8321061245ac35d805906be10e420a863d054e195c98493f5068a4eec1568325130612fc650853b814a1a6225fcb4303660a748f884df247510e604e831906420c241af8c2f22d601645d08ca1047e34021afc39b0e350c261af832108721054480869b00b20c246c04439813a0d7c2b08321063210e425f8059294618ac6808ff1077e030c3b887910d4a328225fcba1097e) (ReplayFast.packedGroup 6 0x8c013834b1dce008c01386fd0ff606641a5801f0306061c033839f15f601c431282a907d20dbc12980a110f60a5c233407183d60a4c3d440278046009c31d81990262007c011839f004e1ad40c18c670f821db43b086c7299a2d6a013c023003e009c110813b0d61009e0cc80c50262008c1cf801f01722d94a6680a50ebe1dac3e08183054e26840ad9479053a43d481b81fd2239008e00f80710ff6008c04d80270fbe1a1c0e48066804f01dc038809d07320d2c9ab80d309060aa40a287fd003e060c06183bf0ac252d414b80270349051615480d3090601c400f839906964d5c0c38023036e1ff4abb8677147101de038839906964d5c033802301a61a1c03b84fd195e1c4c65640d380ee027400f807107320d2c9ab81830f821dbc3cf87710f221db4415876101860efc03385610046251c154833f07d21f440cc836d06de049c41f854105da0a5c0e5830b0d3a393203bc09d003e01c41cc834b26ae060c0338023047e066441f868709fa01da04ec023081901c6011801f1a9a007c3898d4a80470664059809d00e2007c06986850dfa11c4022895b06961fe4011806703060a341628c39047e1622069c09d0166007c069814517821354123414581a602741cf8071003e051426a86a70a121224226818318d60a34156414581a6027400f813b0d62319a09dc2b10b1a31ba069c0b3003e2fb4038801f0ab2034c09d81831202351209dc29301861b1c4308b5a81a70274038801f0ab205140c182a7046602fc3938b5c813b01c405983cb003e0274284832100b2073406981e70d0e060c09d828d050e0b165e582ad8f82030c3b8876f0f221e7c63a812711410a1e00f818300b201c405987ab041a1f04061823f0ee21e442dd8b6a839b02741e58321003e319c00f80b317da007c04e85190306142402c8071028b08fc5ae409d80e202cc00f809d06961fec0e681830fee30ba04ec07101660f2c00f8b6517e60274062835f07be09ec154818301a23bdc1f240c5803e31ba04ec01f01662fcc05294cd0ebe1d943b5874b0f82060c48080591cb6348c00f8657017e1564170407180e2051457b80c500260272062c071028a031457b424786be11d20a2c01f0d0a2aba062c071018a17a2098c01f155d031600f86fd155d01c657d83cb06420f6c00f807114fe1a1c45140b3803e1d3404d407195f6142402c8071013b13f457a4071803e143c3438957154e29345338e5b0eda1d844e08aac803f02cc03881450f920274062801f026231ea11dcb3518f104c638b8ca4803f02740598071018a051411d87c9031e524c4468673299201240fa855702ca1b942bb82870e2e386c1238503003e04c46ea4287813a01c40628145047602cc16087c9031e1a2ca49888d0ce6532402481f50096155c0b286e50aee369c123801f0262127cab8413182a604c2123c99710920b1211dc0c5048e1c5c5bd82470e2e08ec062838d028a367414388771b4e1a246b042878e2e26ba123c09d174a02740628db1004237da11dc09d018a08ec0a28071262219fc30882470e2e2dec05294cd0eca1e244a742479b622e9414f94cd0f761d841ad87b111721e0a11dc09d018a13e20a2c0c5047504c62568574818b02cc03883f3033202e41cf82c128f21ad415380c519421a6429d80a9172d031603880b3073e1ad457d4071813a01c413c407797561c4c5d64071826202cc15383c7018a0b040cc86b506a205141b28367032a091c02c884f00ee4da4984812100e21ff4359881b126901de7878c3500ee238a123c0c5013a072627e8e1b0e263862062c09d04f206640628301028b02cc104833307360a94358809d032a1ad438787df103220fc3e888871cb639343b68761040e3842062c09d04f20314059805902620f1c35a8365109e0d9c1a882a70ffa4ba435486b303f23c7a062c0c50e262e8c05982a7017205141c78713116204c40ca86b506ce0d443af876b05824ba497c81f90c96517c05f930922ea17f461388fb0d322f520a2c0b3054e0f1c04e88190aba1ad41a8876b06ce06544a6917522f2396c05f812312820a1c35592e903f1031604e8ba5016602740628131194a232435a836706a20a9c97492f903f2517c05f87268263027449840c590322bcc58b891b1522185432f82dc816702cc358809d018a1c5c15685c70aa613f470d40c581661ac409882ad0b8e154c4d640b38262031404e8247016616e40a281c90e2e553418f8b592992524c6858cfb0c2202a427e82d70792559c2c9431f8166072438b809d018a553409885b90a82532c3b087b1061233640a2824712aa0f241628d0a86130cd408741c982623374059c2470166027409883090916532406281c90e2e0e140c78bd712160ccc424890c861303140598247013a072438b8309111a524c33e861d063e063c619431f871a1b1c4858335093635ea184c0b30262027418481c9018a0e3448741c9818a02cc098818f03910c260c78868858b13f416b40b381661c5c0988c7b02620b14059871716f50b1610680c5071a02cc1e087170dc2150426d89070c220abc1238131055a4c446d38d6109fa0b12180c09d04f102ce04e80b319490b161e482d6816702745d2820d071a031404e813106021504a6580a501650ab604e813104f1091e098823b84760274716423d9c5a08ee38b8dac8263)) (q (ReplayFast.packedGroup 6 0x1dc152818f020616cc05783a726124da49d1823300cd044603b818f01a102be09f807509ed01de0e481030b6602bc0cd831d048e01dc152892c81af0a8408b4077803e066c94f8077020616cc0e480af0d6e05140c78268815f091c08185b303920e9c09880d7054a04440a88135015e019c45b861f122104460da84f681af007c0cd929f00ee040c2d981c9048e04c446b8145031e0e9c1ec80d702a2053c0a48135015e05f428f83f5001e46341ab85130dae0e9c18c813502ca4fa4529823700a1035e08185b30262072412388d700ee063c1ec827f253e0e9c27b823511aa04449ac817d0b56167c06b86830d2e056c36c413180ee091c94f819b020616cc006813f09ee109c03d806f028a127c06b82a5022e04c42d181c505421b3a098c2230ca5035e00f819b253e01dc0e48247020616cc46b8145093e04c40bb8157231a035c6968b8a8263007c0c7819b02ba0ccc0984077848e040c2d981c9074e15bc357828700ee052409a80af02fa1474278882126b10a1e00f81030b66072414386af0ade1b9c123929f031e066c0b2813f09ee08d446a84f500de198c38880b3092a1c3442686d50c560ebc199870706ae127c08b826b055b244c60e426b803e06dc1c583dd0f5e1e3467f8d7f1fc2030c13542878d5e15bc0a084d7284201ec03b4145803e066c0a24269a31a04c61ab81171ed209a44358131036e1dac1c58e6484ff0e9c28e84ab0c1614c2123d29f048e066c13cc25b022d09a66228c4684b7007c13481b6828b2b540a28b0e8223045408883f4848f040c2d981c90ade1abc3b3807702a2213203bc4f5046a235425580768393066c09d4131803e3fc467f41038332007c098819b0206063c00f8131033629d4038824705922b14093856515aa3c640e48a8b04b6545c0c2876b0f5e0a6c7c141c9803e04c40cd8103003e07240cd8ad5028a01c44b182468393096c098819b0391096e0989009048f04c40cd818280fb01f46ad4131833606940cc801f00e204c408b82470e2a096c13c827f1616007c3a68c2c84ff007c13f8415231a1a6ca5f8d7e84ff007c6c887ef197909e600f825b022e04c438a8247027601c40c78963188e0f546c8425b803e045c0988715048e04ec0388ac51622258c3a694bd082a2a2c53a85250d36049c3eb879d0f2a25843338669278e2c02123c01f0276045c09880710e2a523c714423f803e35fa11ec3910a921854172835d105d08cea3888b6826304c40dbc01f1c4d04c600f823d036e08cc11f818f04b62234a4986670c2204c45e88bff1846547442d80a929222582098c01f076e091c63b81311ae9096e00f8a7507fa2b1211ec18f003e06dc607823d1aca091e00f918d110d08fe09d87c900e108f600f8dbf046704ec44694930cfa079e30e849a836f007c09d807103ce06dc7259261003e523c2438d8e836f063c00f80710d4e541c00f86a716221f2465e829f292606dc70641e7803e36fc3538dc08277007c71240f78aae05944469493299e03dc09d41b7815218442c94187803e36f2038c19b00e101f638a8d5c80e3007c03e81b70332063c00f807d034a040c00f807d030e01c40d281e7158a007c53a8ad5071607ae72d876b12e1079e80481c880e306640c7818700fa01c40e6c01f020602ca0e4c01f0c2d01c600f8d2900e21c542bd8d5880e3007c5f88ab31a523eac3b687850532355c94f94931a7a01c463641b7933e040c54f41ad803e040a0d2c01f1a8d061e03e81670307007c3f94167803e355203ec18f00f904ee9c481ae80fb066c03e80c5803e30b203ec19b003e33fc03e813b018a0e4419d80d28277066c00f813b00fa03140a2c715162104ee03e813b018a066c00f8a9f0dbe096c2bd8ac48277066c00f8c43018a01f409d801f072234544d280d28277007c586409d803e027208bc01f1b5503160cd801f022e031403e8d171ed2524c94f8cf50c223174098c0a9053e164a08bc01f018a066c54f40c583360312069c29907663a247d540c580fa02cc00f8c2d07660fc47d540b3803e2be204ec1b318ed026e00f8e2880fb007c0cd81991b5501de13f800f07e9019e1d380af2625011655b8d411e6e2d9a011ca7900462f92013c933092d008e0618c30803f007c01187f1004d007e00f809a804f007c03b402380ce007e01380b30046007c02286850dfa30e2038c611070e2d0200fc01f004e02cc5f6402380461c6401380b31861008e05980270046302a013c17f004615dc038807d09de009c04dc023047901f601380778046007c6a687171a4d01c60138067804609e2013c0270046019c10e82d70d0e011427e89af0e323862033c0270046007c0338013051e1cec16b4067803e0acc011801f1a4d009e011801f00ee15fc033807d253e171c2e6862505ae146c2a994bd030601c404d81ad0c72192c14680268137007c158407180ee019c2e3855300fa1e8a033c06700ee01c448086fd0046059a038c01f1a91019e03b8023003e060c04d87c10eda1e1404e86fd0d0a019c03881172926077c30880a1018a124c6d09231192d031643682ff1901027600f818301360314363801f1a7d026e03b809b0d0a1bf43d1409b803e2ad203bc0231075009e4ae8453134d008e011807706963b9c011802700ee1bf400f87fb0136061c61c4077832a009c00f8bec804f) (q (ReplayFast.packedGroup 6 0x16de0019097290642022dac5b508ae115421e90ac8b6b24e422d844525c5137626e84df244116be94381e5024916961b1901c85e3409c17884bd8ba612f223dd2bd259611ec896459b8cd225921f6c34112510dee1bd83ec8b3323ac28e93608b170ec44ba403f807e052444b45898aa21d422c0d58508a211149534577a892111422d92ae89d313a446085368aeb54a44744573863e06cc0b34561896a0cdc0b3455d854e0a42089c1130b15156e86f90d9040a40ba2acc7650ec61e243cb895886f34f6424c42e98cde02945cd423386f2001c1744183830608ca012c025033d12f6026841689670c74463822288031c5412342578bf6095a1f5c44f26561ee21e9c4a30aa21b942b4840107d612cc29b860707de12f41e983070be6076a00fc01f1fc1155e00f85b48aab007c2d743ff803e0ffa2a0c01f231914fe00f95068a77007ca5b4531803e4e5a1abc01f06ad04be00f812e8a4b007c77e4519803e2a1228bc01f153d144e00f8be28a23007c68b450d803e391a285c01f1c15141e00f8bb68a0b007c56a4503803e37c2280c01f1c1113f600f8aec89f3007c28244f1803e141a277c01f0a1513b600f8cd289c7007c5b744db803e348226bc01f1ae9135600f8d64896b007c6c644ad803e3642255c01f1bb1125e00f8dfa892b007c61b4493803e361a245c01f1b65121e00f8d068907007c7194475803e38d2238c01f1c6d119e00f8e3a88b3007c71e4453803e3072226c01f1651111e00f8bfe8873007c5f84415803e310a206c01f1b7d0ff600f8d9e87eb007c6cd43f1803e31b21f2c01f1a790f6600f8d4e87ab007c69443ab803e355a1d3c01f1ab10e6600f8c768723007c65d4381803e2f421b6c01f193d0d2e00f8c94867f007c63f4325803e32a218fc01f19710c6600f8b7c861b007c5dc430b803e2e52180c01f16c50bfe00f8ba685db007c5da42e5803e296a164c01f173d0ac600f8cf4855b007c5a94291803e33fa13ec01f19c509ae00f8d1484d3007c6f2425b803e3702123c01f1c1908de00f8e4a83eb007c72441df803e34620e4c01f1979063e00f8de682fb007c6e74177803e2b920b2c01f19dd054e00f8c8c8233045408c81e52426137c962413583f607bc9194125a52e49b40f092cc82334a0426f9202822b3d54925406980d23c1207bc6930cc9027e05a94168133104493980432079025e37486eb017501dea87820680af0d8c8a740498cfe513c9884029833600a408185b30092264c00f8dab0cda096a024c01f03362be400f80570092066c033807718fe34a46d98d9b1b7e367c33480a90c2a23443d68f5a80ef007c08185b300ce00a40cd818f0092015c0b288d7093e3c6412d86e70ade1abca60849511d61b5436d81450c561474296833302b609ac38382ac80af01240cd802900ce040c2d9801f1b56096c35794c111e220843b3814526920aac141404b803e26a2024c01f0336040c2d980290092012c02b8ae51092056c24f891280af007c024804b031e066c08185b30052019c4249493051e056c4cb849f0c2201dc48980a12a0e0a8464685931a65012e08185b30052054c0fa4029833600960148601004a040c2d9916b06a500a600f80250666063c03381030b66265ca4980a10c22015c7ee8117050e541c15083dd0f621e1404b4025803e009408185b304d200940148601003e019c08185b31202012c7fd85b5046d00a60128601003e019c08185b3120200a47fd85b5048d012e2b786e702ca1a4c2aa81190946275426085d707de0492014c56f0dce059434985550232128c4ea8851081213041f78759061a05f2012c233111a524c2e881030b6600a40a7815503be009416487c713a9009600f802902aa077c050888d292618443338067031e040c2d9805700960a3408b82872a0e0f743d88785004a025e00f8cb9129e3552025c1030b6600a40a7815503be015c1d585570096117c23184f7083a1942025c01f00ce040c15980971fb900a6014809f0292223408185b32926077c3e389d5299e027c02586470131012e033804b020616cc0e48291088d027e446815d0f6e127c04cc9130221025e13f829f197100a6a49861d0756040c2d980290c8e3cec23783d3009100a600f81030b6600a40a481df00ae223409a814127d2048c033804b0756155c372818f02ca027c25185a510ae025c04c83810a6e0ebc2ad82b12a3a09fc0c2876b0f5e3f743c18cb8813f040c2d980290292077c024846b09da03da02bc56f108e03da014d4930c3a22342e8806700960eac2ab81030b6605940ae811502ee04640d394cf0d2a11bc23580cd0cba191c212823500520b9410c8057013e09f449a42e5828a0ac2164d4cf0d2a196416442e1803e31fc0d98d28859349a427b4145828a007c28b42b3a5424a7422782b2858b007c4064025803e1e543c28ab3004a2a2a159c01f25424a748e287b909724ce2158d237211207f49504291827e4d62143c01f28c109fe00f8c7f053a2b52134d39f22d61802123c233046f29f415592a48467007c36041c9803e366c64685b71a65051600f8ad515160a4454f4131803e366c572829919dd044600f8de2815f44cc227914080cf06640334077803e244c6cd4067820616cc0e483a70336063c03b81110426019c18e82a5114a093c9d1807500d2233c49640678222) (ReplayFast.packedGroup 6 0x4aa2023c39f0e1d007e059819907360aa43878195003e0f2c13d83df06ba034477b815e803f007c09781ad00ce0e6c154870f006606540e583510d6a0c840ef851303621b6c974807705f2015c02381c480ef1bb418e82b100ee01620e5c1ad00ce0e6c154870f032a10540b3826b03ea08242b38333110e119c10f875f0b8a1402097c39b05521c3c27686b50969007e033839b05521c3c0198195003e04bc22384ad1136135a097c39b05521c3c00f812f032a09640198067072e06b429d829703964fe40ea80b5049a082c1b7832103ea059c2b085628397072c14b82a9032a09640d692e10872105419b835124e9007e12c839b05521c3c0ca83cb06ba034477b823f003e0d52033c0b3035a019c16441b187360aa43878033032a02cc0d682870362059c21c86b5064209fc4cf4287832a0e6c154870f016600cc24184950d6a0c84243827f86de0a1c30c41b187360aa43878033072e0654968827f020e19a43af87630c221dac3cb82ad06a21ad417c81b105b20abc223872f09d90ab6968875f0ed612d420a82af0e5e462c43c826a850f0e6c154870f0066065430880b3035a0a1c13f84951136125a143c43911360f9213fd2d1263621ba129c36706ca0f1c2b383c30ed620dc0c29175024602fc1958a3528bd093e0d281b306d901d603a8128842f352470b86691c5503de0a086bd057a4f7c07b420f8b820fd2082c6ed0c0100ce0db80b3035a02741d4862500ce00cc154858d07e655ec0ca899d041e082c1b7832107d2055c0ad8217020a093c1c7826b09b60f9421c81cb014e030c882874922e5093e27182ad26961132082c2ed042e09ac08284db09ae124c22380a7020e030c86b874922a504160e591b90a0a072c7b6853b014e107c882875f21321d249928105018610e210bc29704d500ce05981b7035a0274033821500660a341ab82131339085610a83d507120c0210ac385071e0c62019c0b3036e06b404e80670066135c1fe830b07ca0ec44b4859d092d00ce05981b7035a0274033803309b60f541808f37261a162a019c0b3036e02740d6806700660a9410b82150591085e26a851709da1d843d88304842b107c3b087b10b16045a019c0b3036e06b42a0809d00ce189410a8251115e00cc8ac93f9042e4a8c94e84810c2d085e31283a904a6085c1289159115e0d4c31385cd29f21f649bb867301d2192c05d849f0be611aa10ac625075202d413f8533049e075410a93fb042109fe1d4804729f100ce3128251222a45641a991170c4e173488586d321ae44740199122813b06b404e83f10052150413f828703b202e4170834b0d3245a4ab694e886970cfc1cc834b22e22cea1f8c36d035a02740cc82e101720e7ca3c86990349027614681ad071a02741558fff035a0764143854105c20fc404283fd061614c42c989690c22125c988850087e30cfc1a58b3b0a62452a0ecc3e5010a0fc204ec1ad071a1b941cf82a70aba51e49af83e707c202740ea81d7002e00642d585a903b1027617080b9051a027487981cb09c6135c4d88398813b02740e5910703f6443a1c6c1990051027604e84da850f0a1c18c838f07a90d7616a80c486630b5c081819e8503015c14042e592de07e4328427f854209fa170c63905ca0d2a16ac0c305210b4e0d6817482df05841c280a502dd09be2a1843a847b06b42e283d4845b0a949a341758052067a054c1ad0052067c0d680290a0e0eac206874d046e0edc1de87b10ec23cdc285408584de00a404283d5060241f41da83b7076610e41d3874d133d021611e802902ea00840d9829f01521fd40428506815300a41378175004206cc1c687870f0a02a43cb87b105fe12ec11682d2847b00a41378175004206cc14f838d047a141c04287870f0a1e5c3d882d5045b0d643c140a98f0a1ec43c5872d005209bc0ba802103660e3411080b901520bb40df90f70692162c28b4085805209bc0ba802103660a7c1c680a9010a08b4308835b06ba0ef43d8879505a6217425d82ff0aa652720bac029063205d4aa3878a82eb0884014827f05c202a413783190a9605d4083848b071a021411687f50c220d742068553071a527416a95470f3105d61c6855902e909be05482210666060c0d68029017219741c6865f05c209fc18c854b0ab60cc40ba87650ec61e243cb826f057e0b62198c18301520b3c0839103091619fc20683310fe9156e453944b28a645a4269855b020e122a32fc33b0cbb06b40d244fd835a00a2172c65d09fa02ac172465d8152029418542e984420ba448d43c184420f0439e80a51709195e24e84650db64be4ab040af893a17cc2f8891f0da902662488639013202ba2c7c63b0b1d08ee31c823b014a2de231dc895009a55e213ec27d23aa113c8ef43c18c721cf213ec443086e476212dc63b04fa0f0412d463b876e0ecc0ef45e98bd20fd231cc0a701522cea2a3c5471b9118be88e90d7222e0fae25c83ea8bdf05c42a384968a2f17bc271417187123cdc0b8850587ca041c24b435786ae141414a85168c2f0ff41588f5909ad182e02193ea8bfb1c7c208804302b917d62fa92b908aa4aea2fac44f08924b222f7cf3709ad17b642987b3060917a613485c18e2a063a2ddc5bb20ae45ec0f1916c8b7716ec82581e5209116ee0fe897e8b7316e494881e324bd16e60fe81f12455))))) (q (q (q (ReplayFast.packedGroup 6 0x22a402481bf0c8e129442081e90d9d0266376806700661544028835128fe066c05c80fd02ae056c004819701321b8c33f889f262222a4269836306ce191ca3391b30aee00349848f0f14f902662a886e501ca244c0bc8583085216ac2d4809881fb0da450d933481cb103ca94812e80a31bb4033803303360674004819728fe5234016934325f21b7436d867d0172103c0c680e5029e03f416b865b0c3a071c0e0805081fb1364420801102bd0396376806700661b6c36e867d031a00249a1811b081e160c0cd947f091a4be40ce8197291a00b40d882d728ce2104072815d00fe03f4323893481fb1bb4019855128fe4cd43258383051a03f413e81d509fe06240938d7c83ab05bc53880f30e8e1d2c3b087b511de13fc5fd830917dd03f66b481cb01fa1d7c3b2876b0e96396c0798a6c81cb0554a6a817901c906c600486ed00ce00cc2a8948d005a196c359861d266a0d9c307852d09e649a4472418d8afe089a0c4c189242e10dc90e41898a32110c90a416f8eee24f4537411b8dda019c01986dd0db64be40cb947f291a0bec2348841023600440a7815fa986200208dc6ed00ce00cc36e867d28fe52340e080090dda019c01986dd0cfa4d0c20786db05f6519c97c84691082067416b948d01ca17d4385891d03f607849488435251503966b48119066e0ce469240098dda019c019855128fe00b424e887f11ea0bec32486210c3a03949a186dd0db6249c004865681cb066c05c819d05f60b5c0cb948d02b60544237949f0556096407284170cfe20b2072c46d101610cc79093090bee046c072816f09c242f486090b502be41620b7d06920ca411c833815f81b60de2072c15f02de039427081fd24690396903920b01ca0de20b7d29909c248220afc1f102be13840f1926e82bf078c8fd411b823604e40f890f109c2452209cd04509c240c208dd11309c2439a08ac6391722029464840af815e116c22891d8815f4174227905a813310ac00b80190a55019e04c8349005a019c31385c70a3e398419e406780ce05bc33e849a80cf00b43248067015e19ec37b8367102d02be01680af0a3e183c10d94930aa202cc28e81c70b52168432480b926220d0c08a81c105c20d240ca80d106ba432486181fb219d02be01681c70b521924a49931106864cd4a5683670c1e14b40578115893e04540cf81550272272c04a4115893e045408d819f027225ea08dd50d10ee4d1208ac46b2aba067c1a481390c1502be0169335295a1924033949326220d0c244849d015d03f65c388e102e61bfc2a340af8b42103c1b3860f0a4e071c0e0834905560d9c1b18365051a1b6c35b958705ae02bc13a8189064d02be05c828b0e86063407e80af0396246c0bc815504fa04541e183b714d5045608a84ff14b10456a82810715a625a419d822f022903f605c80af0c721ddc6ce8d37130a2e3a057c0af21f644f40fd9126815f137c87890eb03f64392033c64b005b1bb4016803300ce026631081e680cf02bc376802d00660d0c03386e5292621dc1a486dd0db619f40af946703ee05f430685b50132007c1d485c70a36067c1e780fd0fb2092a04cc067005a1bb40198955015e524c1a488770db6519c0be85b500fe02ccabf80990a0502be376802d0066255403380af0692249a057c02d0dda00cc057867d02dd02be2f986ed005a00cc4aa8067015e194c0d8867302be02ec0ea86db068e0aac1d485c70a46077c08d8315061e26020efc81f1d01075635b881f10bd06c603386530dda00b401985cd0daa55ec0fb8637055502be376802d0066187426581f70f4100b60ea86430c3a188403382fb28fe18ac05786e3260a103c0ef802d02be06742a885870ada0344a46819b14fa06c2016c5b50aa2161c2b6846905f65234446802d0daa1b7405c8b8703960b5c0fb815102ae35a40ff884b0ee605160a28c1683ff1fac86f8203205d077e0ea81df0dea07fa0efc551083a5252057c1d503be07fc33f8673015e06ba0efc1d50c42019c17d846d08de04a4265800d0ce64be4416953a83ab46ac0af889900ce194ca3f82aa836302e42c080e9170e29b456e8a8315560e4c566414597d6301c0108bc680cf1904a4986ed028a00cca3f849d03ba072c2a8933506d24c440d8867d081e22640af87310c8a019c98293e10be615a4147863f29be139453e8282828b06c433e815f0c82524c988864528ee0514a3f849d03ba103c0e581d500cf29f403341d587924c120e5c3c1101d019e033837e828b06c433e86450c82524ca3b815f0e620d2443b849b0c1a26743e582d70166051417080b9223a445487481ef09be441440591188363190437691ab006605be1a486dc82bf19f439b410f970e004c6e98c1915be371c3998d69040e1d7c3b08ceb0ed61ec414c8fab0612016410e8d2e80272e1ca4681590e6635a40cb801310e2336c6638bdd152e043c14f947f18a5043e0ac8cdb061202dc3d882d70ec20f4c9688cec8027065ca4681590e6635a4147801305ae043c6928c072a22369a087d47f291a34bc08782991f41043e0cb81590e6635a419a810f0f621d84968815f14da2b8405b803f05ad057e3998d69066a043c3d8876125a21ebc3b583b9032e05640b781b1016e030c0af82d68363306ca448bc682bf1f9c37d412f8cfa46aa03bc41315ce1042033c4370886) (ReplayFast.packedGroup 6 0x433a130c25f227a082c89a425f843a08f4898424da26608f48a0424b833a0842117d579094e25ca108c0d7003e0a741b6414d820616ca084d05710b240fa048c7c50c6a0152032c19700c901d64ce860080cb0a840ca8116807712e401d85cb0342017407a84f10fc61f84999874f0e3a1d54203942d021202340489409025611fc16382d1117e0eec3ae405380a6423c10f92ac80a7083c117908c802b00548368053246e081491f405b829a09ba029c01520da014c104923e80a70054029923b00b647c403282612729019600a906d02ae46b4029923b00b647c413787e10eaa3e6417a899480b748fc00a906d042208143a19237248e50141ff923a80a7005402d906c802b0994029845f247648fc2f2801500ca0b143e64065802a092c1324053a47248fc0aa85192359005603284d9011e000c132825f2476117c03a923f2472490c28c85e100a646b487a801523e2217c9ca406584ca1184231923f247648e428c91ad04d6099491f84632472118491d85e50a3246b40a591f104de019412642c5a6b609ba135c4df029647c2132c2652476087491f4265a4d217ec91f922503de056c91b4261a866084212fc4df04bd07b63ee826a80b7087c130805b09be07b48f8405b80b609920f6c743244a07b40a89236855300b42174265a47e1794137824d8ef20932130c3ff248d097e0a791f084bb099412f826104ba482a12fd15b04be457a132d201241e09948ae42a7893a0bea136c20d04cf0674059420d832a067415482ff0332083431c80b9054e03441ae90c306ba034405c81cd288e45a41f390c5205a07b4864420d833a0aa417f8199051a15740d682c5077e030c13681e306da08340d98267060254ac3c7426d8aba0aa40d682c50186066417f8639051a03ac3a287470ed61d8439783e1060a09b4106836c860b0c344e081c885ff067428142f995de2a3430a8b1285db38447268615198105ae36e86db02d61942175c397072a2cea174c1271b1625b2172c71509150b669d8936085870a9402b822c857b187c24d42af82ae4ba20b5c6590c2505a60b5816901290ab60218076853f147446a9455085d0a6e71788711a050a5615080f2851f44ec26f90ee8513010c20880318a9e00c2143d25f0416495a0acc56902b251b2141d2a904164aba13fc21d254d09f6960820b258d09ee21985fe84eb10cc27c426f886613ba135c433093109a6219840484ab10cc201424d88661082125c433083501262288048847b113c024408381060122119c491009108be22b8048844f13fc024421f888a012210ec4430091086e2208048841f10f4024420b886e0122104c45b0091080e22a8048819f1374067415f8cde057a0ffc2a505c907f679b823c83ef0df41bd41138682044a0f8d2730ae9079e14a830483ab0d941ba41cb8a6a0952038c25900e1071eab388ca83830dac11941b18b1207320c6c0970d95062671687151c5505ee9bf811482b3153c39f84a32af217dc2679359001a51f2013c2d702b20162011c027004503960c4818d051a05ec144836f06c6530445e821d0a121abc07286410daa460c53e418f816a208a0c4c6af0db6054410e866d02f61abc36a856f0312161ca6088bd0e6605dc27b803f0f7a224c32285d9042106360bd887f03131abc0c588d482fb1124024417b8cd614240cf821d0a1200a20bcc5450a9a0bfa0bbc6a9118d033e90e84e125cd01ee2fd807b019d05960bd80b882bf0ba464d4153826237da0a2d4310ca104c638a8df5001237ca097c4a3283214da08dc0ff15f50456489846f0091044623e8ef8821f2c4c58a871515ad041e23685b5009103f60598099863e0214280406788f6449423c912880a305e4024c0510092365a028c19d02f901266e8805100ce012404c8197021d03962b5859880a301446ea40af8fb60d6c404409980a23754438804880a3014438a8dd280cf066c024c177035a0f6c014804900cd01460048dd0809301445c3817700920a7c2aa8e530ec237443d883091ad202641d9948f02c902660bb8049053e15545c38e530ec21ec41848d691ba2153436f8051014a1e0c161948f041a0592028c3db00a217a2024c04900cf09a4028c009022101261ed86ed00920ec41db83b3076a35a40c7816504de114a024cb871ba2054c0248d6907b615ec10740498aaa37441c2817707b60cd402482d70b82258c0b2813101a60f7422987af28761e6c34d88528093155446d84ab1ba20f6c336820e807f002446f402d8a3a3b32009c56905d50026028835100121bb40338033032e51fca46819b02b6055c05c801309b200fc072802d015e01240b7809901fa24ec08384bb1676045431c8b7903660a74444411594a20a6c3614107949a18e45ad40fd820e261ca824099822a10645758ad315120e4c52c4049809244d4228903e80930fac22d9038805b1bb403380330012004c01f80e505f600b426c947f033602e4028815702b6072c0244061835e46aa024c4ef0fd2200c02490db21c6437c2e180608093012489a84b91b95012627787e910060fac89c9039040628b43178647226d004e3768067006651fc0cd80b900a205440ab83510012065ca4682d701322e1c6b481cb002603940a2812721e243b428c90d08027019c3768033291a0144004819b0132004ca3f81cb0172056c2a886e32622)) (q (ReplayFast.packedGroup 6 0xb5402580b7091a00cc0d4916b0722144422c878105260efc03881450591021628984ed00eb08940ca8085016601d430086fd0aa6171c04c4085832a0212054c60b01f5028e0dd818c80eb0654014c11700ea073405982110052085405180bd02ce060c12d82c907ba1ec43b080a8817b073403a8009020602f41d583a70e2a0f52081c47105ca11d205ec0750146073401482c904b602cc1088969022d028e0e680b300520b241088075022e028c1d3847112d20cec1ac92f503ea002411b40a3822e07340598029042a0b2410883b7014600240c183dd0f621d8479b85ee81534b4424140a38e2a02a203ac0bd016e012c05186ed02e209b40e6801f00ea155c349822d0c7a194205ec17902e20cc205bc0a30dda05e402c80b302e2089c6148483029a08442bd82c90926073472d83d90eda02dc3b0848b1ca6007c19240a3817a00cc081929f034a028a081c033020602f41af840c817b00cc2bd80e30066040c28680b3039a0f441178643008e02f2117c653292608340514103806605e41ed80a302060b5a0bcc17922d600ca0bcc1cd0dda05e4072856f297a09b4349855702e208b605980d104220d748c34179a2d603941c68179059108960ca8191014505e60c384b50906236c0b34171832a073401480a30a8206540e68029014600cc16481710916135447383d482e306540e680b3042200a405180330e9a05e410a82c90a4a0f743d8876102e1064e2d792528323064c0e68191005106160cd81cd071904460c28111043a4b5a0a9c1531b39084e45984c70b3e19c400b9358840b12fc70f41fd8c224cda0f1d1fb20ce078c90441e783ce087410490ae83d315a4a1188ad085d079e85b821f25c907660ec90a3047a42da0ecc04904124b72088c18525b9019e23d811100cd07261c48387167506fe0e6854f028216141a085fd022a07340a0829e8147028c09d41b5809619420d2c26d008d067e0418740830b08f410592e4828b029417b40fd92ee532a077c283047a09fa00ac01f039a01d41a8911d222a081449a81fb206e447c00a4075801201d2071c04b093d037617080b9041a08440ca835d0f85027609d857b010b002413c407580960d44abb86530c0a05ac9748678809712740e6804b04da0374059801f00ea06641a8957701720b8488a9453223a07ec00a40758096127400f826d016601d4023809c80eb012c24e801f0166037413681cd03320b8405c80752242155c0df8573002901d624e81cd009609b406e9453049e0052025c49d01c61274281849d01ba012c08b848d05920734059808506660854053841f0eca1d843a587b101de0f7405f8185076a0ebc03a863d0e9a08b41c04075876e07242988213054a0d2403a404b893a02cc02580fd07fa029c18c40fd893a073406e80fd07ca0c2c28080090a16067c0a282b10e9a10020a2c0090a160ecc38a8969048e248c24b40fd893a02cc02580a70591012e24e81cd0166051402580bd867e02141fe404b893a0734059814503b20cec0a280b901ba4454323912d093a02cc0cf8645017a06940e6804b001203f2025c0a90096185420041a5839a02cc0ec80b90556445419d8116828b127406e848d028a0b240c2c117039a02cc0c2874b01de02fc1ae81b5034a1ec43b081fd0a0506961de81a4836b14949b7825a830b1d943da81fd07ca079c1584145893a03740e680b3091a084c152814501de1d1c3b082c910c607f405483fd050a17ba0a2c49d016607341528213017e15c44ce80a9022e03a638a809a81c713f405940dd893a084405940d98982547a032c24b00ca0a8414b8cdc80cb0a84032824b18160844125819b16f6084412580d9093a367414e8871014e35846d88c7b0776159ca3f8daf0e521d7c3b581851cb6048c16b8dad0ad205dc0ff40d981c6037414680d901d2051408340d981c6037403280d900de022c02181e9261e09940739193047a467206cc0e301ba019406c930f0369036607080d9227608748a041e981c2036412640e3845e0194108824b0336037411281e901c60b160248209226907a611282d103d2034416382c483d3508c43881e9051a0a0417f41e9a8620bcc2fb8301060a1c0c150954103d10c1685e823d21510c06852823d21710b46180830505a10c0610e820b06010c160718049043e44c2180d0a101c644d2162d051047a415a117c24b05fe0844032930f02b6092c06e8225051a0b14320822f060a39f40e1422fa61e489c88f8691045d0b16032930f051a0944913911f050208be1638108844b0c0417f86a1051a08941fc825103e2174ca2686412366187c007800d261211cc2c184c10b1e08bc16b842b060a0b1c162904709be414a182c8b706c608b2180c28d065e0bfc350825085031a44109828085ff0a8414e8c7a81bb08440cd806510b20372151c6d306a50376108819b013e03720dac1b5233a083c8cd41b5840608748cc41098212464411e919a8213082c10e919481bb0424108824b0336019405a82c701ba0a340da80b905460b44105821d21410b4684e823d21590b1e15088ec821308440cd8109016a0b1c024820923290b1ea0a859f26b20b1610f820923350426108819b00ca0a3408442a384260a8c05a83631e1d042605080b5058a414411e8108858b1f1c82b864b043a208c829426b827e560a132d0cb047a) (q (ReplayFast.packedGroup 6 0x1dc00a418d8b1e0052009c0130029061e17d80148307195400a41758e4200520b8c307002905b634f801482cf46ac00a41478652005209dc82d002904d6438801482531ce400a41258492005208bc469002904160ee801481f755e400a40e9a8fe0052071d3b1002903762b4801481af153c00a40cd8ad60052063c19d002903160cb80148167161c00a40a98b0a0052052c5830029026e2a88014810b082411e908a80fb0b8c00a4071802a153c4624069802a50dc087405180d24e8a014c06f0251007e2358050802b02cc09d80a900fa007c014820d00120054062823f06da06dca4793ab068e066404d82c904a6413a00ac029015201f41e3801f041a0bd4042807102da02949ee821106ce0054aab93a31e1d02a60ca8028810b007c1b6407d830a00a406e801f803e00a203ad4710ca500ce0258652805306b403e80d70052060c0ba807500661bb4082843b096a50ec14881670d3617b203ec1870053045c03e8033005203a203ec07505a500a6014850f00fa06b401980650a820e2c1ee87b10ec202140c882c91e6e140a042c00901ca01640328033071601f40d6854107ba1ebc3b5823f1cb6031203ec07d076a0ecc1d880850e9a523c223407d8a7e01d429840618cea132a02ac64f22e9014e3bf87288077064c09a8124804b014c01d80e3004a050439f95830c7651540c693e101f22252029c14111ae009401d80e300a6056c1ce84f70d8a05540b8819d22d60dc4156806100aa062446c40558282056c1ce802511ae09f46d6833b00f9014e02a803b0b0a06740c2802511ae050406380a902ae03348b584d901f64d642cf86c5028e52140878083081e014a07dc051204e54a48d58046819b0c6c78e40a98ad205040ae80cd085e0144296852f015103369f0887326b1031e02a834107ae4d64aa1805080ab06740cb818522d6009446b814100aa055ca8681b103a203440879543016a03fc132818911b90276162904280ab45ac012837111ae0fb40068411033a1364028842700c2043c0418053842e417c85383eb2175011e10b89648077050401d856903360b8c00982a90b0e1b14a2a81bf26b20034a868077022900ee04e916b004a0dc446b8141078a0d140ce803b094602cc136821107d24e744da93e11026146c268815500a500ee01d8345078a073405981a504da08442ab939d21264acc9f0821b256100ee1a2839d039a02cc0d2826d0422155c958820f2565009646b803b00ea011c1a083450049011e01d88d700aa02cc014820d039a011c3494055807601d446b814100aa4f8427b946d0d7a1b1428d80cd12d60e7c262405580760504063832d0d7a1b1402a946d0a3625ac46b80cd828251b428d84a3039a0c5c07d84ce80ab050419686c50d7a0ddc06388d7073a057408f84c9033e1b940e584ea8077235c0a08569007603349ef946d0d7a1b149f09359001a06340ae811f018e01540cfd4fd1001063625181570061033601d88d7028206341a093bd299e033427b81ab00a103363498551299e4ef42b493e1019a13d40a384a910ea4cd2066d359002e154437280cd06d211cc275418d807605040ae819b0f6e01449f0832d0d8a05e69ac950d05ce200201dc18d0282056c1ce84f70d8a1af4ac1819b0ad20a7c2c38155032e235c26c85fd02f206bca3f8695022202e42ec930f0076058c0b7403b84ca097c1438eb721be44d4759803b21e106360a0856902b60e7427b86bd2b0606740cd829f0b0e05540cb916b11ae1a4c15a8f910742058c0c48c0a82f30e9402a4171868205543f682ef06c6447c08540fb82aa0142013caef004e0024578402795de009c57982670625009e059873303362af452a8267159e0e240b880b310e22a6453783bf15de039407d802682d718140b54171832e02ca04cc7150131058e06180ab00362bfc0a9cad10e2a2bf4081c00915f5030e055801b0186040c5bd8ba5028b1c54098cba300122e82081c01b0156040c63d8ca50e2a32840048ca28207123400d80ab00fe054c2a595650eca1d2c17f80f281db04c46ce40c38c72323c0528b8e816f51fc004893e81570674071409995e2297c0558a8e80e30614164401b803621c4071401b80e2066c05b809905ae1594038804b0036123407683b50206030c6784103891a01c405b801b01320b5c0768103169a3cdc3af876b1cb6333c3998d0082070ed42b2804b091a030e0618299033d03b60bf8cdd11da36745bd8fab0a961db43e9876118f6081ca3f8dae8133006c05b817f00e2012c24680e5013233744768d9d16f6029c2a587d318f651fc6d782070ebe1d943b5874b0faa3fc407685150092121204ccdf31a02030c14c872b174101562a8896a803702dc5688a9b00e215ac04c862b0e1201549a8836315d2006ca3f869b02fe051452f802302062b220a2ca9b00e215ac04c862b00aa2afc1c580b715f603940f582d6803702dc5688a9b14ae006c543875315f9006e0388551266a184400d8a8682070e24441409980e202643998afa813301c452b80b702c62ba408180b90132077475f8a9b15a22afc5438753069a006c57e81fd155d040e54d807128fe0efc57e8ad1157e0e5c05e82d701f7159417440bd81ca2bea05bc19d00e102660558a8680e302cc10880b3035a0e34059848d059250e400f82d500e24c1c1b640718166) (ReplayFast.packedGroup 6 0xe62f581ce806f000401280d9000a508c0fd81e1251500d68d881e12379001606c8001004a508c9138155047a001401a91c103c246d201ac00101b205540128005032a056c06384b9006a515436d40359b6a0ce46c44005800208f40be80d9004a508c0aa8195029e056c96492851f763ef48e79213015201d425c84eb0db64b3c1818d8880030364037814f02b605540c280c509b20224230802f0002001401c91cd23a211e401a9155006e02e402882b301c2009a028c221239e170c23c8241235e24243df8807281e474c41391ba806f436406d8026806b4734028803521b1001600080d908c200bc0ad8155018a136495c8005231201440339125006b009c07382b31fd21922002c00102b6036495d8461005e4af42df81552396053c90880f509b20174137805b0fd20bd4401942304f6179c93f400181b211840178169029e05540c280c5018e136400280370002485c07a803525160bf4031805a806b13640aa814f01b211840178005006e031c062818502d2000490b80f500de04f417a8035232a017402d403588c2024c12b864c8003108c03784d904de1f8c3f0874f0eaa07ec01a9259243203d40f7928d027a22ac17a92df28120b3c25d8001021900d62df84d904de07ec3f488030fc21d5413d820103de165c2f0809524524814947927701ea3fa48bb857900ba0ce409580af00be00d48848241017102be0608ad0812b01bc26c813d05ea02542bc921b104e483204ac09522fe024c955409584ae15f48cb4037a3b2476c2df81ef04de46f43f4880304f608042f091c70afa4772002c0d908c200bc0b48089084601bc0aa814f030a031426c8039012a170c13787e3266607bc0fd80af000a09a49ba8921000622ac8df400589b209bc3f4880303de1f8c4028001000a00dc07d91a5237e016c17a813c81f7170c23c827b040216442f0861b044202e487190d5104e435a057c4d904de1f8c99985c323c6470c8db91a925fe04f445590e105ea47ac02884b722ae09a402e800500b5025626c814f01121184017803902aa47848f38479015e46d404a8908815f055426c814f01121184017803923c2479c07d91e908f2469c0b4806f0bb202ba07dc095085902be8f385c9084613642ef91c105fa018c13787e30fc24ccc3aa93f704a900e625c83eb007209d43f193330e9e09a42de85cf0b92487c057926a81b303640258464815f50b416081c4815b02bc10180ac815f02bc107817d25a902be05792d881b305540a1814f004a06040ca815b030a136407d809f02ca036410e913525164aec90b80350346018c07a82fd03c204b492b875705be1c74046810882cb082c25c823d243a4b1489e929105fa2b040538b6c81f7053c0aa8143004a060427b819502b606c43598b0902ca03ec94592bb242e0bf46b841b182ca036410e928b2576485c17e8d8081b3036496a4165841612e411e921d258a35f417e92908287050c105823d23bd050e8ec821d23a903ee10e80d9a56e07bc94440758a5a01d2057c20b25c502b610e823d25a50256994826e80eb0374a2a80ac805f03640638611030a03740c381b1029e00bc0598013033e14e42fb807501ca21dc25986dd0cce025401380af05d61bcc41980fb0e5a0b74340871502bd03ee52880bb8e2a2982057c28d14be2b645648a8f067202ba04ac1b102aa00bc11480d900ea1b740df8195030e053c06e8177294e06e415b85d10cce02cc009819f0bee12cc0b28539051a031c3088185017637d431c80950e8e1d841b08ba28177039417586f310621d2c04a80bb01ef0b740af8715047502ee5bc87151735025603f863901e603ac11980bf119a025203ac185030e031c0d88155005e08a406c81bf032a053c00981e505de067c2fb80dd0166148c29080bb01ee088c1d682ab04e601d205dc2ef161201d610b803a805f06c40aa81bf032a03640ee81cd0112072c0a781870026181401780bb0c5203ec3308b0900ea0e84a8c407580ea070a017c1b101b2072c2ea802f22d62c240e1402f8c4606140c380c7036205540df819501b207740a7801303ca175417783ad01ba02cc29081cd0396184401788f31232050c04a82190646070a0f2c5d12675077636e85d102d506562518194839b06c40a780dd057602ca0e5c1b1029e004c0d8814f0bee067a0dfc1b101ba010c2e981bb81c602ca0d8c11501b201f401684bd204e05740a081ab100103ee0a086bd002503660ad815103623cec08a85d3012e041c0dd818702ae0314063818501ba06fc1a09423039602e49c98629114e286c26586070c12036407d924f082e4c2414582ab0c09072e06e8223074212a40d782b909ea4d8c07d82f0837f056c0a881b11e7604542e980970376061c063818501ba0d4c07b8223017602e41d6860914360c4400941bb82b605440d88f3b02ae03140c280dd09b211b40948349069e12cca4f9423022a02e49169309037616dc13781ed0fc906ee2db85bb01b6037c0dbd03f2066079481a41b182b601f4a948114835f0374a9640b781ba130200ac0b7002906b699b8014835707a400a41a9855a00520d2d5830029067e15480148123024400a419d854e00520cdc2d9002906661358014806300c400a4197851200520cad3a70029064e14d801480f701ec00a415982b200520c8c973002900b6016801480ef)))) (q (q (ReplayFast.packedGroup 6 0x6140c7864a809f013c1468001000a027400282650c22007c9f08045030a031432586ef020a0a04011404f8c220a340028001003e01240228007004a02840c280c70152192c21f8823002e0fdc275893f00ae0194034404da862192a01fc0d7094613340ca8007000a009406e804d007e00043728263009214dc0a4855f046901360ca81a50296007a01fc195023e001c06b84a3099a2624002802501ba49a49ac8049002e04fc03c80732772008633884ea800f001400380d709f6128c0008021032a0b2c026801e80430014003803f0d42037401093590d66062c9ef403f8946003401882af082500860038001000a00940d281250332054412240078042061400480e5000a0094003848f0d42294c208840f2a521b74133800d0b3e002c40d8333069e018c06288c300a62c1452f8ac9156e013c16d8630800f0014000801f000e05441d14007800a000400f93e101ba06140bb80070db61b740ae86b302f1001e06280c7000a000400f80450042009c0c2800901ca00941a780070daa00fca53859f0bb2002c1799359016a024c146864b04a2041404a80991235024e00f93e1004e00f404982a5012a230c02787150c2a2a4204acad90c2a2a02049c1c715a2013c38a853d0b75001e1a780450152031406380050002007c9f080490042061401286b30da61a8c9ac8017016a024c2d0847309d60dcc1b5837d000e10fc145887d0bba29f401740938d664d64006801709ca4f8400480e501ba025c32d81c509d6537c03194c71186192c005828d009e014e3778964809f2c1452f8969156d0116000811480430014010800102a21b6c218874301f2007a010c001008a00840ae80dd000a13ec251946d009b04749f0807110010116010815d000a17f436d86dd003e55f495a880080430014012806502ae04a401780c5004100be002802f2a52191c01e4021800a002c0028157025200941a88065069e0ccc06e817701ca06140048083008a00849f0813d2b26007a022cdaf11862e8c1c483dd0f621d84022841f12d237fa010c0210de201340108db1009e028411d801301e21d143a3876b0ec245d44774013817e004c476404f80a62dea026c8c30e2a0f743da874b01e203cc05f853d0142057c009c1ff054a0a02002c0dd00960674002804d030a00bc062800102a23cec03e819f00261094027803308de05dc36993f30c92409c7f4808d92ca16ec2db80cb01b6037c377802303fe02e40db404f800a0544025819f018e01f400080c5009a0674027805d026a45ac06888ed0f7a012c08a90270b75013e0628c2f000a0134199818505420ed45d0838907ba22d46f9404d817a031c025800500fa061c0268349021d0136002815106660004062804b030e00bc0c280c7009a0d3c019846f005a19240099027051a06ac315869b0546018c027807480c72b4c56c859b1551013e461804f0176297a027c38907ba1ebc41b859515fd01360258187018e043a01ac0c700b90016000804b01ba041c08a800502ba0504273804d006a013c4568800809b012c08384e7022a061c06e85d70bb6102436e82ef042e22b44b2403581ba012c0dd40058096000408a8035005a001201ac1a70db900160a480dd09ea0004025811500fa013479d84170b42018c8b58035000a18fc13b804b005e194a002c04b000900d68b5802f030a00d42f140638002012c08a807d204e23cc09a8633100100860108062810b15342a58df48043031c010801d018a302a010c01d004201460628c2e8043007400480c5010900760c280c7003a05145bd401d818e03b4046818500a203a405c80c7046600242468dad033a152c07480090dca0f0c2b38f370ebe1d84650876b0f621e0c07e917922ea08141998d01024602fc0c1802d0042149c6a485ad074a00740e8952702264d9442f405182fe031c04683c30ace1c04246809301da08cc05380951b5e0e2479b875f0eca1d843b588370f121ec48ba80e100460f7419986dd0db64be434d81ff0e0a328c31586490c2200bc115823110be3c84a018050812b029c38a8207113633743b287690f1220d404a82a518f61854468894f0cce4bc469340958ca606d40ee802f0c560d2416b87731ac1024e380805c811b099c0a940858e2a30c2028c0510366352a03bc3e320e101d67858a7880c737dc1198afe80bf418411e90668093017c10480491fa9017e73c823d1cd9002e0f3800b07f60762005c063201e002c96e872301ba017c03b800f001a4d64257859f081e13040c640638412018c851406f8bae294c209800f001a1c8c25780b680cf17dca33805f26b2003403b40638d424f84065405f84261c7a02ec1891b59016e02d90b1043a42f202dc21f04124b9a028cc7b19461c54652403d810a4aa402490908073103c24784110b3e03240834037818e0b5a01ac3cd0266042c0904001800205540d4814f000200ac231819e8057010c037845f0115001601786488003053c0ad8155018a136406c8001004a508c00280352396484493f802b06065154961402b80c6489c92481a101ea01bc045803d224a00aca0487570eb61c743be808d23124054a18825900724afa01ac00501b201bc000808b007a00ac0129423244e05540a780c509b200d401b922923ea43e40d1806301ea0bf409687570eb61c743be808d22ce4054a18825924b6) (ReplayFast.packedGroup 6 0x34c64b876d0ed60ccc3b087af0c064b440808d3f0742162c6bb89ab0121004e0018135001a002c05386ff0ebe1dac7d58d0080231db43b080c71b5e031c0c280e90e49000e001800f818e36b2001c185006a03a405c8007001a002c01a80e9054206140e480c500260054008833307ba1ed43a58151001e012c0c1801b01e6000c147807b0e6900560c28014802300d407481850172001c00b814f00220034062804b051e006e617801d1c59005e00880070096041a009c3b5126d004601a800f000e012c0c1800100f6004412188008023001c0258115000e012c01a818300f6031c006800b01d20a842938185039200b4062800100fe021c0448155029e00a442f8651065a0aac46180b9127e004405f85ad0b4e2212008c0eb0e8a1d2c3b587b51cd230041ee400f81d2026c003804b29da229c0d691ff08dd003600080368017040c57e800b0e2a0034005800f15fe396c57d857b157d003e0628001029a001c02580c714f629240668135028e2994a908a73076625a453b8a6702ea210c7a0400d818a002c1c5876b0f5e003453d813514ca29dc4b6857b14d10036000814d14ae001c013800d15fe2bd40668146801b15943b6876109424b440068afb155e0d3c15f400d872e05842a4876110561e9c0b984770de5002e0638ad0800f0034003800b000205342468df3174202ac2a580a71b5a552c3b2874b01060a52006cafb00170004005800d0db61b74a33801f0d421edc0ae8743100100360058001001201641a8834f0692003c00f88150856519c0b68429288a00342cf81c5018a004c2708305010600440938f248027017c10481e280232aec56487151595003e1a4834f06a2002c000800900b21a84391800f0daa004c209859f0c5a04d40eb801080271b54350800d21fa004600885b900ed004610e84df043e0544833400f8e460a8c2eb8413018a0044067821d019e016c10484e120c5002e0ad86dd0016010ca3e400b800e00049bf80c5018e029497c86db029a027c9878109001e002c323811104c2005c1618c8b00262c8c53880a71841004e0048023003614f438a801315a1005e00482ab02de52f40618027012a058c03a400b800e00040a6937f018e0314007930f0212027c0a792f90dba1b6c077864b0ba2002c000800900b2088c15e81750bf201941409521004614f455f8715024e097454a400f813e4be436e86db0c8219142f880ef00160754128805701620104051934e8017058ca8e40078002002c0ad80070e460452005c0c70002002c0bd80ad0017002c00082d7001e1a840838043091e104c045844b0bae01ac0368b37007604641668aaf046634da007c001102a00ac40092ef22b2047ca22815c8017002c003802b000220542158429288a00342cf815d283e047c26180711239001e005810702aa001a005c00102f602b2003c02d032d001638a88ec800306140028025000e005c010800b018a01f40078a77017224fc082801b005e000401c400b8d42123c5298411081e54a4005800d0b3e059c17c888111a6206c4b24021800e0084007893f0079003e06b807d0946005c00286a1000e009406e81f7001e06440c681490b3e13cc9ef807326b2019c05a836910f9003e06e84a301ae07dc03e86a10f6e175c0189415001e21f41b4836b07de01bc09784e902b100f601080c700fa123406280070172041401780390dfa000409a801b023631245ed8b2b11163092000c017000a1edc2518007004a0374000803d00e605440e04001800a005c00086a101ba00fa01cc017000a1edc00084a30d42001c01280dd08ba00e401e803fa7be076c0a893e1100100f63db8031001e4d8c2d485f708e61304755821d1d6900e600b800704c60c5c3ac402f818e128c06b8005000e009406e8191031a513c0a485a30b3e192c9ef86c9026a0aaa010c017000a1a84003848f14a61c7c939952902ce0084017893f007a00e49278216807300bc9a98105007100f68218209228d00bea9492730d4207c42d293530c8a00e2010c017000a294ca948167081e167c208800d091e1a840038025004224fc440881b008d00860028017081e167c208800d26b200140128017081e001c4798a532a52059c2cf9273091e03740de81512a86085c8a6904307fe44fa00bc007000a009400b806515f5005e00280170002007c9f080450136031c074803f000e00bc01e86f7266a06b432294cf06c60d9c179828b0555005e00b8001003d005e00b803f000e01340c29523008a00140129359027e02d406380c5009e0a343498135035e006c5ed88f90d1d005e003803f009a548c0228005000202a400f8049007a4d643228017027e014c37381af0eb200843474053807e001c0268693030a001402295230002007c9ac80b5027e00f4322802f00160bcc9f080c5018e009406e8ec1021e13d4254868f0bb2020c2dd80ff06020c1406a870305d901360008005008a013401e800704da06143228049003e123401280c50152014c35181370bee13ac9ac8017016a11cc2d886c9026a006c53b80ff04ca2374595872b1849014e0b8805c809b0014000801f009201140038025009a002c0548053026e17dc2759359002e531a029c001000a0114026800b0c82031c003802502e2013e032810e809b0a340028001003e18440268611051a000400f8005009e)) (q (ReplayFast.packedGroup 4 0x1415281f900261922002c0d1000a16ea009d423017208ac9fa85bb0b6e037c06d81388023001c0018009018e061402580010dba1b6c97c85d702d60044236890302d2066c07180b30a5200540098c8b04e2210419182a528060eb200ad403269d004e001800700961b742eb80111206066c236814f00fe05ac36d866725f2003c06280c7001a002c000801301a2023c00281f302310016002853c80270a3400780070006002406280c7001a002c0c2804b00020a940fc86490c2208ac3688239079a0a2c05f80f700262cbc38a8b1e8027004c38a8ba480272e0c11d80548023000c00386dd0db60614000880b08be17dc218934502ba00640408800801f061400180091746003400580030012003c0538df4801f003c0638003001236ba007c011001a002c0018009000e012c00782a107120ed400080852a961d7c3b0876b0f62396c7d583bd07ba360c6818d4b06661a1c0e981df0db900460c28130801f031400180091861000e06280070096000c08b800f1862003c00380030096045c0c28ba30022003c00180070096045c380800d0016064c2b28ff10eda1d8479b8e0e802300342b2800f000e000c0258117026a031c0058ce700223fc2007c00f030a2e841c5800d00a215940038003019a051c09a800b002637f467b87931fe2) (q (ReplayFast.packedGroup 2 0xd3c236942322b200142d1859f0bae174c9fa808c800b003c003804b000600440ad846d082e001409d803300c206d2007c00300220d3c003815b0012012c0008f21081616ac25888de800b000c008834f22b2001c025815b08da0d24a118151001e002406280c7001a002c0c280010336105c09d82a30cea) (ReplayFast.packedGroup 1 0xe000c0258001000a11bc42f9494800b001c0018009018a0034005818500960004008815b0692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34192 : (runProg 6 (evenMask 217) (s34192,get4 s34192 0) p34192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h60 h64 h72 h76 h80 h102 h103 h108 h116 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,Z6612,(R u1 Z3 1)⟩,⟨(R u20 Z1007 20),(R (R Z4630 u39 39) u103 103),Z7320,(R u20 Z1007 20)⟩,⟨Z1734,(R Z5255 u60 60),Z1734,Z1734⟩,⟨(R u49 Z2682 49),(R Z5801 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z154,(R Z4044 u72 72),Z6810,Z154⟩,⟨Z1195,(R Z4802 u72 72),Z7579,Z1195⟩,⟨Z1943,(R Z5461 u60 60),Z1943,Z1943⟩,⟨Z2985,Z6014,Z2985,Z2985⟩⟩,⟨⟨Z459,(R (R Z4340 u39 39) u103 103),Z6954,Z459⟩,⟨Z1374,(R Z4884 u72 72),Z1374,Z1374⟩,⟨(R u44 Z2247 44),(R (R (R Z5563 u39 39) u60 60) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3211,Z6190,Z3211,Z3211⟩⟩,⟨⟨Z741,Z4496,Z7110,Z741⟩,⟨(R u93 Z1499 93),Z5146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3525,(R Z6428 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,Z6678,(R u65 Z29 65)⟩,⟨Z1095,Z4666,(R Z7386 u116 116),Z1095⟩,⟨Z1789,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1789,Z1789⟩,⟨(R u120 Z2771 120),(R (R Z5826 u39 39) u103 103),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,(R (R Z4158 u39 39) u103 103),(R Z6842 u116 116),Z247⟩,⟨(R u20 Z1218 20),(R (R Z4823 u60 60) u72 72),(R Z7637 u116 116),(R u20 Z1218 20)⟩,⟨(R u45 Z2084 45),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3022 u60 60),Z6056,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z510,Z4370,Z6979,Z510⟩,⟨Z1402,(R Z5064 u102 102),Z1402,Z1402⟩,⟨(R u109 Z2316 109),Z5593,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z6242,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4528,Z7165,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R (R Z5169 u39 39) u60 60) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z5722 u60 60) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3582,Z6474,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3978 u72 72),Z6726,(R u65 Z64 65)⟩,⟨Z1133,(R Z4728 u60 60),Z7507,Z1133⟩,⟨Z1825,Z5302,Z1825,Z1825⟩,⟨(R u120 Z2869 120),(R Z5860 u60 60),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z302,Z4211,Z6879,Z302⟩,⟨Z1307,(R Z4842 u72 72),Z7694,Z1307⟩,⟨Z2170,(R Z5507 u60 60),Z2170,Z2170⟩,⟨Z3043,Z6090,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z548 76),Z4416,(R Z7010 u116 116),(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),Z5097,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2333 45),(R Z5623 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3384,Z6282,Z3384,Z3384⟩⟩,⟨⟨(R Z931 u84 84),(R Z4553 u102 102),(R Z7221 u116 116),(R Z931 u84 84)⟩,⟨(R u29 Z1568 29),Z5209,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z5746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,Z6516,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),Z6769,(R u1 Z101 1)⟩,⟨Z1158,(R Z4767 u72 72),Z7537,Z1158⟩,⟨Z1851,Z5429,Z1851,Z1851⟩,⟨(R u113 Z2934 113),Z5978,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z363,Z4248,Z6912,Z363⟩,⟨Z1347,(R Z4861 u72 72),Z7761,Z1347⟩,⟨(R u44 Z2199 44),Z5536,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6132,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4450,Z7082,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5121,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R Z6380 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z991 20),(R Z4596 u102 102),(R Z7266 u116 116),(R u20 Z991 20)⟩,⟨(R u80 Z1640 80),Z5229,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2576 49),(R Z5776 u60 60),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3725,Z6558,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,Z6622,(R u1 Z9 1)⟩,⟨(R u20 Z1012 20),(R (R (R Z4639 u39 39) u60 60) u103 103),(R Z7326 u116 116),(R u20 Z1012 20)⟩,⟨Z1752,(R Z5259 u102 102),Z1752,Z1752⟩,⟨(R u113 Z2714 113),(R (R Z5808 u60 60) u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4122,Z6818,(R u76 Z182 76)⟩,⟨Z1199,(R Z4806 u72 72),Z7588,Z1199⟩,⟨Z1949,(R (R Z5465 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2989,Z6022,Z2989,Z2989⟩⟩,⟨⟨(R Z481 u12 12),Z4345,Z6961,(R Z481 u12 12)⟩,⟨Z1383,(R (R Z4891 u60 60) u72 72),Z1383,Z1383⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z5569 u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R Z3258 u128 128),Z6200,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4510,Z7118,(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5150,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R Z5690 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,Z6438,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z6692,(R u65 Z34 65)⟩,⟨Z1111,Z4686,Z7491,Z1111⟩,⟨(R Z1812 u103 103),(R (R Z5285 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2785 u102 102),(R (R Z5831 u39 39) u103 103),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z263,Z4170,Z6846,Z263⟩,⟨(R u120 Z1242 120),(R Z4827 u72 72),(R Z7646 u116 116),(R u120 Z1242 120)⟩,⟨(R u109 Z2121 109),Z5489,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3028,Z6064,Z3028,Z3028⟩⟩,⟨⟨(R Z533 u12 12),(R Z4388 u102 102),Z6984,(R Z533 u12 12)⟩,⟨Z1408,Z5068,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z6250,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4533,Z7183,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5175 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,Z6484,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u72 72),Z6734,(R u65 Z68 65)⟩,⟨Z1138,(R Z4751 u72 72),Z7512,Z1138⟩,⟨(R u44 Z1829 44),(R Z5310 u60 60),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z5867 u60 60),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4224 u39 39) u103 103),Z6890,(R Z323 u39 39)⟩,⟨Z1316,(R Z4847 u72 72),(R Z7706 u116 116),Z1316⟩,⟨Z2181,(R (R Z5513 u39 39) u103 103),Z2181,Z2181⟩,⟨Z3047,Z6102,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4422,(R Z7025 u116 116),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1449 76),Z5104,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2337 45),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3394,Z6350,Z3394,Z3394⟩⟩,⟨⟨Z936,(R (R Z4560 u39 39) u103 103),Z7229,Z936⟩,⟨(R u93 Z1582 93),(R Z5213 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R Z5754 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z6528,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4019 u39 39) u72 72) u103 103),Z6775,(R u65 Z115 65)⟩,⟨Z1170,(R Z4772 u72 72),Z7544,Z1170⟩,⟨(R Z1867 u116 116),Z5436,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2965,Z5986,Z2965,Z2965⟩⟩,⟨⟨Z372,Z4314,Z6920,Z372⟩,⟨Z1354,(R (R (R (R Z4868 u39 39) u72 72) u102 102) u103 103),Z7789,Z1354⟩,⟨Z2231,Z5541,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6148 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4462,Z7086,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5129 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z6394,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4610 u60 60) u102 102),(R Z7280 u116 116),(R u20 Z995 20)⟩,⟨(R Z1654 u128 128),Z5236,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2587 49),(R Z5786 u60 60),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3730,Z6570,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R Z6658 u116 116),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z4644 u39 39) u103 103),Z7343,Z1065⟩,⟨(R Z1760 u102 102),(R Z5265 u60 60),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2734,(R (R Z5815 u60 60) u102 102),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z4138,(R Z6823 u116 116),(R u1 Z206 1)⟩,⟨Z1203,(R Z4812 u72 72),(R Z7599 u116 116),Z1203⟩,⟨Z2043,(R Z5474 u102 102),Z2043,Z2043⟩,⟨Z2994,Z6032,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z486 76),(R Z4358 u60 60),Z6966,(R u76 Z486 76)⟩,⟨Z1390,(R Z4897 u72 72),Z1390,Z1390⟩,⟨(R u45 Z2300 45),Z5575,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,(R Z6212 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z806 80),(R Z4518 u102 102),Z7128,(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),(R Z5158 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),Z5701,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,Z6454,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z6715,(R u1 Z38 1)⟩,⟨Z1118,Z4691,Z7496,Z1118⟩,⟨(R Z1817 u103 103),(R (R Z5290 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z5840 u60 60),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z290,Z4184,Z6854,Z290⟩,⟨(R u29 Z1260 29),(R Z4831 u72 72),Z7657,(R u29 Z1260 29)⟩,⟨(R u44 Z2138 44),Z5494,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3032,Z6072,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z539 76),Z4394,Z6992,(R u76 Z539 76)⟩,⟨Z1412,Z5088,Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5611,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6260,Z3351,Z3351⟩⟩,⟨⟨Z883,(R Z4543 u60 60),Z7205,Z883⟩,⟨(R u29 Z1554 29),(R Z5180 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z6496,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,(R Z3998 u72 72),Z6738,Z87⟩,⟨Z1144,(R Z4757 u72 72),Z7517,Z1144⟩,⟨(R u44 Z1833 44),Z5420,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z5956,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4229,Z6901,(R (R Z350 u72 72) u103 103)⟩,⟨Z1324,(R (R (R Z4851 u39 39) u72 72) u103 103),Z7725,Z1324⟩,⟨(R Z2185 u108 108),Z5526,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z6115,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4434 u102 102),Z7040,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1458 76),Z5109,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2358 109),(R Z5635 u60 60),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,Z6357,Z3417,Z3417⟩⟩,⟨⟨Z979,(R Z4578 u60 60),Z7243,Z979⟩,⟨(R u93 Z1592 93),Z5217,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z5765 u39 39) u60 60) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,Z6538,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u72 72),Z6797,(R u65 Z125 65)⟩,⟨Z1175,(R (R (R Z4776 u39 39) u72 72) u103 103),Z7558,Z1175⟩,⟨(R u109 Z1917 109),Z5441,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2972 u60 60),Z5994,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4326,(R Z6926 u116 116),(R Z378 u16 16)⟩,⟨Z1358,(R (R Z4874 u72 72) u102 102),Z7846,Z1358⟩,⟨(R Z2236 u108 108),(R (R (R Z5551 u39 39) u102 102) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3173 64),Z6160,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4468,Z7093,(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5135 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z6406,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z999 20),(R Z4619 u102 102),Z7308,(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3738,Z6582,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z6666 u116 116),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4649,Z7357,(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5269 u39 39) u103 103),Z1765,Z1765⟩,⟨(R Z2756 u56 56),(R (R Z5821 u39 39) u103 103),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4150,Z6831,(R u65 Z227 65)⟩,⟨Z1209,(R (R Z4817 u72 72) u102 102),(R Z7621 u116 116),Z1209⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5479 u102 102),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2998,Z6046,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z498 76),Z4364,Z6973,(R u76 Z498 76)⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z5580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3280 64),Z6222,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4523 u39 39) u103 103),Z7137,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5163 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z5710,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3569,Z6462,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z6721,(R u1 Z44 1)⟩,⟨Z1124,Z4708,Z7502,Z1124⟩,⟨Z1821,(R Z5295 u60 60),Z1821,Z1821⟩,⟨(R u120 Z2818 120),(R Z5851 u60 60),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4198,(R Z6870 u116 116),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),(R Z4837 u72 72),Z7689,(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),(R Z5500 u60 60),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3037,(R Z6080 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z544 76),Z4404,Z6997,(R u76 Z544 76)⟩,⟨(R u20 Z1418 20),(R Z5093 u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2329,(R Z5618 u102 102),Z2329,Z2329⟩,⟨Z3357,(R Z6272 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z926,Z4548,Z7215,Z926⟩,⟨(R u29 Z1564 29),Z5186,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z5740 u60 60),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,Z6504,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u72 72),Z6746,(R u1 Z91 1)⟩,⟨Z1148,(R Z4761 u72 72),Z7526,Z1148⟩,⟨Z1837,Z5424,Z1837,Z1837⟩,⟨(R u113 Z2921 113),Z5964,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,(R Z4242 u60 60),Z6906,Z356⟩,⟨Z1332,(R Z4857 u72 72),(R Z7742 u116 116),Z1332⟩,⟨Z2189,Z5531,Z2189,Z2189⟩,⟨(R (R Z3102 u108 108) u116 116),Z6122,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4440 u39 39) u103 103),Z7054,(R u76 Z605 76)⟩,⟨(R u29 Z1473 29),Z5114,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u102 102),Z5646,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3427,Z6362,Z3427,Z3427⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4591 u39 39) u102 102) u103 103),(R Z7251 u116 116),(R Z985 u84 84)⟩,⟨Z1604,Z5223,Z1604,Z1604⟩,⟨(R u113 Z2557 113),Z5769,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3689,Z6550,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u72 72),Z6803,(R u65 Z129 65)⟩,⟨Z1184,(R Z4782 u72 72),(R Z7572 u116 116),Z1184⟩,⟨Z1936,(R Z5455 u102 102),Z1936,Z1936⟩,⟨Z2978,(R Z6006 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z4334 u102 102),Z6949,(R u65 Z440 65)⟩,⟨Z1363,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1363,Z1363⟩,⟨(R Z2240 u108 108),(R Z5557 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3206 u128 128),Z6182,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4483 u39 39) u103 103),Z7099,(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R Z5139 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2440 44),(R Z5678 u102 102),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3498,Z6416,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4624 u39 39) u103 103),Z7312,(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5250 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),(R Z5796 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3767,Z6596,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z6616,(R u1 Z4 1)⟩,⟨(R u20 Z1008 20),(R (R Z4631 u39 39) u103 103),Z7321,(R u20 Z1008 20)⟩,⟨Z1735,Z5256,Z1735,Z1735⟩,⟨(R u49 Z2694 49),(R Z5802 u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u20 Z160 20),(R Z4046 u72 72),(R Z6812 u116 116),(R u20 Z160 20)⟩,⟨Z1196,(R Z4803 u72 72),Z7580,Z1196⟩,⟨Z1945,Z5462,Z1945,Z1945⟩,⟨Z2986,Z6016,Z2986,Z2986⟩⟩,⟨⟨Z465,Z4342,Z6956,Z465⟩,⟨Z1380,(R (R Z4886 u60 60) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2253 44),(R (R Z5564 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u64 Z3216 64),Z6192,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4502 u60 60),(R Z7112 u116 116),(R Z745 u16 16)⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨(R u80 Z2470 80),(R (R Z5685 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3527,Z6430,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,Z6680,(R u65 Z30 65)⟩,⟨Z1096,Z4670,Z7390,Z1096⟩,⟨Z1799,(R Z5280 u102 102),Z1799,Z1799⟩,⟨(R u120 Z2773 120),(R (R Z5827 u39 39) u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z255,(R (R Z4159 u39 39) u103 103),Z6843,Z255⟩,⟨Z1229,(R Z4824 u72 72),Z7638,Z1229⟩,⟨(R u109 Z2110 109),(R (R Z5486 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3023 u60 60),Z6058,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,Z4374,Z6980,Z512⟩,⟨Z1404,(R (R Z5065 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z5595 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,Z6244,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,Z7176,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z5723 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,Z6476,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3979 u72 72),Z6728,(R u65 Z65 65)⟩,⟨Z1134,Z4730,Z7508,Z1134⟩,⟨(R u44 Z1826 44),(R Z5304 u60 60),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2870 120),(R Z5861 u60 60),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z308,(R Z4218 u102 102),Z6887,Z308⟩,⟨Z1309,(R Z4843 u72 72),Z7695,Z1309⟩,⟨Z2171,Z5508,Z2171,Z2171⟩,⟨Z3044,Z6092,Z3044,Z3044⟩⟩,⟨⟨Z554,Z4418,Z7011,Z554⟩,⟨Z1443,(R Z5099 u60 60),Z1443,Z1443⟩,⟨(R u45 Z2334 45),(R (R Z5625 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z6284,Z3385,Z3385⟩⟩,⟨⟨(R Z932 u84 84),(R Z4556 u102 102),Z7222,(R Z932 u84 84)⟩,⟨(R u29 Z1569 29),Z5210,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z5750 u60 60),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,Z6518,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4014 u72 72) u102 102),Z6770,(R u1 Z102 1)⟩,⟨Z1160,(R Z4769 u72 72),(R Z7540 u116 116),Z1160⟩,⟨Z1857,Z5430,Z1857,Z1857⟩,⟨(R u113 Z2939 113),Z5980,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z365,Z4250,Z6913,Z365⟩,⟨Z1348,(R Z4862 u72 72),(R Z7770 u116 116),Z1348⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6136,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4452,Z7083,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5122,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z5656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z6382,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z992 20),(R Z4598 u102 102),Z7267,(R u20 Z992 20)⟩,⟨(R u80 Z1644 80),Z5230,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2577 49),(R Z5780 u60 60),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3726,Z6560,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,Z6624,(R u1 Z18 1)⟩,⟨Z1042,(R (R (R Z4640 u39 39) u60 60) u103 103),Z7328,Z1042⟩,⟨Z1753,(R (R Z5260 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2719 113),(R Z5809 u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4130,Z6819,(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R Z4808 u72 72),(R Z7591 u116 116),Z1200⟩,⟨Z1950,Z5466,Z1950,Z1950⟩,⟨Z2990,Z6024,Z2990,Z2990⟩⟩,⟨⟨(R Z482 u12 12),Z4346,Z6962,(R Z482 u12 12)⟩,⟨Z1386,(R Z4893 u72 72),Z1386,Z1386⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5571,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R Z3259 u128 128),Z6202,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4511,Z7120,(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),Z5152,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z5693,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3533,Z6440,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z6696,Z35⟩,⟨Z1114,Z4687,Z7492,Z1114⟩,⟨(R Z1813 u103 103),(R (R Z5286 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2787,(R (R (R Z5835 u39 39) u60 60) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z267,Z4172,Z6848,Z267⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4828 u72 72),Z7648,(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),(R Z5491 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3029,Z6066,Z3029,Z3029⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4390 u39 39) u103 103),(R Z6986 u116 116),(R Z534 u12 12)⟩,⟨Z1409,(R Z5070 u60 60),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R Z5605 u60 60),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,Z6252,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,Z7202,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5176,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,Z6486,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u72 72),Z6735,(R u65 Z69 65)⟩,⟨Z1140,(R Z4754 u72 72),Z7513,Z1140⟩,⟨Z1830,(R Z5311 u60 60),Z1830,Z1830⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z5868,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4226,Z6891,(R Z347 u72 72)⟩,⟨Z1321,(R Z4848 u72 72),Z7707,Z1321⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨Z3048,Z6108,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z593 76),Z4426,Z7029,(R u76 Z593 76)⟩,⟨(R u76 Z1451 76),(R Z5106 u102 102),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2338 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,Z6352,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z941 20),Z4565,Z7238,(R u20 Z941 20)⟩,⟨(R u93 Z1583 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),(R (R Z5761 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,Z6534,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4020 u39 39) u72 72) u103 103),Z6793,(R u65 Z116 65)⟩,⟨Z1171,(R Z4773 u72 72),(R Z7552 u116 116),Z1171⟩,⟨(R (R Z1868 u108 108) u116 116),Z5437,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2967 u60 60),Z5988,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4316,Z6921,(R Z374 u16 16)⟩,⟨Z1355,(R (R Z4869 u72 72) u102 102),Z7810,Z1355⟩,⟨Z2232,(R (R Z5543 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6150,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4464,Z7087,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z5666,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,Z6402,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z996 20),(R Z4614 u102 102),Z7284,(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5237,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z5787 u60 60),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3732,Z6572,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z6660 u116 116),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z4646 u39 39) u103 103),(R Z7347 u116 116),(R u93 Z1070 93)⟩,⟨(R Z1761 u102 102),Z5266,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2753,(R Z5816 u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z207 1),Z4142,Z6826,(R u1 Z207 1)⟩,⟨Z1204,(R Z4814 u72 72),(R Z7606 u116 116),Z1204⟩,⟨Z2045,(R Z5475 u102 102),Z2045,Z2045⟩,⟨Z2995,Z6034,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),(R Z4360 u60 60),Z6969,(R u76 Z488 76)⟩,⟨Z1391,(R (R Z4901 u60 60) u72 72),Z1391,Z1391⟩,⟨(R u45 Z2302 45),Z5576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3267 64),Z6214,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4519 u102 102),Z7129,(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R Z5159 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R Z5705 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,Z6456,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z6717,(R u1 Z39 1)⟩,⟨Z1119,Z4702,Z7498,Z1119⟩,⟨Z1818,(R (R Z5291 u39 39) u103 103),Z1818,Z1818⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5844 u60 60),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4186,(R Z6857 u116 116),(R Z294 u72 72)⟩,⟨(R u29 Z1261 29),(R Z4833 u72 72),Z7664,(R u29 Z1261 29)⟩,⟨(R u44 Z2140 44),(R Z5496 u60 60),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3033,(R Z6077 u116 116),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z541 76),Z4396,Z6993,(R u76 Z541 76)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z5612,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6262,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z894 20),(R Z4544 u60 60),Z7207,(R u20 Z894 20)⟩,⟨(R u29 Z1555 29),Z5182,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,Z6498,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R Z3999 u72 72),Z6739,Z88⟩,⟨Z1145,(R Z4758 u72 72),Z7519,Z1145⟩,⟨Z1834,Z5421,Z1834,Z1834⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z5958,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4231,Z6903,(R (R Z351 u72 72) u103 103)⟩,⟨Z1328,(R Z4852 u72 72),Z7733,Z1328⟩,⟨(R Z2186 u108 108),Z5527,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3082,Z6116,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z599 76),(R Z4435 u102 102),Z7041,(R u76 Z599 76)⟩,⟨(R Z1461 u84 84),Z5110,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2361 109),(R Z5640 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3418,Z6358,Z3418,Z3418⟩⟩,⟨⟨Z980,Z4588,Z7244,Z980⟩,⟨(R u93 Z1593 93),(R Z5219 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,Z6540,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u72 72),Z6798,(R u65 Z126 65)⟩,⟨Z1179,(R Z4777 u72 72),Z7559,Z1179⟩,⟨(R (R Z1920 u102 102) u103 103),Z5443,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2973,Z5996,Z2973,Z2973⟩⟩,⟨⟨(R Z379 u16 16),Z4327,Z6946,(R Z379 u16 16)⟩,⟨Z1359,(R (R Z4875 u72 72) u102 102),Z1359,Z1359⟩,⟨(R Z2237 u108 108),(R Z5552 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3183,Z6170,Z3183,Z3183⟩⟩,⟨⟨(R Z695 u16 16),Z4470,Z7095,(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z5136,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R Z5674 u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,Z6408,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4620 u102 102),Z7309,(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5244 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z5793 u39 39) u60 60) u102 102) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3741,Z6584,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R Z6668 u116 116),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z4652,Z7358,(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),Z5270,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2757 u56 56),(R (R Z5822 u39 39) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4154 u102 102),(R Z6833 u116 116),(R u65 Z232 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z4818 u39 39) u72 72) u103 103),Z7625,(R u20 Z1212 20)⟩,⟨(R Z2056 u56 56),(R Z5480 u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2999,Z6050,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z499 76),Z4366,Z6974,(R u76 Z499 76)⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R Z5584 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6224,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4524 u39 39) u103 103),(R Z7139 u116 116),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5164 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z5712,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3572,Z6464,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,Z6722,(R u1 Z45 1)⟩,⟨Z1127,(R Z4722 u60 60),Z7503,Z1127⟩,⟨Z1822,Z5296,Z1822,Z1822⟩,⟨(R u120 Z2820 120),(R Z5854 u60 60),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4202,(R Z6871 u116 116),(R Z298 u102 102)⟩,⟨(R u93 Z1292 93),(R Z4838 u72 72),(R Z7691 u116 116),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),Z5501,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3038,Z6082,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z545 76),(R Z4410 u60 60),Z7001,(R u76 Z545 76)⟩,⟨(R u20 Z1424 20),(R (R Z5094 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2330 45),(R Z5619 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z6274,Z3359,Z3359⟩⟩,⟨⟨Z927,Z4550,Z7216,Z927⟩,⟨(R u29 Z1565 29),(R Z5190 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z5742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z6510 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u72 72),Z6754,(R u1 Z92 1)⟩,⟨Z1149,(R Z4763 u72 72),Z7527,Z1149⟩,⟨(R u44 Z1838 44),Z5425,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2927 113),Z5966,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R Z4243 u60 60),Z6907,Z357⟩,⟨Z1335,(R Z4858 u72 72),Z7745,Z1335⟩,⟨(R u44 Z2193 44),Z5532,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z6126,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4443,Z7055,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1474 29),(R Z5118 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z5650 u60 60),Z2382,Z2382⟩,⟨Z3428,Z6366,Z3428,Z3428⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4592 u39 39) u102 102) u103 103),Z7252,(R Z986 u84 84)⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z5771 u60 60),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3690,Z6552,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4038 u60 60) u72 72),Z6806,(R u65 Z130 65)⟩,⟨Z1186,(R Z4783 u72 72),Z7575,Z1186⟩,⟨Z1937,(R (R Z5456 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2979,(R Z6008 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R Z4336 u102 102),Z6950,(R u65 Z441 65)⟩,⟨Z1366,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),Z1366,Z1366⟩,⟨Z2241,(R Z5558 u102 102),Z2241,Z2241⟩,⟨(R Z3207 u128 128),Z6184,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4484 u39 39) u103 103),(R Z7101 u116 116),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R Z5679 u102 102),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3503,Z6418,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4626 u39 39) u103 103),(R Z7314 u116 116),(R u20 Z1004 20)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z5797 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3773,(R Z6606 u116 116),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,Z6618,(R u1 Z5 1)⟩,⟨(R u20 Z1009 20),(R (R Z4632 u39 39) u103 103),Z7322,(R u20 Z1009 20)⟩,⟨Z1736,Z5257,Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4047 u72 72),Z6813,(R Z163 u12 12)⟩,⟨Z1197,(R (R Z4804 u72 72) u102 102),(R Z7582 u116 116),Z1197⟩,⟨Z1946,Z5463,Z1946,Z1946⟩,⟨Z2987,Z6018,Z2987,Z2987⟩⟩,⟨⟨Z466,Z4343,Z6959,Z466⟩,⟨Z1381,(R Z4887 u72 72),Z1381,Z1381⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5565 u39 39) u103 103),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3237,Z6194,Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),(R Z4503 u60 60),Z7113,(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5148 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),(R (R Z5686 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3528,Z6432,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z6682,(R u65 Z31 65)⟩,⟨Z1107,Z4671,Z7489,Z1107⟩,⟨Z1800,(R (R Z5282 u60 60) u102 102),Z1800,Z1800⟩,⟨(R u120 Z2775 120),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z261,Z4162,Z6844,Z261⟩,⟨(R u120 Z1231 120),(R Z4825 u72 72),Z7640,(R u120 Z1231 120)⟩,⟨(R u109 Z2115 109),(R (R Z5487 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3024 u60 60),Z6060,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z524,Z4378,Z6982,Z524⟩,⟨Z1406,Z5066,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5598,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z6246,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,Z7180,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z5724 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,Z6478,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u72 72),Z6729,(R u65 Z66 65)⟩,⟨Z1135,Z4731,Z7509,Z1135⟩,⟨(R u44 Z1827 44),Z5305,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2876 120),Z5862,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z314,(R (R Z4222 u39 39) u103 103),Z6888,Z314⟩,⟨Z1310,(R Z4844 u72 72),(R Z7699 u116 116),Z1310⟩,⟨Z2179,Z5510,Z2179,Z2179⟩,⟨Z3045,Z6094,Z3045,Z3045⟩⟩,⟨⟨Z557,Z4419,(R Z7022 u116 116),Z557⟩,⟨(R u76 Z1445 76),Z5100,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2335 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3392,Z6286,Z3392,Z3392⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4558 u39 39) u103 103),Z7227,(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),Z5211,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z5751 u60 60),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,Z6520,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4016 u72 72) u102 102),Z6771,(R u1 Z103 1)⟩,⟨Z1167,(R Z4770 u72 72),Z7541,Z1167⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5434 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2942,Z5982,Z2942,Z2942⟩⟩,⟨⟨Z366,Z4251,Z6918,Z366⟩,⟨Z1351,(R Z4863 u72 72),(R Z7782 u116 116),Z1351⟩,⟨Z2229,(R Z5539 u60 60),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6138,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4458 u60 60),Z7084,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5124 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z5658,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z6386,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z993 20),(R Z4602 u102 102),Z7269,(R u20 Z993 20)⟩,⟨(R u80 Z1646 80),Z5233,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2578 49),Z5781,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3727,Z6562,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z6654 u116 116),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z4642 u39 39) u103 103),Z7333,(R u29 Z1044 29)⟩,⟨Z1754,Z5261,Z1754,Z1754⟩,⟨(R u113 Z2720 113),(R Z5810 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4132,Z6820,(R u1 Z195 1)⟩,⟨Z1201,(R (R Z4810 u60 60) u72 72),Z7592,Z1201⟩,⟨Z2030,Z5468,Z2030,Z2030⟩,⟨Z2991,Z6030,Z2991,Z2991⟩⟩,⟨⟨(R Z483 u12 12),Z4350,Z6963,(R Z483 u12 12)⟩,⟨Z1388,(R (R Z4895 u60 60) u72 72),Z1388,Z1388⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z5572,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R Z3260 u128 128),Z6204,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,Z4515,(R Z7122 u116 116),Z776⟩,⟨(R u29 Z1505 29),Z5156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z5699 u60 60),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,Z6450,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z6713,(R u1 Z36 1)⟩,⟨Z1116,Z4689,Z7493,Z1116⟩,⟨(R Z1814 u103 103),(R (R Z5287 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2802,(R (R (R Z5836 u39 39) u60 60) u103 103),Z2802,Z2802⟩⟩,⟨⟨Z270,(R Z4178 u60 60),(R Z6850 u116 116),Z270⟩,⟨Z1254,(R (R Z4829 u72 72) u102 102),Z7652,Z1254⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨Z3030,Z6068,Z3030,Z3030⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4391 u39 39) u103 103),Z6987,(R Z536 u12 12)⟩,⟨Z1410,Z5071,Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z5608 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z6254,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4535,Z7203,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z5177,Z1552,Z1552⟩,⟨(R u113 Z2513 113),(R (R (R Z5729 u39 39) u60 60) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z6488,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u72 72),Z6736,(R u65 Z70 65)⟩,⟨Z1142,(R Z4755 u72 72),Z7514,Z1142⟩,⟨Z1831,Z5312,Z1831,Z1831⟩,⟨(R u120 (R Z2889 u116 116) 120),(R Z5872 u60 60),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4227,Z6893,(R (R Z348 u72 72) u103 103)⟩,⟨Z1322,(R Z4849 u72 72),(R Z7720 u116 116),Z1322⟩,⟨(R Z2183 u108 108),Z5521,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3049,Z6113,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z594 76),Z4427,Z7034,(R u76 Z594 76)⟩,⟨Z1452,(R (R Z5107 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2339 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3412,Z6354,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z945 20),Z4568,Z7240,(R u20 Z945 20)⟩,⟨(R u93 Z1590 93),Z5215,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,Z6535,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u72 72),Z6794,(R u65 Z117 65)⟩,⟨Z1172,(R Z4774 u72 72),(R Z7554 u116 116),Z1172⟩,⟨(R (R Z1869 u108 108) u116 116),Z5438,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2969 u60 60),Z5990,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4318,Z6922,(R Z375 u16 16)⟩,⟨Z1356,(R (R Z4871 u72 72) u102 102),(R Z7835 u116 116),Z1356⟩,⟨Z2233,Z5544,Z2233,Z2233⟩,⟨Z3158,Z6152,Z3158,Z3158⟩⟩,⟨⟨Z671,Z4466,(R Z7089 u116 116),Z671⟩,⟨(R u93 Z1489 93),Z5131,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z5667,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,Z6403,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z997 20),(R Z4616 u102 102),Z7285,(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5239 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R Z6578 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R Z6662 u116 116),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z4647 u39 39) u103 103),Z7353,(R u93 Z1076 93)⟩,⟨Z1762,Z5267,Z1762,Z1762⟩,⟨Z2754,(R (R Z5817 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4146,Z6829,(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),(R Z4815 u72 72),(R Z7618 u116 116),(R u20 Z1206 20)⟩,⟨Z2048,(R Z5476 u102 102),Z2048,Z2048⟩,⟨Z2996,Z6035,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z496 76),Z4362,Z6971,(R u76 Z496 76)⟩,⟨Z1392,(R (R Z4902 u60 60) u72 72),Z1392,Z1392⟩,⟨(R u45 Z2303 45),(R Z5578 u60 60),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3268 64),Z6216,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4520 u102 102),(R Z7131 u116 116),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5160 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z5706 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,Z6458,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z6718,(R u1 Z40 1)⟩,⟨Z1121,Z4704,Z7499,Z1121⟩,⟨Z1819,Z5292,Z1819,Z1819⟩,⟨(R u120 Z2815 120),Z5845,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4188,Z6861,(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1281 93),(R (R Z4835 u60 60) u72 72),Z7680,(R u93 Z1281 93)⟩,⟨Z2145,Z5497,Z2145,Z2145⟩,⟨Z3034,(R Z6078 u116 116),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z542 76),Z4398,(R Z6995 u116 116),(R u76 Z542 76)⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6264,Z3353,Z3353⟩⟩,⟨⟨Z900,Z4546,(R Z7209 u116 116),Z900⟩,⟨(R u29 Z1556 29),(R Z5184 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R Z5735 u60 60),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,Z6500,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4000 u72 72),Z6740,(R u1 Z89 1)⟩,⟨Z1146,(R (R Z4759 u72 72) u102 102),Z7523,Z1146⟩,⟨(R u44 Z1835 44),(R Z5422 u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2895 49),Z5960,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4232,Z6904,(R Z352 u103 103)⟩,⟨Z1329,(R Z4854 u72 72),(R Z7735 u116 116),Z1329⟩,⟨Z2187,(R Z5529 u60 60),Z2187,Z2187⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6118,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4438 u39 39) u103 103),Z7042,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1469 29),(R Z5112 u60 60),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R Z5644 u60 60),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3422,Z6359,Z3422,Z3422⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4589 u39 39) u102 102) u103 103),Z7248,(R Z983 u84 84)⟩,⟨(R u93 Z1594 93),Z5220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,(R Z6546 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u72 72),(R Z6800 u116 116),(R u65 Z127 65)⟩,⟨Z1180,(R Z4779 u72 72),Z7567,Z1180⟩,⟨Z1930,(R (R Z5446 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2975,Z5998,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z408 1),Z4328,Z6947,(R u1 Z408 1)⟩,⟨Z1360,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R Z5554 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3202,Z6172,Z3202,Z3202⟩⟩,⟨⟨Z696,(R Z4478 u102 102),Z7096,Z696⟩,⟨(R u93 Z1493 93),Z5137,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2433 u103 103),(R Z5675 u102 102),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3467,Z6410,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4622 u39 39) u103 103),Z7310,(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5245,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z5794 u39 39) u102 102) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z6588,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3850,Z6674,(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),Z4654,(R Z7364 u116 116),(R u93 Z1088 93)⟩,⟨(R Z1787 u39 39),Z5272,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2762 120),(R (R Z5823 u39 39) u103 103),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4155 u102 102),Z6839,(R u65 Z233 65)⟩,⟨(R u20 Z1213 20),(R Z4819 u72 72),Z7633,(R u20 Z1213 20)⟩,⟨(R u120 Z2073 120),(R (R Z5482 u39 39) u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3018,Z6052,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),Z4367,(R Z6976 u116 116),(R u76 Z500 76)⟩,⟨Z1396,Z5061,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z5585 u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z6226,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4526,(R Z7146 u116 116),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R Z6470 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z6723,(R u65 Z62 65)⟩,⟨Z1131,(R Z4724 u60 60),Z7504,Z1131⟩,⟨(R u44 Z1823 44),Z5298,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2822 120),Z5855,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4206,(R Z6872 u116 116),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z4840 u72 72) u102 102),Z7692,(R u93 Z1293 93)⟩,⟨Z2156,Z5502,Z2156,Z2156⟩,⟨Z3041,Z6084,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z546 76),Z4414,(R Z7003 u116 116),(R u76 Z546 76)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5095,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2331 45),(R Z5620 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,Z6276,Z3373,Z3373⟩⟩,⟨⟨Z928,Z4551,Z7217,Z928⟩,⟨(R u29 Z1566 29),(R Z5191 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z5744 u60 60),Z2522,Z2522⟩,⟨Z3633,(R Z6512 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4009 u72 72),(R Z6758 u116 116),(R u1 Z99 1)⟩,⟨Z1154,(R (R Z4765 u60 60) u72 72),Z7531,Z1154⟩,⟨Z1845,Z5426,Z1845,Z1845⟩,⟨(R u113 Z2928 113),Z5968,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,Z4246,Z6909,Z359⟩,⟨Z1342,(R (R Z4859 u72 72) u102 102),(R Z7754 u116 116),Z1342⟩,⟨(R u44 Z2197 44),(R (R Z5534 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z6128,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4444,Z7056,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1477 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z5651 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,Z6368,Z3430,Z3430⟩⟩,⟨⟨Z988,(R Z4594 u102 102),Z7253,Z988⟩,⟨(R Z1627 u16 16),Z5225,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2574 u116 116),Z5772,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3691,Z6554,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z139,(R Z4042 u72 72),Z6807,Z139⟩,⟨Z1191,(R Z4799 u72 72),Z7576,Z1191⟩,⟨Z1940,Z5458,Z1940,Z1940⟩,⟨Z2983,Z6010,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4338 u39 39) u103 103),Z6951,(R u65 Z446 65)⟩,⟨Z1368,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1368,Z1368⟩,⟨(R u44 Z2243 44),(R (R Z5560 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3208 u128 128),Z6186,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z722,Z4486,Z7107,Z722⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2446 44),(R (R Z5680 u39 39) u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3505,Z6420,Z3505,Z3505⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4627 u39 39) u103 103),Z7316,(R u20 Z1005 20)⟩,⟨Z1723,Z5252,Z1723,Z1723⟩,⟨(R u20 Z2644 20),(R (R Z5799 u60 60) u102 102),(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3793,(R Z6608 u116 116),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,Z6620,(R u1 Z8 1)⟩,⟨(R u20 Z1010 20),(R (R (R Z4638 u39 39) u60 60) u103 103),Z7324,(R u20 Z1010 20)⟩,⟨Z1737,Z5258,Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R Z5806 u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4048 u72 72),Z6815,(R u76 Z176 76)⟩,⟨Z1198,(R (R (R Z4805 u39 39) u72 72) u103 103),Z7585,Z1198⟩,⟨Z1947,(R Z5464 u102 102),Z1947,Z1947⟩,⟨Z2988,Z6020,Z2988,Z2988⟩⟩,⟨⟨Z478,Z4344,Z6960,Z478⟩,⟨Z1382,(R Z4888 u72 72),Z1382,Z1382⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z5567,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3255,Z6196,Z3255,Z3255⟩⟩,⟨⟨(R Z748 u16 16),Z4506,Z7115,(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5688,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3530,Z6436,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z6684,(R u65 Z32 65)⟩,⟨Z1108,Z4672,Z7490,Z1108⟩,⟨Z1811,(R Z5283 u102 102),Z1811,Z1811⟩,⟨Z2778,(R (R Z5830 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨Z262,Z4165,Z6845,Z262⟩,⟨(R u120 Z1236 120),(R Z4826 u72 72),Z7643,(R u120 Z1236 120)⟩,⟨(R u109 Z2116 109),Z5488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3026,Z6062,Z3026,Z3026⟩⟩,⟨⟨Z531,(R Z4386 u102 102),Z6983,Z531⟩,⟨Z1407,Z5067,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,Z6248,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4532,(R Z7182 u116 116),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z5173,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3593,Z6480,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u72 72),Z6732,(R u65 Z67 65)⟩,⟨Z1137,Z4732,Z7510,Z1137⟩,⟨Z1828,Z5306,Z1828,Z1828⟩,⟨(R u120 Z2882 120),(R Z5866 u60 60),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z317,(R (R Z4223 u39 39) u103 103),Z6889,Z317⟩,⟨Z1315,(R (R Z4846 u60 60) u72 72),Z7702,Z1315⟩,⟨Z2180,Z5511,Z2180,Z2180⟩,⟨Z3046,Z6096,Z3046,Z3046⟩⟩,⟨⟨Z564,Z4420,(R Z7024 u116 116),Z564⟩,⟨Z1446,Z5101,Z1446,Z1446⟩,⟨(R u45 Z2336 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3393,Z6288,Z3393,Z3393⟩⟩,⟨⟨Z934,(R (R Z4559 u39 39) u103 103),Z7228,Z934⟩,⟨(R u93 Z1581 93),Z5212,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z6524,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z6773 u116 116),(R u1 Z104 1)⟩,⟨Z1169,(R Z4771 u72 72),Z7542,Z1169⟩,⟨(R Z1866 u108 108),(R (R Z5435 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2946,Z5984,Z2946,Z2946⟩⟩,⟨⟨Z369,Z4252,Z6919,Z369⟩,⟨Z1353,(R Z4866 u72 72),(R Z7785 u116 116),Z1353⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6146 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4460 u60 60),Z7085,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5125,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z5662,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,Z6388,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z994 20),(R Z4604 u102 102),(R Z7278 u116 116),(R u20 Z994 20)⟩,⟨(R u80 Z1649 80),Z5234,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2579 49),Z5782,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3729,Z6564,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z6656 u116 116),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R (R Z4643 u39 39) u103 103),Z7339,(R u29 Z1057 29)⟩,⟨(R Z1759 u102 102),Z5263,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2731,(R (R Z5814 u60 60) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z201 1),Z4134,Z6821,(R u1 Z201 1)⟩,⟨(R u20 Z1202 20),(R Z4811 u72 72),Z7593,(R u20 Z1202 20)⟩,⟨Z2041,(R (R (R Z5473 u39 39) u102 102) u103 103),Z2041,Z2041⟩,⟨Z2993,Z6031,Z2993,Z2993⟩⟩,⟨⟨(R Z485 u12 12),Z4352,(R Z6965 u116 116),(R Z485 u12 12)⟩,⟨Z1389,(R Z4896 u72 72),Z1389,Z1389⟩,⟨(R u45 Z2299 45),(R Z5574 u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3261 u128 128),(R Z6210 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4516,Z7123,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5157 u39 39) u102 102) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z5700,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3538,Z6452,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z6714,(R u1 Z37 1)⟩,⟨Z1117,Z4690,(R Z7495 u116 116),Z1117⟩,⟨Z1815,(R (R (R Z5289 u39 39) u60 60) u103 103),Z1815,Z1815⟩,⟨Z2805,(R (R Z5837 u39 39) u103 103),Z2805,Z2805⟩⟩,⟨⟨Z281,Z4182,Z6851,Z281⟩,⟨(R u29 Z1255 29),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z7654 u116 116),(R u29 Z1255 29)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨Z3031,Z6070,Z3031,Z3031⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4392 u39 39) u103 103),Z6988,(R Z537 u12 12)⟩,⟨Z1411,Z5072,Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z6256,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4542 u60 60),Z7204,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5178,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z5730 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,Z6494,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u72 72),Z6737,(R u65 Z71 65)⟩,⟨Z1143,(R Z4756 u72 72),(R Z7516 u116 116),Z1143⟩,⟨(R u44 Z1832 44),Z5419,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u120 Z2890 120) u128 128),Z5954,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4228,(R Z6895 u116 116),(R (R Z349 u72 72) u103 103)⟩,⟨Z1323,(R (R Z4850 u72 72) u102 102),(R Z7721 u116 116),Z1323⟩,⟨(R Z2184 u108 108),(R (R Z5524 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3050,Z6114,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4428,Z7039,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1455 76),Z5108,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2356 109),Z5633,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,Z6356,Z3413,Z3413⟩⟩,⟨⟨Z962,Z4572,(R Z7242 u116 116),Z962⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z6536,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4023 u72 72),Z6795,(R u65 Z118 65)⟩,⟨Z1173,(R (R Z4775 u72 72) u102 102),(R Z7555 u116 116),Z1173⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5440 u60 60),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2970 u60 60),Z5992,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4322,Z6924,(R Z377 u16 16)⟩,⟨Z1357,(R (R (R Z4873 u60 60) u72 72) u102 102),Z7844,Z1357⟩,⟨Z2235,Z5546,Z2235,Z2235⟩,⟨(R u64 Z3169 64),Z6158,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4467,Z7091,(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z5133,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z5669 u60 60),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,Z6404,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z998 20),(R Z4618 u102 102),Z7307,(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5240,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3735,(R Z6580 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R Z6664 u116 116),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z4648 u39 39) u103 103),(R Z7356 u116 116),(R u93 Z1077 93)⟩,⟨(R Z1763 u102 102),(R Z5268 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2755 u56 56),(R (R (R Z5820 u39 39) u60 60) u103 103),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4148,Z6830,(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),(R Z4816 u72 72),(R Z7620 u116 116),(R u20 Z1207 20)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5478 u60 60) u102 102),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2997,Z6036,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z497 76),Z4363,Z6972,(R u76 Z497 76)⟩,⟨Z1393,(R Z4903 u72 72),Z1393,Z1393⟩,⟨(R u45 Z2304 45),Z5579,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3274 64),Z6220,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4522 u39 39) u103 103),Z7133,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5162 u60 60) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),(R (R Z5709 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3566,Z6460,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z6719,(R u1 Z42 1)⟩,⟨Z1122,Z4706,Z7501,Z1122⟩,⟨(R u44 Z1820 44),Z5293,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2817 120),Z5846,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4194,(R Z6869 u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),(R Z4836 u72 72),Z7688,(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z5498,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3035,(R Z6079 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z543 76),Z4402,Z6996,(R u76 Z543 76)⟩,⟨(R u20 Z1415 20),Z5092,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2328 109),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(R Z6270 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z908,Z4547,Z7210,Z908⟩,⟨(R u29 Z1557 29),Z5185,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z5738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z6502,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u72 72),(R Z6742 u116 116),(R u1 Z90 1)⟩,⟨Z1147,(R (R (R Z4760 u39 39) u72 72) u103 103),(R Z7525 u116 116),Z1147⟩,⟨(R u44 Z1836 44),(R (R Z5423 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2916,Z5962,Z2916,Z2916⟩⟩,⟨⟨Z354,Z4234,Z6905,Z354⟩,⟨Z1330,(R (R Z4856 u60 60) u72 72),Z7736,Z1330⟩,⟨(R Z2188 u108 108),Z5530,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6120,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4439 u39 39) u103 103),Z7048,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1470 29),Z5113,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),Z5645,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3424,Z6360,Z3424,Z3424⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4590 u39 39) u102 102) u103 103),Z7249,(R Z984 u84 84)⟩,⟨(R u93 Z1595 93),Z5221,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),Z5768,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3677,(R Z6548 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u72 72),Z6801,(R u65 Z128 65)⟩,⟨Z1181,(R (R Z4781 u60 60) u72 72),Z7568,Z1181⟩,⟨Z1934,Z5449,Z1934,Z1934⟩,⟨Z2976,Z6000,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4330,Z6948,(R u65 Z434 65)⟩,⟨Z1362,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1362,Z1362⟩,⟨(R Z2239 u108 108),(R (R Z5556 u60 60) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3205 u128 128),Z6178,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4482 u39 39) u103 103),Z7097,(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z5138,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z5677 u60 60) u102 102),Z2435,Z2435⟩,⟨Z3495,Z6412,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4623 u39 39) u103 103),Z7311,(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5247,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3763,Z6592,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z6676,(R u65 Z28 65)⟩,⟨Z1091,(R Z4662 u60 60),(R Z7383 u116 116),Z1091⟩,⟨(R Z1788 u39 39),(R Z5274 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2764 120),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z244,(R Z4156 u102 102),Z6840,Z244⟩,⟨Z1215,(R Z4821 u72 72),Z7635,Z1215⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5483 u39 39) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R Z3020 u60 60),Z6054,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4368,Z6977,(R u76 Z501 76)⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨(R u109 Z2315 109),Z5586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,Z6238,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4527,(R Z7161 u116 116),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z5720 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z6472 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z6725 u116 116),(R u65 Z63 65)⟩,⟨Z1132,(R Z4726 u60 60),(R Z7506 u116 116),Z1132⟩,⟨Z1824,(R Z5300 u60 60),Z1824,Z1824⟩,⟨(R Z2839 u103 103),Z5856,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z300,Z4210,Z6876,Z300⟩,⟨Z1304,(R (R (R Z4841 u39 39) u72 72) u103 103),Z7693,Z1304⟩,⟨Z2161,(R Z5506 u60 60),Z2161,Z2161⟩,⟨Z3042,Z6087,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z547 76),Z4415,Z7006,(R u76 Z547 76)⟩,⟨Z1440,Z5096,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R (R Z5622 u60 60) u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,Z6280,Z3375,Z3375⟩⟩,⟨⟨(R Z930 u84 84),Z4552,Z7219,(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),Z5208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z5745,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,Z6514,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4010 u72 72),Z6761,(R u1 Z100 1)⟩,⟨Z1155,(R Z4766 u72 72),(R Z7533 u116 116),Z1155⟩,⟨Z1848,(R Z5428 u60 60),Z1848,Z1848⟩,⟨(R u113 Z2933 113),Z5974,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,Z4247,(R Z6911 u116 116),Z360⟩,⟨Z1344,(R (R (R Z4860 u39 39) u72 72) u103 103),Z7760,Z1344⟩,⟨(R u44 Z2198 44),Z5535,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6130,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,Z4447,Z7064,Z618⟩,⟨(R u29 Z1479 29),Z5120,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2385 45),(R Z5654 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R Z6378 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z990 20),(R Z4595 u102 102),(R Z7259 u116 116),(R u20 Z990 20)⟩,⟨(R u80 Z1638 80),(R (R Z5227 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2575,Z5773,Z2575,Z2575⟩,⟨Z3710,Z6556,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4043 u72 72),Z6809,Z141⟩,⟨Z1193,(R Z4800 u72 72),Z7578,Z1193⟩,⟨Z1941,Z5459,Z1941,Z1941⟩,⟨Z2984,Z6012,Z2984,Z2984⟩⟩,⟨⟨Z455,(R (R Z4339 u39 39) u103 103),(R Z6953 u116 116),Z455⟩,⟨Z1370,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1370,Z1370⟩,⟨(R u44 Z2244 44),(R (R Z5561 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3209,Z6188,Z3209,Z3209⟩⟩,⟨⟨Z724,Z4494,Z7108,Z724⟩,⟨(R u93 Z1498 93),(R Z5145 u60 60),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z5682 u39 39) u103 103),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3510,(R Z6426 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4628 u39 39) u103 103),Z7318,(R u20 Z1006 20)⟩,⟨Z1733,Z5253,Z1733,Z1733⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5800 u102 102),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3794,Z6610,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34192 ok34192)
