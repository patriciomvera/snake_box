import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s23749 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 10603724830) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 1130512369932877872) (lf 128107668906121) (lf 128107668906121)) (lf 110016382146554406048989228)) (node (node (lf 109960357789828) (lf 95668450885678) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 7527091332868290822190) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269854691524) (lf 7969660047360073564168) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16309182643)) (node (node (lf 10537312389) (lf 1080981569252753494) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 9298077847537477845046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 1153003977911222292) (lf 8389369885) (lf 8389369885)) (lf 141304291885280)) (node (node (lf 15033680028) (lf 138546787123216) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 1130481580922486792) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9076689898154307928120) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 1335443) (lf 13086752784) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 783720897457799212) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1130512371275055172) (lf 112713566560397) (lf 112713566560397)) (lf 9298226494919463764140)) (node (node (lf 80999653353768227677749252) (lf 12080144436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 7896125293534955274286) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 6789194527430081380360) (lf 135804250415255) (lf 135804250415255)) (lf 69826975162455)) (node (node (lf 118209782145159) (lf 1135039055815114819) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515702) (lf 14362001472) (lf 1515702) (lf 1515702)) (node (lf 15101321431) (lf 1153049058022850582) (lf 15101321431) (lf 15101321431)) (lf 3514795)) (node (node (lf 99517413499013) (lf 1135039055815114768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1130494775330652172) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1153051260133146692) (lf 7449944167) (lf 7449944167)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966907023) (lf 1130538759688732742) (lf 14966907023) (lf 14966907023)) (lf 140203773452463)) (node (node (lf 81604190059559036492267526) (lf 117658683621440) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 1153030365385375752) (lf 6510288969) (lf 6510288969)) (lf 1040507)) (node (node (lf 1261038683465875464) (lf 1144001175226662928) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 123158724870216) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 1153051257985663012) (lf 193520556802136) (lf 193520556802136)) (lf 3473693)) (node (node (lf 1035927981531652258) (lf 9297969746852769595420) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1130500273425743892) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3309923))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8855401020266358947884) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 1130538762238869612) (lf 1990867) (lf 1990867)) (lf 16175194289)) (node (node (lf 1225005488064806924) (lf 13423370312) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1153018271025725452) (lf 1810635) (lf 1810635)) (lf 14093884496544902529086)) (node (node (lf 14832345237) (lf 1080959575597105168) (lf 14832345237) (lf 14832345237)) (node (lf 8389107741) (lf 138552156323916) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1153029268558086192) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 7046832165) (lf 131951865233436) (lf 7046832165) (lf 7046832165)) (node (lf 12101460469257547055112) (lf 140754334023716) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040960235) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 7896125284738862252062) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 140749299908635) (lf 15772262603) (lf 15772262603)) (lf 139104127639725)) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 11879694508) (lf 9371765740242601426990) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269451923604) (lf 1153003977105915912) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1675407238955417700)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810637) (lf 1153040261795479572) (lf 1810637) (lf 1810637)) (lf 3162371)) (node (node (lf 1335331) (lf 1008916274136809488) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 1130500272620437512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153040264211398712) (lf 15906709733) (lf 15906709733)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 112163272884240) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 95669054717996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480269) (lf 1130533261996294212) (lf 15906480269) (lf 15906480269)) (lf 69826438324271)) (node (node (lf 95118293049477) (lf 100060054945846) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 8855401021365870575662) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 7231952413996934955016) (lf 135804653068487) (lf 135804653068487)) (lf 140204310421719)) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 15033172032) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 8560036937906308562980) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 1026915284114751620) (lf 1144052852273938448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1153051260267364422) (lf 7986864231) (lf 7986864231)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1080953531236483100) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 1080958476085624876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843405) (lf 1130534362850115672) (lf 1843405) (lf 1843405)) (lf 1974385)) (node (node (lf 10671480971) (lf 131948912050211) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296319140) (lf 12080119860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272265) (lf 1153049057083326472) (lf 15101272265) (lf 15101272265)) (lf 2056427)) (node (node (lf 237595) (lf 94562295316496) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 138551887888456) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 8560118003799113007142) (lf 17248821465) (lf 17248821465)) (lf 3408159)) (node (node (lf 3288653861) (lf 1080949679992602652) (lf 3288653861) (lf 3288653861)) (node (lf 8486466154191170060422) (lf 1130531059751780372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047258185) (lf 3178861))) (node (node (node (lf 13356032135) (lf 819749701120606252) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352149) (lf 1130538762373087342) (lf 14564352149) (lf 14564352149)) (lf 141303419347121)) (node (node (lf 1543675923) (lf 1008918477656555596) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 918834384642506806) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1153003977508569102) (lf 2056415) (lf 2056415)) (lf 140204310388959)) (node (node (lf 10551816850382935736334) (lf 1080962874132037648) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 131955757547606) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1153040263674527792) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 3825606665) (lf 774706001621647390) (lf 3825606665) (lf 3825606665)) (node (lf 13490512009) (lf 1130512369261789222) (lf 13490512009) (lf 13490512009)) (lf 15772246187) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 112161125400643) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 8855401012569777553438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1130522266074546232) (lf 1679437) (lf 1679437)) (lf 132507057627309)) (node (node (lf 13624270987) (lf 819754099167117364) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1008901980485582894) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 8560027915313891016712) (lf 48934106488855) (lf 48934106488855)) (lf 16443662517)) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 466999) (lf 13422362688) (lf 466999) (lf 466999)) (node (lf 14832738461) (lf 7305739397988488773654) (lf 14832738461) (lf 14832738461)) (lf 3227907)) (node (node (lf 417827) (lf 1080976068271767568) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 1130522262853320712) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1153055657374416952) (lf 16443613413) (lf 16443613413)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 1335312) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 1958091) (lf 140750642249755) (lf 1958091) (lf 1958091)) (lf 132507192058031)) (node (node (lf 918820095354028164) (lf 12214362166) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 1153022668803866632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310192311)) (node (node (lf 5972877333) (lf 17047249022) (lf 5972877333) (lf 5972877333)) (node (lf 516139) (lf 16912449600) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 7969786163542802956324) (lf 1826975) (lf 1826975)) (lf 3408145)) (node (node (lf 3691372583) (lf 9371657643955939688476) (lf 3691372583) (lf 3691372583)) (node (lf 15369609413) (lf 140747891376140) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 1153052360986968152) (lf 16040927463) (lf 16040927463)) (lf 3473761))) (node (node (node (lf 1543626759) (lf 1144003926019784732) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 7896107278036934131756) (lf 131403384971407) (lf 131403384971407)) (node (lf 1974497) (lf 1130533264412213352) (lf 1974497) (lf 1974497)) (lf 62129722695729)) (node (node (lf 11745222791) (lf 1597504) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 7969633027961332547596) (lf 761931) (lf 761931)) (lf 14020088513050138345532)) (node (node (lf 1269907) (lf 11543085072) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 117661435084876) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 9076861025044543668262) (lf 827459) (lf 827459)) (lf 3326245)) (node (node (lf 3825606695) (lf 7896125283639350624284) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 1130504671606538262) (lf 40136939708425) (lf 40136939708425)) (lf 131957033582820) (lf 3162479))) (node (node (node (lf 73735) (lf 918828892922937388) (lf 73735) (lf 73735)) (node (lf 62126769446959) (lf 9298239971626505338924) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482329) (lf 6493884492663606050824) (lf 16443482329) (lf 16443482329)) (lf 16175145137)) (node (node (lf 14161207443) (lf 1080976068271767619) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 1135007169977516086) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 6789194530728616263694) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 12819095703) (lf 918834384642424848) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 131956428636256) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1153052358302613552) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1130534359494672422) (lf 14564270277) (lf 14564270277)) (lf 68726792478797) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 95668450738192) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1130537659237564472) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9298240007368016167116)) (node (node (lf 42333143965709) (lf 918833285130903604) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 1144009971319963694) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 6789149491433807593480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443547829)) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (node (lf 532537) (lf 1135019264605519936) (lf 532537) (lf 532537)) (node (lf 6510338079) (lf 1153022669743390742) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 1466531) (lf 14362001424) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130537656016338952) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 8560262135479863541828) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 138546787147792) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 819749694476828716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1630351) (lf 1130531063107223622) (lf 1630351) (lf 1630351)) (lf 17114718443)) (node (node (lf 1171471) (lf 109955995164736) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8707745983091911983112) (lf 1777753) (lf 1777753)) (lf 1144050111280234678)) (node (node (lf 3825377289) (lf 783713199668314128) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 112163608428616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1153022670682914852) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424537)) (node (node (lf 127005875364007) (lf 7895990175650529263644) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1130533258372415502) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3162467))) (node (node (node (lf 9597689991) (lf 918823944785068062) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 8265060173910305767468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131956429390024) (lf 140754334580840) (lf 131956429390024) (lf 131956429390024)) (lf 16175194345)) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 8265105214304626065460) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 6494001588452941152268) (lf 778267) (lf 778267)) (lf 1153060609606910172)) (node (node (lf 10478164980977407000588) (lf 95661806960656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 8560118009296671146032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 7046897703) (lf 8855401011470265925660) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 1130537656955863062) (lf 57730333745221) (lf 57730333745221)) (lf 131957033566408) (lf 3375473))) (node (node (node (lf 4899086345) (lf 1080958479508570156) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605713) (lf 9372080991117006307372) (lf 35737416605713) (lf 35737416605713)) (node (lf 16443449493) (lf 7969633025762309292040) (lf 16443449493) (lf 16443449493)) (lf 16577896691)) (node (node (lf 99516339626131) (lf 1135019264605519939) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 7896125297933001785398) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1153022669206519822) (lf 8389402717) (lf 8389402717)) (lf 141304358904033)) (node (node (lf 8191210140077751713934) (lf 117653516058640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 139654083887216) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 8560172056890246201400) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 11611234443) (lf 100066161770526) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 828759092217905179) (lf 119310502109321) (lf 119310502109321)) (lf 62129722466349) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 1134993975837982750) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1130522265537675312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627)) (node (node (lf 109960357789828) (lf 107214061174830) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583703057) (lf 8264961095818015064110) (lf 7583703057) (lf 7583703057)) (node (lf 990910679371776148) (lf 1153002877594271752) (lf 990910679371776148) (lf 990910679371776148)) (lf 9224480056519836713138)) (node (node (lf 12147990677) (lf 1080981571400237142) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 1153018271562596372) (lf 1843421) (lf 1843421)) (lf 1157564759124345056)) (node (node (lf 15033680028) (lf 139646432968720) (lf 15033680028) (lf 15033680028)) (node (lf 17114325151) (lf 1130484879457419272) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1153030368606601272) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 109964249595920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 7895990184446622285868) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 972885277557686299) (lf 15906480325) (lf 15906480325)) (lf 9298240007367613317292)) (node (node (lf 81000834017446539126980612) (lf 13087703092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7969786148149640167432) (lf 135804116164807) (lf 135804116164807)) (lf 69826975031351)) (node (node (lf 819742003734659206) (lf 1144046255204073539) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515700) (lf 1135024762163740736) (lf 1515700) (lf 1515700)) (node (lf 1843423) (lf 9076861016248450646038) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 125906229502117) (lf 1144046255204073488) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 828739301008433164) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 8560262136579375169606) (lf 7986815079) (lf 7986815079)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 89620667170844) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 918828887084367916) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 140754334302278) (lf 16040648847) (lf 16040648847)) (lf 16040911023)) (node (node (lf 9961376916589078724614) (lf 117653516083264) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025301) (lf 9297978767246163886132) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 8560262102494514708488) (lf 15101272279) (lf 15101272279)) (lf 2072827)) (node (node (lf 1261056277933637652) (lf 783720896249823248) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466523) (lf 9371954905720602493000) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 6789194543922755797030) (lf 1843423) (lf 1843423)) (lf 3490077)) (node (node (lf 1035923583015338118) (lf 7527091322972686172188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 1130504671472320532) (lf 15503909063) (lf 15503909063)) (lf 15503777959) (lf 3342691))) (node (node (node (lf 11208351879) (lf 1134996726899245086) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 117659287601196) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 140753327317100) (lf 1728659) (lf 1728659)) (lf 141303419347177)) (node (node (lf 1225005488064806920) (lf 1135017065582231619) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 8707908114877520871436) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 14832345229) (lf 11677319184) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1153030368069730352) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 3825508361) (lf 138548935098396) (lf 3825508361) (lf 3825508361)) (node (lf 13490512069) (lf 1130500274633703462) (lf 13490512069) (lf 13490512069)) (lf 15906726091) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 8855355976573503766558) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 140754334122032) (lf 13758980235) (lf 13758980235)) (lf 132507057823917)) (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (node (lf 131953275027628) (lf 900815587818078254) (lf 131953275027628) (lf 131953275027628)) (node (lf 1098999269854576788) (lf 6125057697579801018376) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1675403390463279156)) (node (node (lf 2080563219) (lf 14362894422) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 138550679928886) (lf 3825655861) (lf 3825655861)) (node (lf 2072797) (lf 9076861015148939018260) (lf 2072797) (lf 2072797)) (lf 3187075)) (node (node (lf 303139) (lf 1080973869248479248) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 1130504670667014152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1153049060304551992) (lf 16443580645) (lf 16443580645)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 117653516083216) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 9297942734051098345516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (lf 110621361578709332567834670)) (node (node (lf 112710479093893) (lf 918834390481076278) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 7305739390291907379208) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421687)) (node (node (lf 963870386419851398) (lf 16913031292) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499739) (lf 1135030259721961536) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 8707610890496253411364) (lf 17114587351) (lf 17114587351)) (lf 3211535)) (node (node (lf 1026919682161262724) (lf 6346391615862070296604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 972862741059141644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1153049062452035672) (lf 7449927751) (lf 7449927751)) (lf 3375457))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 11543248940) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974477) (lf 1130537661385048152) (lf 1974477) (lf 1974477)) (lf 62129856946281)) (node (node (lf 11745222795) (lf 131952334995520) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 1135006070465888308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866687688) (lf 9076861008551869251592) (lf 123159866687688) (lf 123159866687688)) (lf 2072701)) (node (node (lf 253979) (lf 918828887084204048) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 139651399532616) (lf 2056347) (lf 2056347)) (node (lf 1843417) (lf 1153022670817132582) (lf 1843417) (lf 1843417)) (lf 3440927)) (node (node (lf 3825524773) (lf 10469507100) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 1130533258775068692) (lf 1646665) (lf 1646665)) (lf 7584161865) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 94568939257900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 9298167914032467279916) (lf 4362477615) (lf 4362477615)) (node (lf 16443400389) (lf 140754334629998) (lf 16443400389) (lf 16443400389)) (lf 16175177905)) (node (node (lf 10134659219) (lf 1008918479804039244) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1008906378532094006) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 6493992582353198022670) (lf 1728715) (lf 1728715)) (lf 140204310388927)) (node (node (lf 10551960982613777399830) (lf 12080021520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9372026971011221946454) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1153049059767681072) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 7046897713) (lf 7895981169550786134046) (lf 7046897713) (lf 7046897713)) (node (lf 128107668906183) (lf 1130522264866586662) (lf 128107668906183) (lf 128107668906183)) (lf 9224444023324234301610) (lf 3162487)))) (node (node (node (node (lf 1138823) (lf 131954482479139) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 117658348077086) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 1130531062167699512) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590605)) (node (node (lf 7453250302387237781643) (lf 819754092724666420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1080959575597252654) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 8707601867903835865096) (lf 65426915254295) (lf 65426915254295)) (lf 16980549861)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 1144024264971190336) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 7969822184643240591382) (lf 16980353181) (lf 16980353181)) (lf 3293443)) (node (node (lf 1351843) (lf 13690830864) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 1130531058946473992) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 7969885260326791331908) (lf 15906676933) (lf 15906676933)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 548880) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 8855247897879028072492) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663119) (lf 140750642700356) (lf 1663119) (lf 1663119)) (lf 17114734831)) (node (node (lf 918828891447050372) (lf 1135007172595253302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805189939383)) (node (node (lf 3825393673) (lf 1144052854756982908) (lf 3825393673) (lf 3825393673)) (node (lf 516123) (lf 17046683712) (lf 516123) (lf 516123)) (node (lf 17114587295) (lf 8560081973902582349860) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 56628540203047) (lf 7895981168451274506268) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 140754333827084) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 9076861061328427384936) (lf 16577798375) (lf 16577798375)) (lf 3490145))) (node (node (node (lf 4764852231) (lf 774708756708950046) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 8265042159511796252716) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101173961) (lf 1130534363923857512) (lf 15101173961) (lf 15101173961)) (lf 1657386792662171696)) (node (node (lf 11745353871) (lf 138549404860480) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796967) (lf 7896125296833490157620) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 1152999579327774732) (lf 761883) (lf 761883)) (lf 114852565098911132447113276)) (node (node (lf 1269899) (lf 1135001672419213328) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 9298122895628379537484) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 7231952435987167510576) (lf 942183) (lf 942183)) (lf 3309863)) (node (node (lf 3288653833) (lf 112160655638556) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 1130522263792844822) (lf 57730333745223) (lf 57730333745223)) (lf 1080992019110461640) (lf 3211631))) (node (node (node (lf 1140924421) (lf 963864884028997667) (lf 1140924421) (lf 1140924421)) (node (lf 62125695688721) (lf 9372026947921477763116) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832836757) (lf 7969624018563054534664) (lf 14832836757) (lf 14832836757)) (lf 17248952497)) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7896107283534492270646) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 7969786151448175050766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 1080963973643681808) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 138553498501216) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1153055656837546032) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1130537658029604902) (lf 15638012101) (lf 15638012101)) (lf 68727060930661) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 98960543219728) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 9372026940224896368670) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 1130538758749208632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007368016167084)) (node (node (lf 42334217707533) (lf 963869287243235380) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 7896107279136445759534) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8560036922513145774088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1135041812513980596)) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416630964) (lf 1144026463994478656) (lf 12416630964) (lf 12416630964)) (node (lf 8523604055) (lf 1153029266813255702) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 1351717) (lf 15033171984) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1130538755527983112) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1153040265016705092) (lf 15369543845) (lf 15369543845)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 139648916504592) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 7379517379178834346028) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 1130533262130511942) (lf 1958031) (lf 1958031)) (lf 140203773485231)) (node (node (lf 17043571204107) (lf 112161125400640) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 819754092523339828) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348809) (lf 1153029265873731592) (lf 53332287348809) (lf 53332287348809)) (lf 1112522164304265398)) (node (node (lf 5972860937) (lf 900806791724777488) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 8855401035659521736776) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 8707908128071660404772) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473689)) (node (node (lf 127005338427527) (lf 8855220867485170778140) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736542807803314182) (lf 1130537656418992142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911047) (lf 3195235))) (node (node (node (lf 10134560903) (lf 1080953531370700830) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 112161729380396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130534364192292972) (lf 1728595) (lf 1728595)) (lf 132507192074417)) (node (node (lf 26939175854089) (lf 963880282359513160) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 117659824472116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 8707610877302113878028) (lf 680011) (lf 680011)) (lf 1139548161054703836)) (node (node (lf 10478164998020038606868) (lf 918829986595848208) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 9371954907919625748556) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 8707691961886615994416) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 7046750217) (lf 117658213859356) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 140747891458070) (lf 48933166948361) (lf 48933166948361)) (lf 7449976939) (lf 3408241))) (node (node (node (lf 598025) (lf 11543273516) (lf 598025) (lf 598025)) (node (lf 62126769446957) (lf 7896017207143898185774) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482309) (lf 1152999579059339272) (lf 16443482309) (lf 16443482309)) (lf 16443662515)) (node (node (lf 10537312403) (lf 1144026466477916236) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 9076861011850404134926) (lf 6510321693) (lf 6510321693)) (lf 141304224686305)) (node (node (lf 15100797085) (lf 123151745286160) (lf 15100797085) (lf 15100797085)) (node (lf 12819292319) (lf 9372081028500401651824) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1153029269094957112) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 15772000427) (lf 918821190502973470) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 828759096714264624) (lf 15638143177) (lf 15638143177)) (lf 68726792429645) (lf 3391869))))) (node (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 1130531061630828592) (lf 1663051) (lf 1663051)) (lf 132507057873069)) (node (node (lf 13422895238) (lf 918829992434565166) (lf 13422895238) (lf 13422895238)) (node (lf 62126769446929) (lf 100067235512366) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269854691476) (lf 6789077433839769534472) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2007157)) (node (node (lf 12147925125) (lf 14362001443) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 7969822183543728963604) (lf 16980386013) (lf 16980386013)) (lf 141304291786976)) (node (node (lf 1835166) (lf 918844280247222288) (lf 1835166) (lf 1835166)) (node (lf 1144019320927797406) (lf 1130485978969063432) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852564549) (lf 8560262128882793775160) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 1089541) (lf 112161125400592) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8264925065921484406828) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 1130522266879852612) (lf 13758931085) (lf 13758931085)) (lf 1957999)) (node (node (lf 95118293049483) (lf 1135006070465912884) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 9298077843139431333934) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 8560081958509419560968) (lf 118211661586583) (lf 118211661586583)) (lf 13798732086116386390102)) (node (node (lf 963857191810515078) (lf 1144046259834699888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 1144031961552699456) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 6494001601647080685604) (lf 17114603743) (lf 17114603743)) (lf 3383707)) (node (node (lf 810742502000967812) (lf 16912449552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 828739305504964620) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1153040265150922822) (lf 7047274567) (lf 7047274567)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 900827138327379996) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510351) (lf 963864884029161516) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978770662473870) (lf 1130531064315183192) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 123156241842240) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 918833285130879028) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 1153040260990173192) (lf 14564384969) (lf 14564384969)) (lf 2089211)) (node (node (lf 1261056277933637640) (lf 810742494416699408) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056371) (lf 131954818023496) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 8560081975002093977638) (lf 17248821471) (lf 17248821471)) (lf 3522845)) (node (node (lf 1035927981061849222) (lf 100066027552796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 1130512368053829652) (lf 14430036103) (lf 14430036103)) (lf 1908841) (lf 3178857))) (node (node (node (lf 11208417415) (lf 1144003926154002462) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 9371909854331165917228) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 140754334613612) (lf 14430134419) (lf 14430134419)) (lf 16175177961)) (node (node (lf 1225005488064790536) (lf 963882476215304227) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 9076861010750892507148) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102)) (node (node (lf 990878240020267148) (lf 1144009971319816208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 8855446079352376918102) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 8707836077074692112432) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 7046897701) (lf 139648446742556) (lf 7046897701) (lf 7046897701)) (node (lf 128106595147973) (lf 1130504672680280102) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3228021)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 112160789856286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1925323) (lf 1130511270958104632) (lf 1925323) (lf 1925323)) (lf 139104396091597)) (node (node (lf 11476770955) (lf 1135002774548742190) (lf 11476770955) (lf 11476770955)) (node (lf 16107577518) (lf 918829986595995694) (lf 16107577518) (lf 16107577518)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (lf 16980549875)) (node (node (lf 3691241495) (lf 1135024762163740739) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (node (lf 1810589) (lf 9076590800270807924758) (lf 1810589) (lf 1810589)) (lf 3195139)) (node (node (lf 319523) (lf 13422362640) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1130511267736879112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 9076861034940148318264) (lf 15638241477) (lf 15638241477)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 123156241842192) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 9371729710346070769708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 1130537660042870852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143666995246)) (node (node (lf 112711552966797) (lf 1080963977066709046) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 9371909855430677545006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 7969822176946659196936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310323415)) (node (node (lf 1543675913) (lf 17046986878) (lf 1543675913) (lf 1543675913)) (node (lf 1007677) (lf 16107044928) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 1153012775078117412) (lf 14967038111) (lf 14967038111)) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 6420178592157042720796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963909) (lf 1130522263121756172) (lf 13758963909) (lf 13758963909)) (node (lf 7986798663) (lf 9076861052532334362712) (lf 7986798663) (lf 7986798663)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 1135001672419377196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1843401) (lf 1130538760896692312) (lf 1843401) (lf 1843401)) (lf 62129856946225)) (node (node (lf 96217938911367) (lf 1335360) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 1144013269854847028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 1153051256106614792) (lf 778333) (lf 778333)) (lf 14020088513050675347516)) (node (node (lf 1286299) (lf 963864884028997648) (lf 1286299) (lf 1286299)) (node (lf 1126004372394033306) (lf 8265105227498765598796) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 17248821465) (lf 8707908129171172032550) (lf 17248821465) (lf 17248821465)) (lf 3473695)) (node (node (lf 2617548809) (lf 109961632350236) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 140754333892628) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040712) (lf 3260781))) (node (node (node (lf 1122313) (lf 94562496806956) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 9371954890327439704108) (lf 3288719377) (lf 3288719377)) (node (lf 14161584277) (lf 140754334679156) (lf 14161584277) (lf 14161584277)) (lf 17248952553)) (node (node (lf 12013707411) (lf 1080976068271767587) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1080963973643763766) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 6494001589552452780046) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334)) (node (node (lf 10551960982613777399822) (lf 1135006070465789968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 138552827412566) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9076861030542101807152) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 7046832137) (lf 94568603549726) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125705) (lf 1130531060959739942) (lf 119310502125705) (lf 119310502125705)) (lf 1941613) (lf 3211639)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 9371909846634584522782) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153092) (lf 1130533261190987832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127590573)) (node (node (lf 1155085) (lf 98966985769012) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 11677466670) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1153011673687425032) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461493)) (node (node (lf 100615985488019) (lf 1135030262339436640) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 963882476215304256) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 8560117995003019984918) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 1368227) (lf 1135019264605519888) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8560181070686570725444) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 1597456) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 98967589650476) (lf 26941189349391) (lf 26941189349391)) (node (lf 1827015) (lf 140754334285892) (lf 1827015) (lf 1827015)) (lf 140203907735727)) (node (node (lf 918828892453707914) (lf 1135007169977540662) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740181) (lf 9372026949020989390894) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 7969876220142187741192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144050111280365782)) (node (node (lf 5972877321) (lf 783712100156669968) (lf 5972877321) (lf 5972877321)) (node (lf 1007679) (lf 1144052852273938496) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 1153018272636338212) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 1130512367651176462) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 9076870070726705397868) (lf 15638257863) (lf 15638257863)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174915785) (lf 1130537662458789992) (lf 16174915785) (lf 16174915785)) (lf 1657386792662138928)) (node (node (lf 783713206178758790) (lf 138551552344128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 6493992581253686394892) (lf 778315) (lf 778315)) (lf 141304224719085)) (node (node (lf 1286173) (lf 1144008871808172048) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 9371909871923351961676) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 7305739412282139934768) (lf 843843) (lf 843843)) (lf 3326247)) (node (node (lf 7046832167) (lf 9298077833243826683932) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 1130531059885998102) (lf 48933166964745) (lf 48933166964745)) (lf 128108541542600) (lf 3244399))) (node (node (node (lf 139273) (lf 963864889196724268) (lf 139273) (lf 139273)) (node (lf 4362477613) (lf 138550008840236) (lf 4362477613) (lf 4362477613)) (node (lf 16443449541) (lf 1152998479547695112) (lf 16443449541) (lf 16443449541)) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 13690830915) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 8560081961807954444302) (lf 1810525) (lf 1810525)) (lf 141304359002353)) (node (node (lf 12819095695) (lf 12214255632) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1153056756349190192) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 90068884478223274941366282) (lf 98966650126366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 1130538757541249062) (lf 13490495625) (lf 13490495625)) (lf 68727060930637) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 10939269136) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 138549069316126) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601103884) (lf 140749836845083) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8855504637150434525356)) (node (node (lf 42333143932933) (lf 963869282075697204) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 8265042160611307880494) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 8707610875103090622472) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416630964) (lf 1008923970718318656) (lf 12416630964) (lf 12416630964)) (node (lf 6376054815) (lf 1153030366324899862) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 3557138469) (lf 1135030259721961488) (lf 3557138469) (lf 3557138469)) (node (lf 1614019) (lf 140747891343368) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1153049061109858372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 139646432993296) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 7527091331768779194412) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1130534361642156102) (lf 16040681671) (lf 16040681671)) (lf 16040943791)) (node (node (lf 25839664226315) (lf 112155286855744) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573461) (lf 7527091336166825705524) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288983) (lf 7969885227341442498568) (lf 6510288983) (lf 6510288983)) (lf 1144050110474928310)) (node (node (lf 5973155861) (lf 963857187447488528) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 117661166649416) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 1153049058962374692) (lf 193520556818524) (lf 193520556818524)) (lf 3391773)) (node (node (lf 127005875298439) (lf 95667980976156) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 140754333843470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911015) (lf 3228003))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 9298077842039919706156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 1130537662727225452) (lf 5839151123) (lf 5839151123)) (lf 17248952559)) (node (node (lf 26939175837705) (lf 963880277192015939) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 9371909858729212428340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 6789194529629104635916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 10478164998020038606860) (lf 963865983540641808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 131955086458956) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 8781478938181588418608) (lf 1925349) (lf 1925349)) (lf 3522861)) (node (node (lf 3825606693) (lf 9371909845535072895004) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 140754333909014) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763) (lf 3457393))) (node (node (node (lf 9195012228) (lf 1144008874291871788) (lf 9195012228) (lf 9195012228)) (node (lf 62125695672337) (lf 98967723868206) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832672917) (lf 5534689829625983565832) (lf 14832672917) (lf 14832672917)) (lf 16577880275)) (node (node (lf 12147925139) (lf 1144026463994478659) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 8855355989767643299894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 6789077440436839301140) (lf 8389369933) (lf 8389369933)) (lf 1157564759124345056)) (node (node (lf 1294492) (lf 131948912050192) (lf 1294492) (lf 1294492)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 7969885253729721565240) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 11745452171) (lf 1008893184392560670) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 1130504673351368752) (lf 14564270217) (lf 14564270217)) (lf 59930162339885) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 9371846796239801221150) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 1130537658700693552) (lf 1679563) (lf 1679563)) (lf 139104127639757)) (node (node (lf 13422895236) (lf 1080959579020197934) (lf 13422895236) (lf 13422895236)) (node (lf 132503030849709) (lf 9297978763947629002798) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070428668052) (lf 7969669054559328321544) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 68727329415221)) (node (node (lf 810733704834072708) (lf 14362632278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1153022669609173012) (lf 15101304989) (lf 15101304989)) (lf 141304157569248)) (node (node (lf 1835164) (lf 963880277192015888) (lf 1835164) (lf 1835164)) (node (lf 35738222010417) (lf 1130494775062216712) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 9076770962947600744504) (lf 6778560549) (lf 6778560549)) (lf 3293509))) (node (node (node (lf 872488965) (lf 112155286855696) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 8855220876281263800364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738445) (lf 1130531062973005892) (lf 14832738445) (lf 14832738445)) (lf 69826572574767)) (node (node (lf 112710479093899) (lf 100066497396790) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 9371864819434403758126) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 1153018270757289992) (lf 135804116164759) (lf 135804116164759)) (lf 13798700558169410289718)) (node (node (lf 963870386419851410) (lf 16912769148) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 1080987063388209216) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 6789149506826970382372) (lf 15101321375) (lf 15101321375)) (lf 3195149)) (node (node (lf 1026919682631049378) (lf 17046683664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512800755778) (lf 1130504670935449612) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 9076861042636729712710) (lf 7047274535) (lf 7047274535)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 918823944650850332) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155303) (lf 1008900880973955116) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679561) (lf 1130533263338471512) (lf 1679561) (lf 1679561)) (lf 9372026984762366017710)) (node (node (lf 96217938911371) (lf 123158389325888) (lf 96217938911371) (lf 96217938911371)) (node (lf 828761849185206420) (lf 1080962874132135988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709622509769) (lf 8707908112678497615880) (lf 123709622509769) (lf 123709622509769)) (lf 2056435)) (node (node (lf 1261056277933621256) (lf 819749693805658128) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1400987) (lf 9372026963314640552008) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 1153018272770555942) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 8486322024707295297670) (lf 918820090991345692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 1130522263658627092) (lf 15503777927) (lf 15503777927)) (lf 7047274569) (lf 3211625))) (node (node (node (lf 13355901063) (lf 810742495423397932) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365777) (lf 8855446056262632734764) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443449555) (lf 1130537662861443182) (lf 16443449555) (lf 16443449555)) (lf 17248952557)) (node (node (lf 1204243) (lf 963882476215304259) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 1153051256375050252) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 1302559) (lf 819754091852234768) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 123159664394326) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 9002983982254581809200) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 7046733833) (lf 6420241643651337650206) (lf 7046733833) (lf 7046733833)) (node (lf 14564270279) (lf 1130511269750145062) (lf 14564270279) (lf 14564270279)) (lf 16040943787) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 9298077834343338311710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1130512370469748792) (lf 1663115) (lf 1663115)) (lf 139104396091565)) (node (node (lf 11476787339) (lf 1144009973803499566) (lf 11476787339) (lf 11476787339)) (node (lf 16107577516) (lf 963865983540789294) (lf 16107577516) (lf 16107577516)) (node (lf 65426915254343) (lf 6789140484234552836104) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576181)) (node (node (lf 5838725143) (lf 15033720928) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 1008916274136809536) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 1153018271696814102) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 352291) (lf 1135017065582231568) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 1130512367248523272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 1153052358839484472) (lf 15638241445) (lf 15638241445)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 131952334995472) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 810742495222071340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663175) (lf 1130538759554515012) (lf 1663175) (lf 1663175)) (lf 132507192090799)) (node (node (lf 774704907278172292) (lf 12215148598) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 8855446057362144362542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 8560117987306438590472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310323383)) (node (node (lf 3825393685) (lf 17046683715) (lf 3825393685) (lf 3825393685)) (node (lf 516147) (lf 1135039055815114816) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 6789194542823244169252) (lf 2089183) (lf 2089183)) (lf 3375377)) (node (node (lf 1368103) (lf 86871887822876) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 1130531059214909452) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 1153051261475323992) (lf 6912794663) (lf 6912794663)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 1144008871808335916) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974473) (lf 140754334449752) (lf 1974473) (lf 1974473)) (lf 62129856913457)) (node (node (lf 10671480967) (lf 548928) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296204436) (lf 8265042163909842763828) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 761939) (lf 1153052355618258952) (lf 761939) (lf 761939)) (lf 14020088513050675216444)) (node (node (lf 1302683) (lf 1080958476085461008) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 8855401037858544992332) (lf 4362575925) (lf 4362575925)) (node (lf 2105569) (lf 1153049059096592422) (lf 2105569) (lf 2105569)) (lf 3490079)) (node (node (lf 7046750245) (lf 9371846795140289593372) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 1130494776001740822) (lf 57729259987013) (lf 57729259987013)) (lf 1080992019110461640) (lf 3309933))) (node (node (node (lf 1140924423) (lf 107213926957100) (lf 1140924423) (lf 1140924423)) (node (lf 35737416622097) (lf 131952938975276) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443400341) (lf 140754334695542) (lf 16443400341) (lf 16443400341)) (lf 141303419314353)) (node (node (lf 12013723795) (lf 1080976071694614604) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 12214337590) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 1153012773601722382) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 10671546511) (lf 100059853537296) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 139652339056726) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1153051258790969392) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 7046897673) (lf 9371720695450234617886) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147913) (lf 1130533259983028262) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930667) (lf 3228023)))) (node (node (node (node (lf 1335431) (lf 94568939094032) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 123155906297886) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249052438445024641036) (lf 1130534360702631992) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104127393965)) (node (node (lf 24740957921293) (lf 900818886352986164) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 1135002771931004974) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 6494001586253917896712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980549813)) (node (node (lf 118208171532435) (lf 16107044899) (lf 118208171532435) (lf 118208171532435)) (node (lf 466997) (lf 13690830912) (lf 466997) (lf 466997)) (node (lf 8523620447) (lf 9076626829067826954262) (lf 8523620447) (lf 8523620447)) (lf 3326211)) (node (node (lf 1400995) (lf 1144026463994478608) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130534357481406472) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1153030369411907652) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 138549404860432) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 9297969755648862617644) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958087) (lf 1130522267014070342) (lf 1958087) (lf 1958087)) (lf 16175194287)) (node (node (lf 918828892453707908) (lf 1144014371850010678) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025331) (lf 138550143057966) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144050111280365750)) (node (node (lf 5973155863) (lf 10469212176) (lf 5973155863) (lf 5973155863)) (node (lf 417835) (lf 8265060189303468556360) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 8560118002699601379364) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833)) (node (node (lf 100617059360903) (lf 783712101364776988) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1130522263255973902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1153056760375722092) (lf 15638257831) (lf 15638257831)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 819744752982736926) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 7896125292435443646508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079625) (lf 1130538761970434152) (lf 16175079625) (lf 16175079625)) (lf 16175194349)) (node (node (lf 9346855575561) (lf 139648916504640) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 9298077846437966217268) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007711) (lf 8707601870102859120652) (lf 1007711) (lf 1007711)) (lf 1153060609606975708)) (node (node (lf 10478020865789331144716) (lf 819750793317302288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8855446073854818779212) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 7969822198936891752496) (lf 942147) (lf 942147)) (lf 3195179)) (node (node (lf 3825524745) (lf 8265105201110486532124) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 1130533258909286422) (lf 57729259986953) (lf 57729259986953)) (lf 131957033582792) (lf 3285391))) (node (node (node (lf 4899086345) (lf 1008913530458210348) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 139649520484396) (lf 3288702993) (lf 3288702993)) (node (lf 14564237461) (lf 6493893499862860808200) (lf 14564237461) (lf 14564237461)) (lf 7986913395)) (node (node (lf 3557007381) (lf 1135019267223158860) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 1153018271159943182) (lf 6510321741) (lf 6510321741)) (lf 141304359002337)) (node (node (lf 14966579343) (lf 112155286831120) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 138554572243056) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 7305793459875714990136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 11745468587) (lf 9297969747952281223198) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 140754334040102) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 4496818192) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 140754334187576) (lf 13758980293) (lf 13758980293)) (lf 9298240007368015970476)) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 109962840309806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 1153012773199069192) (lf 119311441649815) (lf 119311441649815)) (lf 69826975260759)) (node (node (lf 118209782210711) (lf 1135039058432458864) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416630964) (lf 1080981565829988416) (lf 12416630964) (lf 12416630964)) (node (lf 8523603999) (lf 1153040261929697302) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 16107044880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 140754333794312) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9076861041537218084932) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 774708756574732316) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 8264961094718503436332) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 1130537660177088582) (lf 13624729743) (lf 13624729743)) (lf 17114718439)) (node (node (lf 25840603766799) (lf 112163272884288) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 8855256909476329340980) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 8560181037701221892104) (lf 5973401673) (lf 5973401673)) (lf 1024123)) (node (node (lf 5973155849) (lf 10603446288) (lf 5973155849) (lf 5973155849)) (node (lf 2056383) (lf 9371909869724328706120) (lf 2056383) (lf 2056383)) (node (lf 193520556818520) (lf 9076861023945032040484) (lf 193520556818520) (lf 193520556818520)) (lf 3440925)) (node (node (lf 819750800901554310) (lf 98966515908636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430052551) (lf 1130494775867523092) (lf 14430052551) (lf 14430052551)) (lf 16577781959) (lf 3260771))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8265105209906579554348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 1108015261108060268) (lf 1761491) (lf 1761491)) (lf 141303419363505)) (node (node (lf 10035244958226898321416) (lf 13422362691) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 7969786150348663422988) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 10537312397) (lf 1008901980485435408) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1153022671488221232) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 3288637449) (lf 9371954881531346681884) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 1130500274499485732) (lf 57730333745161) (lf 57730333745161)) (lf 7449960491) (lf 3482023))) (node (node (node (lf 109960357789828) (lf 819750800632234030) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477585) (lf 819750793988456494) (lf 4362477585) (lf 4362477585)) (node (lf 16443285653) (lf 6789068426640514777096) (lf 16443285653) (lf 16443285653)) (lf 16577880243)) (node (node (lf 99516339626117) (lf 1080981565829988387) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 7969669061156398088212) (lf 6241755165) (lf 6241755165)) (lf 141304291885296)) (node (node (lf 15033680028) (lf 524304) (lf 15033680028) (lf 15033680028)) (node (lf 12819226783) (lf 1130480481410842632) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 8560181064089500958776) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 15772016811) (lf 1080950779504230430) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 1130511270421233712) (lf 15638012041) (lf 15638012041)) (lf 68726792233005) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p23749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a2763c2e106993b1602c807e9d8716e47614e13832a0be470940c38216030a0e2c195038a070c17082429d4b065475243ab872a15fc1d54ebf8e7a0e2223ec3971d7d11b623e846c9d871b9c35a41c780ca065417c81c6877716941dd4ebd832a3af2760c0cb00453afe24883bc8fdb065417587ec9d7b0ba43f64ea58b823a9275dc5e309e51fc610e834c8953191471944a38952128a1f5c06707d511a623484f28883110427947ef873e019c25583c88fab176c31687d50fe21fbc3534e378a2e38da753c15502f93a162c2868a8ed71fc43ea4207840e160c2098eb08ea705bc092472d900e1dac19c472b9d4e16aa38bc1950fd9122e01c807e890f121c26f848a81831e3c3f8872d01811c362d78057031a0e5c04482371d0a1c5c389870d0ede1ea43fc87910ea61cac1de81b50226030275cc03900f93a9e0628e7f0f1d1e063c087f900ae3a9a75bc03700f93ad601b807e88570e74021842a9d670bb419042b5846218b210ac21502be05f4191832106f60ad41a64eb18bb6180273ec15f02f90fae2da839f07d639f2757c2491c5910ae21583b68947128c2794ead8a5213ca755c395075516ae2d583ba9d53013c74b47bb8cf60d3217bc2f105ee0d323c3c7f90f76156210bc2170c391c5638a87869d471a9c3f087eb8fee1faa1f2c5b507ca3a8a753c78d1cb5085601f815f011a08540574ea585d60712751c58d0ba93a861ca802907553a7e0ff834c9d3b00a425a4e9b8b6e38ba74cc19503893a5e1cb85ad091e0ef274ac45f096d3a4e16883209d2308541a64e8f9bf21e32746c171069912d61ca8585075512ce25984e509693a2e22f84b0860716b424a83bc86030c0419d83029d1300dc0454e878b161752742c0510112001a741c03b1d03017c0414e7f8fe21cb273ec49f079139ee0068009024539e60a586c10a2e0ddc3718dc902d537de29483bf09591fb60348df68d4b156435287bb0ff21fb273bc52f0c661bb2700c3811c0139d60958acb06be28ba095c355069e0d4451b4127825600540934e738626188a738c19300820692311c3191591187e311855d0c3d39be35f84fd0136390c2ff82111cdb1ffc3adc7df0eb51d763be875c9cd7166c0d6446d88da13ca734c37905f5399e08182ca8117022c05946bd8d8a1b0c38046b98d72159c35e480b832a071e2e081c68feb0b7c40587698fea1da2732c6b70d6a0be42574e6385da12ba341c4610d0539863c687e38ff21f8a72fc19703f2008a72ec0170aed396e2d783bb872e0eea72cc39700ae0ef23f3c7d70fcd395e14a834c9cab06542de85768fb71afc3ed4e538aee1b1c33e84f28ff716c42e8471b8ff61c6c3d6853a9ca30d4c1c643a9872a0ea23c5c7f70f151b3635f86cc9c9f016c03f4e4d8d7e0d6c3664217842e0d32725c6970dad02de29983830de102d605a800b016d1346268853a9c931b1429586b10ddd391e0a5836f021a05aa713c3671c4d3916349868d0aed390e1af85ff0da139061aa84f90a2a38fe29e84d1871e10763d987b50ef1106620c84d1083938f627e85f50fb538ee38e874a8db3143c36c4e398d861b5c36c86790b2215da043c1930076166416081aa810b021c00480848e1f001c387870c9c6f14f43728e359b8e1eaa39cc7f50e7138ce1c086f29c63163c2e94e2f832a0ba40e2447b8ce60a32235c46b08f613ca716c1950b6e070a38cc2f90e31093e047824f01a938ae14e834c9c530a5417e4e2786aa0e3a712c39313a6388e04d89b48de71b143794e2188be13ca70fc50909e51fa631687c50fa31fdc3e847158e2a1fa221ac42f086a12942794e1d8b3601241db4e1b8f521e1a3a8c16f0246006c06a47198cf21aea0a9c7190ea1024e0a980928487091c121834c9c2f16ec2e182569c1710e470b47479c161d1a70cc62504b51c963a387250f5614f270bc43704b5385636281c70b7a17043794e138b820712708c0ef0245383e07581229c1b034c12d4e0b900e1eaa704c10101f6008a703c0d31c0b07dc12d4e039be614f2700c6c50a5e19143784dff832a170c0e347298fe21ca23e5c7f10f9537f62828dfb8d861b626fcc7f90f0137de2e181c48f3b201c3ce4df58e6a1eb23acc7fd0eb137ce6e787ac8f431ed43d0479f8dea2cc238ec71d0f3d370e3c087f90f8d20162ac8dc30f911f762f0861a8fb31f6432945d983ee095a2ebc5d70ab617623a1c74310011f6640288070fb11c7e38f87dc9bbf0d746ef4df1860a37be1a0825e9bdb065c0cc834c9bd707dc1154de98d86185c36d47b98d7e1ee26eac3651ba9379e6eb838c9bcb1c7c39980e08e7b1dcc39ac7fd0e790e2e6eb838a8e431c8439a4de38ee61d8e3fe87629bc30e841d184f29bbf14042fb86d09bbb0a546edc1f7069937660a4850102b5375e6e787729bab0a4c16f47b98a021b3a3bdcdbf07211c8e391877a8e171c2c3dc85588ec31f7c3b04dd384821f643afc8070ebd374622f84848fb7194c36887db1b9f1ff43fd4dcd8ee2372e40387469b9320343a7c7b50e9d371e40388049b8b02541154dc38fee1ee26e0c38f1b7f201440387709b7b0d9c1a9814904ca0e3c04b877902ba1d0e39087428a831cf43fe873087270e4c52d809912a10e4e04b809f13250e461c98325072114fe2a084cd0a7d36ee1878365072136e62f5834709e5) (q (ReplayFast.packedGroup 6 0x70a3bec1a90e1b084c1a645858056332c2c28d3f03ce07340ef81e31b6608566a88d6d1b1a3a6c691802b1996318462f812d042a342a2c2c02b19961df46c685851aa2076c0e9870c8efb00ac66581e903de1c366b68db3043e0eaa2c2c02b1996318462f870d0b0a35b2386c21f035239c42ad855d05660714121801303820804172834c8b0b07b46d9858f1d3606ac69182bf096704b4685402b9e2200aa200c0371d9d0fbe2cc81aa8757163c0d440c18b0a00cc3c0402d88be3ab2015c02d005635b40608d3f03bb00ec76a40c183c207240ee8db31aa23a6c6c6402d8182369c02f802d0f0903060608dad010a00ac6b683ff1b660eac0ea8d5087570f2c691849119f601441ff8db30b4a0ef43c68df900ba0fd46cf877d1d72342a060c02d1baa3392016cd231b5a00b467d80c107550fb601d807e875701641f740c19b5a348c0168cfb00b20f2c1f48ecd07fe369c6cf8db300aa124401785a51cde0eaa016cd231b5a00ac6b6808901b210041e5802d02ce0fb475c8051005635b402f805d1b4e354424885af046e03041de43ed87da348a085c5b70b1e3a640e181ab1bba06a2016c401079600ac6b680d91a4636b41f48da70966124409b893d1b1a04c40858d0b005a1c347688d50805b00e4016802f1a7e367c15f847d8b3606aa200c02b1ada036405c80951a4636b423e84011a461e4425f89988f23261c087893a88fb36b423e898d005635b477f833d06fe08ac25f894d12f209944ae447d9a4636b4200c4b300be0fbe03f803907db04c4685402b9da600ac7888dac80570fb46a8805d1d9a367c23e8d0b0f22339401583ef19f639946da84011b4e16ac3c68df907563aac6d985790b6e0ffc33885d28f230fbc67d83ed1aa239946da84011b4e16ac3c68df900ba11f4685803701020ffc1fe83f51b6636b43be8d9e8cbf166c0d4440187d202121f6c3ed1b660ffc04243f9843e06a21f6c3ed1b5a11f468581cf1a7e00ec76a81311a450fb6769847d1a1602141fc83ed0802367c6d38db3006615fc3c0447d810a11f41fe8dac88fb00e423e8ed51a4511f601c847d1b4e017c1f4807e88fb00e47678d5107de33ec02885af1e2602141e5847d0f221d5474983ef19f606d4118823d051a36d432f8db69e2704dc6c643ef80b20fbc7668d9e87df016403e8f131aa202141e58025007634fc2c381cf07de36ca3c0c7811d553c4e0428249089e0a32788c3fd01090fbe1f78eab0f02369a6eac0591d6d1e1675b8ce4806b00d47554473807601f2129c2531ba911a6239846888fb015423e47198b821c6225ac677096a1a9c3d387849e1f087477dc5e51df53c3629d87110f593c2e0af82ce9e130a743414f0783fe15da782c4bd13313c0e3e385cc9e030c4c4b54eff8a6205e277ec5e71df702341004dc39b86173277cc53503093bde25e8b689deb0dec0c24ef38cb61fea778c37d06993bbe32f828c9ddb1dd41c84dbf9b7e1b92775c155030d03f607e80f2818b14c41bd8178800f001c0624ee98b1a0eda773c5b30ba93a0601e8e809dc700cc25a4edb852e03ca764c05d01013a3e14d80f2800f39fc0034e6f9d1e0ef2732c05d1bbd392e3e285cc9c8714cc0bc4e3d8816024a6f8c3791be138562c983b69bbf092c6eac5bd038536e62e183c8900f16d41e442178b22085a386c0d90e191ff62e08e648ff31afc71e47f786be39ba3a8c0610ea11fce0ca8e148fbf1b246dc47d7873a3b8a3e1c05900f91f060328ec8840f19341034303872e0c0a3dfc6bf1c851ef63618e4a82b705240ad4169829605a20b6c14b02d91b4e35f86d2833f062c0cf415d829205720abc14902ad05660a48158874f0e541d347b5861237520b5c14b02d506d60c681b4877b0e5c1de46e18d821b82371c6c10dc51b7e36086de8f671afc6ef46cf8d7e1b3a368c6bf0da11b9636086e48efb0f6476d47458efa1d1239bc77d0e6d1d5e3da87568f531ed43d947998f6a1e62389c7a90e251e5e3ef87968f271f7c3c947338fbe1cca388c7fd0e210ce63fe83388f2b1ff43ca44dd900e13723b2c8070ec91e9e3eb87f283eb1fe40fa47278ff21c9a384c7f70e1115663e185588f4b1f042ac47a38f7e15623b6c7bd0ab113763d184dc8eaf1e9c26e47118f4a137219cc76d067107d63ab81f4800f1c4400347098e12001a389c713000d16ae02985aa9dcb016c75b4ea987aa3aa2735c1931cd51a0e36386829cef1b1473b4e5b80ae396a36cc6c30db138be0328e2e9c6316dc718424f80c6093a079c15101e508060cb82008ddb1b1437646ef8d8a1bba378c6c50de1070e0ca81c2838306540e04165829a05920d6c193035906ae0c981aa834f064c0d341a9832606a20dfc195037d17ae36485ea8daf1b0c36b43c9873e0f2214fc199053d06960c981a482f3053c0bc46db8d861b6a3dcc3610f710ede1ce83b69c27019470944a98a5e12a23f7c5bf0fdd3a6e0328e9a9d5f018c7574e4986fa392205bc6c5016d37fe0348dfe9c3b0e7470e4de98a1e37a2771c425076d3b8622f84ac9dbf01740ca824903853b7632585cc87570f641d54edb80660eaa76cc5e10c313b5e01c8ed580b601f2215c59308553b4e1e580849bbb0de46ee4ed180723b3e02e807c9d9303ac7644ecd807a01f23b7c05d1d491d563b787549d970dfc0c24ec985f2) (ReplayFast.packedGroup 6 0x5727c3c10d02d13e1630b86d89f0702640ae4e4381f2397a169c3831c8508fe19b836507120b4c11f462b8bb618aa74ec57f1b863a7276ec57b1db933b62848407005933ae6758ced039a31da7c0c10f022227e27bfc6d51efb152437e4f7b8c2202c272ec0191cb93de62bf83a89e9b0f8c7a64f7787c63dd2701ce030da13dd62118e1c9ecf01047b346638b12198a7b9c06709593bce0248ef29ee31f9c3454e858d620c1238ac7151d093d9e2ca822503513bce1108ef28b0b16642c24c639ece318a7b7c67103153db628f816c9ed714041b086d09ed337341c6478180d21e021c9c393126d3d9e0a6814f0a9e060a7b2c3f501093d8e22680848cc7198c2e84f618c6e095a7afc14d029e06024b0c9611eba2524134897c9ebb0994138894e92c3250c4b0827b12b13d6e1fd84809eb301142444f25808a3c927abc0110aed3d5602783bc9ea7178472a4f51829a053c0be4f4d8b263d327a7c59307e23d3621183b687ef0fdc2ea4e1b8112036405147cf8f9e386c1d44f4b873e11127a4c36907191ef628587bc9e8f027c0ae4f458b2616442404f4386ca0b6c1c68f418ed21dd279fc197032a095279ec4fb19c93cee08b811d00453ce622f84c509053c961628f248d1f1a3c34a85769e6f09dc79ac07501c92c9628a851716493cce27d8f291bea14f23a3c7470a7d3cc629f80e10e6f1cdc3db4f2f81560592796c4eb09ce12c2795c7470a7539e622f8529077e13146fb84af0d3a042473c4f2986ba025c0ae4f2787061c126abcd531aae0f6c65047578d7e1d5a791c4fd0ffe1b4a69dc5131bf534ae1a882651e45324e6498d3b03b634aa792c59903590976322825984ba0cf412c47bf89ee1c6c3df4f2383e60842790c6f90c6a3c823abc7570da13c861c086f09e3f17040e04f1d83e6099c3fb4f1b88ca03ca78cc063037d3c5e3138f1586ee147c3724f13881e024a779c5950351354607a8d509ddf13f436840ed8cfe03b270cc0b91c313b4669a8d6f034f16540d3476786721d9c16d4ecd8b32165436d46d38bfe13f43694e6989fa1efa3d2c1b71cd11c4e38987a48c0b182c30285769d5b0dac3714e938b2218623d0c7a1093139fe31386e49cdf0a5416547578eae2002716cdd70da11e663cc84149b5b14146d64e0f8b7a07026eacdc70dc936de14d8db588c603ca6d9c1cd1a8936b637d8d229b4f089c6cfc595035536361b085010bda1b426b6c45f095d354634282ca9a7f189c3ec4d238c1e37ea685c0671c1d1f663ec86e499f71a8c5b44ce581ee056a665c4d50835318623384f298bf1a8c3714987882e1e5c3a047a18f4220323ccc799100125762cc81a68fff1ffc3cb841a929b1214240893d808e385249dc5910d3615b430c41a5808a06923fdc1090d3a0bfa3ebc16d01c21e16399874c8cb300ec0d440ed81da0a7a2e9c6590ba51c3e2cd83f105cd094e0318252805701040d44015802a00ac6d944b38a960612015c4b31aa200ac0ed8cca802b00ac66584b31aa200540e68d3e802b00542c7870f1de635b2387c02b199612cc0e98d50896700ac66587851b661f5c6c68e9b1a4612cc3c28db30fae36343878d6d0056332c0e281df1a7d071602281c48faf00ac665870f03d235b201ac58700691e4633d829e8f1f0bbc1a647858056332c38781ed1ad91df60228599058a06aa395c20106991c3e00a85bd0056332c6308c5f0496070c0e080130e1e196c6d981ef03ce363469f82e505c20d3410987278bce0802387c015049616f40e0870f0aba191c297837d1dde1bba387c015049616f40e18009038200ac6658c6118be1c3c6d981ef03ce363469f82e505c21df2387c7fb0029161616081aa8883152c0c3443f87c60b9a1f5c58d07e60b9e02187d6842b10fc22041c58b1e030e15f81aa80e310242f5404d852a0bfa00acdb50056332c00a80711b66030c0268ce5008234fc0e681df03c60852061c1c5018635b20e2c3cb0056332c0e981df1aa234fc2db858f0ba901360388db30056332c0268d6d03a607a40ef8d511b1a34fc74d80450966348a026c0711b6600240158ccb009a35440e68d3f008a342c0158ccb0ce2062c09d8dac83170fec2eb404d8056332c7578e2d19f608c4026808901ae1cac6d385b70056332c6308c5f0316348c09981c51b19062e0158ccb1d360fac6c6813f1b5901c6004802b1996076c0f781ed03ce35446c68d6d1a7e012402280411b3e342c67283dd00e2369c027818b1a460ba40df8231049233ec04480d70e55062e015812d199501c60158ccb03de36340ed8d511d7a04b469140159b6a161467280710029030e1e580a18ce2175a038c02b00f6332a00ac02b1996009c6308c5f00e201d400a8db3014234fc0c581cd03be078c6a88d6d1b1a16dc7578e9b19f6348c044812d026a342c6d684771b3e0e540e280691b4e16ac3c6878f0e1e39fc06140a18056332c6308c5f0b1e06ac0d480a11a46042c6a881d703a636346b6821305cd042e032810a85cf02846918c6118be0acc1a682e7064102860158ccb026604b46c682bf1a1500560158ccb00ea009c6308c5f03b607bc0f681e71aa236346b68d3f0f0a0054034806500c6369c6918cfb025a02242d58d0b0f1a0afc39381a5020e080c0aa80a08f0b07142ad81ab03520acc1098243069a0b940df47818b86))) (q (ReplayFast.packedGroup 6 0x328a5a1c29506aa05345a186c506fa0d342868fbf0206059459b821909fa406c1664fe786fa0cda109c3210425392e28f8e4696af1c2c7254213842601d436e8b050e0232c45ab8d4b1fd62ac2109c2a102c209fc58282130642021403a8ca084270c841094c95992a073c6644213960a0a840b08185010a061c03a8cb10e0219bc6578b8b029a0e0c7078c99039e323c109821f069a0ae47f3505d86ca0c3c1c6505b9bb21ee47fec0f51ff941661a082cca0af0d5436750558d621bca829c6330de5414626c86e2a09f1dc41c84faf829a3ebc1a64e0d8c6e3832370cce101ae33da11dc23b0dc141361948388a06b190471950038c8218ec8014d2b9a560d443ac903495f72bec7c1504b9bc238e2783c4a91e0e170412b4d5d9ab61b6c34786411aba3f6c32585b31ab141260cd82c8a08f0e0432082570b823f6a822c3810a6637842bb80c70c82097a821c69d0951383e1c18533038f383c0e38fda866f18cc19b50418dea2dca81fc60d0db140f61a98f82a077010c24150399f92203a81bcdc902d51fee7c487fb02d5137e26f84eb085940d63b9838ea06706648024e199e2a38647b650318e0e1fca805c645201540be05c8efea05b1b240fd834c9fdb147c7f6502b8e42038a33ec0ad0cf91fce5828d5e866f14bc37842dd819e1fca11dc33704760b72814c37302d93b066e786d081a30344760502782a20a5c6ed50238a020d84811815a818f0334063502581fe3cba811c7430f7140863ad8740a03f3a447eb501d82060b1a80dc6850d9d40661d68f38a02719dc38a4fd38a1a37827d7c2191f5d3f2e07c80ff00452c161878b049ad737340b44161889e058257dc73d071d285e50b8b6706d23e54375cdcd071d1b366e6816c82c31b3456f8b7520261c1c7e9870702c22dc4557828d06aa2a0c1c787731b9e3bbc6af844715f51ba61a082b9044d05867e586e90dd61c1c55786c50d562dc40b0828b155e403c3ee85950b1235aa0b0c2951ebe37b41a681fb051a058227ac6990aed05862dc8f5f06aa061c0b084f510061c8c7138ab082c30b2416581a302c237842bb44f58d0a1b3c27a8de10aee068c2c58d6a9f971c1c7e550178206061a3f9c0c90045071e0e387f300c60b4a557c26f050a2aba80ac1b11a852bee1878afaa0273e6c5ba501186820b22063c0c700453d2e1d08f4aa01f35bc2fb8a688e2b1c54771500d85920b2c02281a89ad734d46af81e51ad528fe1878a3e87e30fc4216500b87023f6c0fb80d31f3e4026709825ea00f040c2868165044a0b3a2f5c40d0bd5401614b8022a007376c6f682990aed19f62888164881314446f68de10aee0a6433e834d081213ca800c09502c93ffe7b382cc9ffb1a141664ff78e7205127e7c6af1f9d1c8639087788d9b2dd456f844f0d993c1e12b8ff704b5102e0a682951e0d1026204840b04013c1e1c086c50d5e1aac6f68f0706993fee148834105ba06bc12f4ff9956229a45ac81f31f612896137827914490eae02083aa95070d9c5414ff780c63a627fac73d07213fce13c8b5a9fe30a5c07c8db495070d945414e05870238127f7c29906993fb605f816c9fd706c45824fe98abe156c35d4fe78a1a05927f2c34d1bda07ec2bb4fdf9ed2391a759cde11cbd1c363e2878b0b550ace159870c8037006c0944e4380b20b4a366c6cd16512d5e02e81be8d9b2d5c3838fe50bda0d54183827f07221dcc6e786cd0da21a1427a8f5f0d8a0c840c38185052a0df42998f8f069a3784759821b02f20b3406780ff1c852d5e1aa83070e0e3f7c7f083910ee6373c700828b1ade2d5c77785f7088e29625abcfe114ce2d6c2238b569fcb3d7c2f3ce010d8a0c840c2829506fa14cc7c780b7069a3acc2f381791fc7023c1004fe1850a09e45334fdf84fe38041468321030a0df42998f8f1d6605e40678075194e3adc03e81a1045d3f76159834c9fb714cc1c186f29fb31a2c3f387a29faf040c0b24fd58c8215da7e9c0b703093f461378e269f9f1aac2bb4fcd9f1606127d8c5ff1f613f2e7c781849f931c8c1c64fc78c4a194a7e2c0ad04553f0e05f8f8696b70d5473487f710060cc4391838e93bf1cd42848b5b1f0614344ef4fc186f60d321fcc04107f13efe08180ad02c93bbe2fa8eee9f7b09fc7db4fbb8f6614043a18f289f73040c1674fb786320e427dac5f71add3ece117822d03ee0a327d8c09b04213ebe0af82c69f470a1c0d18f3783ee08a2318c09b1e6d18be31786310aed38de3608e369d3b0f7c74e4e7f86ea39fa76ec5a11db93d761378f5c87ef16341fb4ce586b233923a9c0610ea507d60c781f49e8f0d747a34f898a3e3e8a62fc37118bd39361b08f888da70d7c369471989421c62181c05506050e2e1c58e4c9f3f14c47cf465f8092197a7d6c5130dad36e60348db89cd701247354fab86ee372c6e3851f1f4605ac34e810909613ea627b853c9e8f13fc7a34ebf89fe3afc7a34fa78a9e11627d2c10102c93e8e1bb86e29aa30d8428087351b9e056c6a887b898bf146c62f4fa18a4a0df43774f8389fe3e0a7cfc37f01a605e27cec5170a753e6e3838e009f33138c0b24bad8a2a13ec29d4bab975a2eac2794f97823e03123c2c16d0f0a038a7cac51d021e05aa7c9c4bd0a7d3e4629d8e350dc53e3e29983830ddd3e3620e853c9f1718cc05b4f898a02) (q (ReplayFast.packedGroup 6 0x29ac0318a25030e3c2c0c280b70516291c59387dd0b2216547dc4b2796563ed45934f0b9f9a29ae3de8a6a983b0dec17e4ba3881e1112535cb75030e2ac45358063144a29a4594835103e60dd43608faf0ee2399c14882950e5a2c1460e4a918eb22a441068ba303363c2a536c067025129ae5ba8b7300c628945588a6b1f820a2c5b885f714da16446b74fc18d0a07cc3698fbf88962d626dac2dd052e36d2536c5f70c4e35bc3ee8d7094d71a145238a6b14da0d5471387710ee6371c6e786cf099a13f473f8a590896299a759c2951f812a463ac8eb3067128965128fbf15214026164834d033607c41074feb8e9a1ccc03a80e28c1b143c3064fbf84de099c523460d8c1a1b6a7d8d02104213ebe1b5838e84770db46e3876504761cb2759c291209208320a0c075028139b61b6872c9c87375c1c74ddb9bae1ee26d9c2951fd51b4e1af86d31cda3ec2645c06314d12c1e1b68375160d02462788091081a1caa0f2cc991916079464d4d3389da138c2414d258b62420259bc73d0719150631c908e8577150407242b984fe0a0c59342258e2e11120b0c1611a6636cc652421b817203820b0d09703b6079c692407982e6046c08a8eb280c7018c03c86c306423d7c0c38185052a0dec1a68161043a3f5a0b0c079030e144c850406380c601e43618f5f030e061428982251bda086c0fb8287204e376c84a82990e0a14cc6f082b90db61854304822102c215dc1678fdb0b8203fc82242b98d86144c2998de11bb6409c0fb8ded0d2a0af40b081651fb602a4063900905a506ee7898643004606ec12f421b80f2061c289821b00c5089603c81870a260614031837f0437428c146406380c601e4361909d1ebe061c0c28ddb1bda144c10d82bd0576059411285311bc108963618513044a18240fb901b204e031c59b868f03760952031d09d213e01e43618f5f030e144c10d82250c1e1b547df8079213a3d7c0c3821b0d86144c11286d520fe06140319072844b08947d78341057608a2112c22f058a059210dc5130d861b6c10d8341044a390c16742258572089210dc34d04360b2283fd07f00f2061c84f8d3b0c1e3efa825c6c31f1e02dc29985b9209541fe84e909f1522018c83f50a586322ca284ec185213a429479350a781ae328283fd07f15d5429603c81870a26428e30790a18d2e1b6a84fc27f04da2a4284ec33d067601e40c385131f5a34ec84e8e43058d42761628225844a05923f8c6c30a263eb469d82c3056e1fc40b2509b8586059202cced500b201f284ccca71a8e073469a5097991a073c64b501b8342406a84acf850d8605342898fad1a7618241118217057a0592849c5bd0c8d424629786f10dde18e47e7508f8c7e1a3a2afc5b30abe1ada0acc09902b1423605280929f070d847c1508b83d207b40e98d489fef3fdc3a5505b86c2376281bc4e902f1400e76a8b9e9f330ddc28f90371e293c66069825e9c87057c1134c77852a0bea4fec05b1c85231e1b0905a8dc3329c681812d1a1d0bfe0988c828383086c1a641bf8dc2329a031cf99037e06140318295118a231c0e185c120060bfa0dfca9104da07040df8f190b6e019463b80bf1dfe27f2839c29505f623144639072a1130b7477f5087a0622e2c0f58b9299eb19b42e84c7798ee33d4678503197122ff40f78c0480c7018c8185085880e1112841c4f108893e6602e8f9899eb07bc67a50818b661bca83fc1b10622350a7ccceb91d6e01f40d082c70682089a64acc95193d0ace159821f057e3e6239dc7330e7541f660f8c5903de2e7a83dc34d09e2024a83cc5c100c6070a83bc3ff0bad41d628e837718be044c81b4dc986e6084a2afc55f0ba117ae03a8dc883f707ec2f550738236400e08a9003030d40c60328efea007053c8018e5f00460d3405284f102de024a801c1a101fe0b1a03cc079165137260d88311193133ce6c48d1f0266331259bc0a9166d337e0328dde994700340944b438372095a59bc15f014a40141634aaf99be328c06b8cf28427189c7f68dc91e2901e603c8b7282c30e048014079842601e40b086dd0e062abc0c3814d06420de46ee84e9030a01d45cf8fd701523b943e1817882c301e410986dd0e062abc0c38319030a2cdc7eb8ee51f3d01e68188307042609fc1c887731b9e0a840b08085155e061c0a68707064237745a18079173d41be40187231f6d40c61508161042602143838319166f01d46584aaf86aa084c0c38aaf20620dac1c787730eee373c3998b711dde41bc59b807720e311ec072506f9dde111c5ac506d80ea329a835c51b1cfd41a609d8d889f7f0a3418c8d5e966f14347df8b36a0630c641508161010a084c1468aaf030e0e443b98dcf20621c1c5a18077194d419e3838d5ea063084c557828d206141962888fbea0630c848185063850e07dc706506186fe376a7d1c60b1f45084e109828720bf07dc80fc1851c1b0dfc706501b8152089a7f5c11f05fd3a4608682de8427084c5b9447b812a3f5a109c27f08f61b741098295030e1c0422780851dea053403a8b9f194e3a447ebc50d1fad277e08181651dca3adc02cc0591dfd11ee13f831907221dcc6e782a102c20214109829504fe0d540c3814d00ea2d0c23d8a170e0206146538b9f13be0dec80f4a178a520df4358905288f7132c50b8b7516ce0dec19b84bf08f6) (ReplayFast.packedGroup 6 0x4156286802c846708cc16d4e538b7e394a824c74b0ed23a427e2c6111f893a46149830b1d210a8e0548164841f1d6419c82a3041d411618a8ff519c91ed618487b4a083165430c5039803a005c06a50378c1218547e7502587061b140a78ded204940be18582dea04b37ec304904aa043053c676501f8a5e15dc7e7863f0de52ac61b08ab0a01f1a04232829ea01b132c2434a3f86ee28fa7a1c2931e850aa615486e49ff30a143fc4f4386123d0a7f0c50b1bf53f261378afb86a62bea157c29306120aba407c35b1ddd0aa61b082a890130c5459b8ce48553202440782a91f913f5621d8efe9f7f04443fa4ca399461dc27b6cdcb1b8e2a0c78a80b91ed93e0e18a8b289edb189412f46798cf21ada7a0c1b904bd3cfe1be90549e4b16d42bb4f078dea3e2a71ed02f01bd0aa61b082a884a3118c230829e811f094404747f586e21a8c3fa8c5e9c330bbc12a4e058c8a38126f1cce11ce234d2651cdcb15051f766e58dc70fba0d046514dd9807201626aeccb11d72341a3dac7b51e820e226adcf9f19e3384c3d24cdd86ca0e32651c3771c312ac67c187431ddd299e0318ade88f70dfc23d464181de0a7a23ec04908f90aa639a8dcf1bb20aa43dc42af8712378c157463b845608a4205c04107dd102600e800f01610b3e1d1839d090100fe020803f058d0af666e90a719e1082e31d8fd482ef329c65180b280c72dcc0c3814d04161b0c204818506fe37b42898e3d00c60a5438285331bc20af436d8f0702ca03fc07c8177201e046c16942bd829a1b0c28985331bc20dfc14a86431bda1a54347840b0c823f6a031c20b16e610240c380631c7a3f5c28982bd0db60a3c0c2837f15623c1a15ec249051e3efc0a686c3030a0dfc6f685130daa1c1419085331bc20b3c0b28d5b057a299c3218d5c859f053436185130a663784147837f1bda0b3a783c15f1ffd38f65b9820b030e144c71e8b06859f144c3fd8f07059e1b6a783c29906820cec34a87050c7a3c1a77dc2cb008a0b2274dc5b904b105de0bb8de1018d0b3e0af8f67059d356e0b28f251ab538f634b820a994f004c00480b296e71ef41054b058a3e0ddc0b54aeb8d2e142c36d4a8386ee3db252cc509085a13ac2444a3f871a37347254249960a0c445754225844a097a121c14f06f20ba41249037048523ae0ec8c9e841701d40c3820b04c2429451f8b288da714cc0698f9f0c8a12a42f3d085088e1fba0fec1fd014e38f2105c07500c61b4c5b98f5f030a102410585e70e0e18d47ed82eb0f49082e3698b7300c63efc0c2840906f21c046538f9f11d601645418ee5007600f430f8ce11a6a35846b7820b082629625b9c3210da528fe1c887770e6641c23d2c0d30f4923ae2258e0d01a63e7c31b81ff04b23a6c71786750ab6188243bc625017209623d2c63704b115b62b685650d751b4e5b98187147e3f842048379052a053403181850f4a1a147fc86c50a660d340f88efb10ee1b4c4754efb830a3bec3d2cf3f052a1e941bc814d059603fc07c815f201e1584806500f8046031c0fe907a9e7f0de40ca8f3f02de31da804c70118151e9608d87a49ff31c047f7d0a51abd3f860318fbf84fe09dc5234b2b8e06357a51fcb2b1652018c7f08a3f0e0e3efa51fca3f20cd2cae5958341203e10227e0c5c10d752cae59581869f7f2c1413c8d5e9f7340e43724f2983fa3c4a77dc4a90d32102a12bc197032a095a74fc40d0059356e6ad8d2f0416337230dc5950c35190e3648e9e8c7b18f432185769917117c2628509075a12025d2c11b022a008a558c34108f7034c7cf847b00ca095216bc3710a3e3e2416b816a93bf1b1c7f74727807e010416745bd84ee0a0c533447b84b609542de8e98811f023c3934409830e3f5c4ef86c3030a10241c18187029a2e9414a834d00c6144c77d90a0881306144ef81870a26053403186c3081211ec14a837b069a2ac43828f29160f199c36d4ab18a2634ec7d68efb213511ee6458ab1160e277c0c3851300c628945948f290db617b423d8d2a9e531a5c4ef4bfb8a26053469d904b0bc202da4efcb7300c6061c2048a25029a0c1c4ef85e70e0e2ca41aa83910ee61d642258ff893bf018c0c38185174a0a24512870120da14341bd89de93fb27f407f803702c927f64fe807e97f314448124ba586421022548ceb91d6e0592541c44701091fde39a8f2888131fdc0c38ba5030e06140a687f70d862a441c1806308121bd41458a250a2629a47dc86db0bda2ca41a88a831e162c143b98bf917f61d648048291067207cc5584b5988be122424284c508552a460c387f7174a2ac40c384090fee018c5128c8b03e61c145838b2906a23c2c58287731f721834548809b16b13ee634b87f6947f28fc5234f0b86a20e3a5d2c2950d2e399a3fbc4090e0e3c2c20487f720812a463ac820d03362a44167815f17491fde5588063144a322c0f987f71f7d3ed608887a091d705346f0851111d53c2e38084089657018c535c7fb1fad1f7628f83770fb91fee0af87f3964e00ac16347dd9b96371c3fd4409830e053453586c50812144c69d8185070602dc6f685e1209510265b98187165629ac0318185016e3e3c2dc83830a661b140a6863908121f7414a8103164d1f763ee8063144a3c2c14587f29657018c5128f0b0516187c8078b70964f0b1c2cc82ca8fbb)))) (q (q (ReplayFast.packedGroup 6 0x378e28b836b06a238fa6ecc51706d638fa6ebc53f0d0710741c8429985321a0a6adc1931ab536d628986da9b470dac71b4c6198c240c207ec46301f9366603b81449b27053c7594d5d801a14d46ae4d918c1e2baa6aec66715d61c02630d08703d207b4609472798c21c9a6a4cd491b320f446d14d5b832e08a26abcd49196a32f61e78cbc9a930f5c1ee8d929a8b0d547d7456f8ade25da69bc6a3164134d61a98351136934ae1b5801a9a5337cc3674ca592aa2594132898299371a3c36d4c918a2e3e42630d08b18c207540f58c9898c3422c64d81d1195d30260a687010d7a144c2794bfb852a0df417d40fd852e03f232cc5950cb12e8e1b4838e93ab13e427d84f713a927f627c84f7132925be25e84c116790b1632f8483058a1202238c47118c1235628c8f2b02d51b361b486cc910700ec76248218d8a0a54778479f82de03ca0f2c79f110620840e781e703c9220e3cf81ef03b20792410cc8f03b6349a3cfc79f1042072c0f181e4904335240e68cae8f3f34dc69481d719211c9e3938d431a8a07bc64b47278e4e32940ec8ca08e4f076c0eb8d588d57372c827400d801a167629a81868adf256c132894a89eb13e427b8a0e895713e482b40ff88be00b421784ae8117022c07f440589f213dc58c42ed9b96391a15bc14d1bda40141a642638f5214f20e3cdd7072103fe1318a2104ee2562045c27f01fd006e1aa8e4320ad003677c814d0c6614bc362853507063f6c6f6800d0116071c081850d0cfa378415b82d300363fa4176844f076e1fbc241831189d61112176c44f09950ade0b78db4838f0034362814d070637b43198fdb0a5e0a5435586af069a40b40a681031fae143410c8de109ea0b32048c7a90a7d022e534800d880a0c44362814d070637b437a800d052a0d3404580910c663f6c2978f4b104102460648fe30ade0b745d28ff081170a543198fdb17f229ac18382ed05a602e40458091072203fe1358275128502463b98dcf0f3d022e7eb809504fe0e446f28776801b112c29783830c663f6c362814d1bda022c7a582d30b3a14bc16986331fb6003400480ff025212ac25384a1088a138481d8164811702440458fd6812314bc1c181c7062218cc7ed86c5029a37b437a801101220adc35686a90e4d21be1a8835512a50ade0a6852f0ada3f8c4ef86bb10de34941448fd7012a010415b89a512ea264c4b1895106ca09942ff8d2a856f09fc0b0409187061b1404882b687c3130403b83e0856f0e0c07f86331fb60534362856d1fc60d3415b88831fad22fe8158390910714d4021844f20191e7e4d289931cd22542188c6331fb60c4414a879f1f3e0bb4535479f88961e7a410c2d3174a103c222844f0fdd0c4620283108bd712f459044058c663f6c3398d5a8623112c3198fdb0d8a05341c18ded0dea208420282d31fae022c18886ad0d5217ac393479f8f3e292c4bf8a951e3a2c5a393c14d1fae1434393802d0d3210342bb45eb87061b14048c0ff029a3f5c286845f008600b424482b701210c4620282d30dea25bc2978383038e0c84437831112de25fc29a8289089e132c7eb80430bd6288454582771aad21be7448fd6880b1bd4410852f070618cc7ed86c5029a37b43a884050b3b006c00980b31fad006e2558ba31e75004e009801a880b1bd44b788210a5e0e0c0e386c5029a37b43198fdb0016003400480ff02521ab435484ab088a1014270840d089e199c3368165040215dc4fe8095008601041a6859d0d0a0adc44185eb130225dc4378948910728845468a9710df17fc1af8f2290432354441886f117e3c74410426384da098c4a4496f94fe2bc44b78ae91e3a28e211cc373029608e25bacf470e7a3c2a15cc14f057205e25b9c50b1c8a1b5a11ccdcb0eca1cb40b4823905b52cae1b7904894cf166434d424f849e0bda06ad03901aa15da15cc205069901660c2805916e60ae41918fee8f6b1434241424d870605343628ded17f5016602c83830a6602dc7c78187029a1b14146828f03ee09341a6817916e60816179820485c70d943da40d59cba007c06a42498b0a16647ab420581de19fc14f411382261fd202ccb7514ce061410281871ebe018c17186c30a263eb469d85910c1201640fb837f069a37b433d837f0a623e7c0698de101de15dc31e8f41053d01660c382e3057208142898063051a09241bd805920d9092618d82491abd016602c8dd905450b8e0c38f5f040a018c595807506fe07dc7cf82e30636092460f8cb1069a01646ec80ef0076341c3c88c0885c73e7c1bf81f71a6a2e7c1a682e3062e32c269acf9f0236034c1bf81f700b237647728011001e00ec0b2822d09c60d3414e82e305de097c31e85911f063574604cd3905563642595c18705720814031828d18120dec18d82491655302614682b9181241b402c8dd9015200ec681822f1a6a089c15585e51d2635ca604c67d1bb241b2534c50d14b302a47d2495d80ca38423c2c0bf0f0916f61ba8fec840b018c56f8b29069e16f41b5838f0ee60a3c3608063040a29a23eec3790fb90816604819d1a6a3b446f1895d034a08146b98d03054a0ce20d3cd3512ba069c7388e6b034a2962847c23d1a8d0ac61a782b0a103101c83fc46d085941ee2948faaa0e705346765071823e3e7a828c223051508ee6e386c120a208ea833c3550da1) (q (ReplayFast.packedGroup 6 0xfac04983d088731b2436186650c310fae76983cb0092387400280272076310c049c54901250eae2d885d2814713c42718221075610b2049c6c30d8a19b437e407b8a9e061a024c0270796175c02483eb004e0f2c2eb8ed3000a19b4853404989e2138c024865f0cca10b2024c3490c2219c41154027804e3b4c00283cb20522e4c61c865f08fa38741ea90650882413a013c0051da601241e58e1d004e01ec5c783d30a962e4203dc3d707be152c61b4049a0f22e3c1e78b8c804f00147698049171e0f3c0138b8c809300141ee83d71842009e32f847d20ca061a002c3cb000a3a0c049400580f642dc0248c2701463bcc62880050b02315423a80271889028e85b843f0cbd001602490b700f6309c81885bb18a613a41cf819309c61b24278834b0b36394c62b847717da167c32f82030796387423e8f7705ce31445d785db01463114013800518a9009e3be90aa800b009c0c68411054219dc00240a3809242dc03d8c270b360f2c1738f770cbe0d24051822a800b1a2c03b800481471b0c21c8c58800b1f843f2870b0e520014051404980f60f2c1ef85c90b9607b42e381ef03b601246128bff181a2f9c11090af1e9e1e0438b8db9185230bc616823104960b4424686770faa30aa024c39f07721b24278834b09d2138c0c980490cbe166c23e90311c3a080c23b8e53054216ec208909517ca2fd45f885851d622fcc3e686771ee110e62a486730e0d06d661289a118523c8c61a4093a16e2e4c2e481b50aae01ec5c681930b3611dc5c383cb08fa0a8485b8b9301261f343f381d90d162e2c1608b98836b064c03d8b8d0b3611dc5c3818d206216ec5cb84e9073e138c36484f10696394c5cd859f079601247bb8093172a1f2c2ed876d0cee2e643be8585171611d45c1813d1721024e81885bb172e3874208865f0406166c85b8b9306923ddc173822b172a422c758407b83261b1c364839f012615dc2dd859f09d2138c278834b1ca611dc03d83dd0afe0e541e58e83170e2e6c5cb8439170208f40da81d5171106d60c6908b04422e542ed862d0fa61e1c33b8b9903b23d3c5c540e78ce62e7a049c07b07b20f741e5804b8b3216542bf83950872024c025806700d2017c5c28b8717222e545cc8b810b4e10dc5cb85db047a039c8578b9a81cf063433b82d90ab21d540da40938b320e9427184ed1eb2156c1e48437087216642ca857f074a0e7c27884e9067e138c0c9808317222e545cc8b81172e127c24e864b0b42176c5c281791736014433b80e7085a024c228818481cf156c21c8083093e0cfc27481790b32039c22884e309da3ca40bf40e78d861b142a586fd173d024e5c08395069213c45bf8093005e104c044802311da039c389407ba16e01ec5c983cb1d0542de0c9858f1e4931e632e8c4288ef1b24363839f18f100062f880010f0d0b2e23b82caa16b1284859c6c70d8a170435a50af8d8e1b1485750b1879e3b8a857c5bf093a1ad2856c43718551c3e02483490e1d3d3e36386c30582299a387c70f1e9e08aa21fc59b215a10fc5d750ad869202547bb822aa15704ec5e450a98d861b1481550a787a2310a852c66d173d3c9636486c7073e3c92110c66b04413a862bf83dd1d41428e09f8139178d428609e8b82a13b04fc5f5509b82722f2a84bc413075142565f38be91eee2fba110c6c90d860882845c6c90d8619243258b950443088430d5087886e2e5a83cc3d707ba3082836c1331725413e62283d717210f4661a83d1173d412636186c51ef940ee81d8b91186e0f44612503ba0762e341ea8c20a0770f341ed8b8e80af303c02b8be4a0631b243638193073a166c2bb502b8a9e1bf2814cc39184e0f445c949a18afe15f461643ed80ba0fb24c8d029134217fc4c850298bf217dc4ca500d857e39c2802cdb9085e00b211cc369069e0a4c1c482390ee138661a08e189fe3107466e4fef8c4e38da72cc3690a3238fa701c35f0bee380a70fc4071c3d102e160840a9b2f39646cb8cc09fdb00e47274fe99fd2331409e8c829fd304fc09c8d089b2f365c1ed8da49f7f04dc6444e599cb233141e88d9a9cb30f341ea8cba8f9f04ec68343ab843e0eaa2d7c5af1cb1081e209802f0f9e081a245c05d0915098e28b82631d593ed62908d6c87170d3c13d85f707153e96086836f11a93e4628381649ba3140c2618dd09d773d1430c86c91d753dfe1498fbe9947328c1c84f5784f63c2a7a5c35504f617dc7168f0a9e83194c38f87b09e7b14d47af8cec9c6b3ed462f46079c6a14fa038c60700e1184e30986930db5031683c80c49e53057c244415989fe0562791c6671efd3c7e1ac8f3c9de3032c794475786aa1d5a75fc35d1d7d380e27c8e029dcb0dc453f415d86a605726eac5171baa14ea24fc49f19a12a261b5836706ca2a22760c35f0d9d2cde1aa8ec082bb2cdc0ae42cb88ea0b2a3a1c7431cd137161b48f949aa31cd46a88e4d06823712728c3691ca13b4605f90289d6714a4257431189ca0c42668c067079131e62e1857698e71214241869900860eda557caaf18e631e406e8cd09aff384c2564cab99520f3c6554d799af20f446bf470d8e1a3b72749cd4919793a2628b8e3e997b32d465e8cc298e7036406d8c729cd713ac270848484c7098c4064dd59baa1eaa721c5171d59379613a827f12a9031670980c51e3d) (ReplayFast.packedGroup 6 0x220c22986fd1885062e0608c39044207b460040c1844230042ca84390cca41dc5c781d317d2111c7184015832642dc00a8c510b2a088423b8c0517da074c02bc0831725005621b8057044230a462d85a10442020c5ca8029000a1b2436383450326070c0ed8bef0f02170c38b8e2f04920b4412182eb17ae317400a80c107ce311c24984b48183170c71784e909da36e425984b080af0d2419f805701822f8c0ed808300a503060ea81ed170e020e1f48e8280db0d2419f80579c161e0202ac5f10e1501262bf8ee30e2a37e42a98f02804f1b243619040804b00bc84b40038006009425c8048804b000c25c80928007001400180c1004a009c6088c4d03de07640f58b9117d6300c2e082211cca3b7c6238c490e1a2eda013c05500ae0ff406080270a921b0c36286fd0ce6318202bc0250006001436186c500aa15245a08b4b1692169427c85170a6e1eac3d68dc71b9e1b8c36f832506ea1b4432585db0fd23b7202ac0250182009c60f81d900ae41f2012c003004e315c62280c10d8e0cfc3628345004a156c35a86b709422f5417d805503162e4a02ac133182500ce330806c804b000c0138c570182304c62280250d921b1c019804500aa170485a8e5d17aa020c836405598262fb40eb8f11172500ce34281d0804b03040018027000a0cfc362834500aa309c6228c1318aa315c3be8bc90066069462885831d561dfc3c581a917da075c2d78b93091a00920d4c139035106963628f2318b1015636280550afe15ec0da405587a2030402a81a480af062c5fb40558efa16940608003000a077460d8c0d178600cc755877f0f16015c38c90b317a2123402a83bc80af16941dc8005067e1b141a2805717ca0ef40ed848d1716009635c802505f507760f781d903523c445c341a98efa062c5cd8b830e3204bc5c241a5983207bc0ec8b9903162fca060c0c1000606940d48c6e834b03040d281a98a921af20d2cf4f09c613b42448027000a1b1c36280c3057e06942bc855b0b2a0c7c35a82eb091a3c440d48c27172631445f680290b5e074c3c68c051bf2087c1d48413175d030600183b9000a1b1c27486c509da30946268f4f189603045e380c30ab61ad473186b681830ee436384ed0d8a13a43fe80c117d5000e00181dd057e0c8a0eec0031e9e074627184ed0911039e00285cc800315fc33b85cd0f8e37e43f18ea11d560e9c34480011729000e00186490b5a009c1dc80050776039c6228c110afe07642e68beb0f8a1e2c1818bd303a207bc1f68b9083a3077420140e781ce000c01381d10ce6092a0e8cc13180a31840e8818b17d9092e0138c5881cf0eec00180270afe19242d6800507d607640f785cd0f8a1e2c181824b01ce31821f5cc1f0ce62ff463081d507fa0fb45f2424b804a092a1ddcc0d186a009c61380030ce607ac5ff424b83162f3a001d0a9000501b636486c50496424a029cb9504422e22012c03b07fa393a001c0030b5a009c0028c59189e31ac61a857f00da31940128c0b0ca217343e2878b08760eec0298bbc804b01b463286c90d8a00942ad864704962fdc0ed8f11173d0096002802507f22ecc2098f790efe1e2c1818bdd07d60fec66f8bf687f7076c80143eb8d921b1c008803b1caa06a65cf81db17ed0096012802f0352087c5d9406d8afe001436486c31ece165411086190c362ecc6058411040600bc1d487830e52386c21d8bbc800701b485480030c9e192c605822118c9000e01380030ab601b48548c4f000a0fac7a78b4507fa41f21f5c5ad004e00144d08b450b9a0ff43e3907d1bf2030c6368c3521622f32061c04501850f460248c4a838730540f78b94831700ec1fe8ec880db009c0e18c448007009c36486c70326062c00185771cba01b40e183fb1e9e1df401383d118c20fac110909b18290f46008808280db064c36386c90aee00440d58e5d004e070c1fd806d07a2020c1f5c3eb17290f461fd82a1057e247400283d080db00141fd82a100da0afc48e83d187a2193c1108bc117fe404c60343fb8c962472036c02700da318411081ef18290fae1108c6081070ff404141c38d861b140e140038316009c36186c50b2a000c1e8864b03850f4636186c51efa3192001c0270b3216542bc85ad000a000c6288c2918ba17343e387c51bf21e2c85883030b562f2c5eb8bb901d601843a98473091a3d545ca40038316001400184c51689000e2cc85790316009c00286c30d8a000c0e1cf7d18b1000e2ed85ad072e1b142e687c50f161f4418185ab00061c2c33b8bd9177601841e8869f168e18ac1fe82311732070c0ed8bf287a32cec7aa83fd1731000e2d685cd0f8a1e2c00183ba831716b434e802707720e5c00284e909da311461284ad0afe062c2ca8599188e312c32585db0cee17343e389170f0d062e2bf80050d9213c436384e909c61b0c36284ed032615dc0c58c471ece088430c8bab18061044017864f1b860ea20c5c64b0bb6204c49289030d3e2d5a013c02707f60124049c4ed09c61202024c77d1a65009e01380050092088433880a30d8601d44c7898b130a17d47d38c648093175c33680490b6e2fdc0e98c0a8093163c00286c90d8e064c2bb80751045009e01383ff110613a41dc858f0756420a013c4e309da42940138f5b0bad009e3be818b1a6500161e580051da6009c0248e1d2076))) (q (q (ReplayFast.packedGroup 6 0x32540e681e71a9d0b3e3fb87ac85971c6c368424b8692092a0e9cd271a5e074c64740119226152c00841d183a224c2162c3190d050afe1b48f56856b0d9c1c742b39e8214fa125c001045109261928eee84872e7c0f38c58845714341674221827233fa10fc3551ddd081e1aa84d083db37146e68f4883d712f426841e980ea32220eec5390f2e1ec20ecc4bd1e5637120eac4bd021e23520e8c59d029a1b142978fd2838b10741c641c3801a0cda0dac6f51fcd06a61b98784834b3eb433486da833b067413a8d2e8317062c6bc8cae83230c541c6418f8c1e3cda0c6c39d07461ed20c5ccab07ae0f746bb4181873a0e8c34b850b0911039e382805880ff1b0c0a685131bc101ee39e815a80db0d5482e401f86d6324200cc661016d0046226806d003200442a7801f00f601fc4118075173d007e2a78011003e053442288230892236405880991761028e29084ae81271304489406d80220f2c00c807f073a0e7c04980a101460e741cf809300da0282051c66d1b2d02866a483d507be0f6c6ca40938142039c33680930145039e1ce839f1b2d030e29584f281270e7c1ce809301830f341e98cb681470e7c1ce8cbc814315842b483cb01420e741cf8d570b9e330a050c5610ad20f2c1cf80a1079a0f642e78cbe814315842b483cb073a32d41cf8cb307a6173c65b40939966021e1ec8cbe81073fc429f407b87420e8c2a3854309e501b61e585690ac2173a02bc7431e8d01560c781910671014e149902e809f02644c3404b86d60e32024c4bd121500ee34280f5204500ce1ff80a0805f0b9476340298ab6159430e402586be17dc27c86d0800b160c01240039bf634ec2828180800300cc000800500061df401490a321410006002800108fa000c160877d178600bc019cf65000100be09d8b8a800b00a4002854f189d001600080290cbe00bc001877d0052000423e82c11822001470e402f86921094211822b189e1b0c36286730df900161fa90a31721000e00080290006166c06184e309da1212001c029000240c423e82a1000a00cc1fa83f307c600bc5c58c1318223064607857d009e000c60d85c103b62f92017c00100660fcc1fa90310076170401781ef03b22e1a017c029005d00ee000803307e60fd4014802f18c20984014800108fa00cc1d683e307ea0d14733803b027e01ec627403b89d200a427684ad000240c42cf847d05421b0c0298b9917362e445c7857b0cee0e5c247868b16a224145b680550fc100ce000859b0cbe0d2436186c51eea0b9c1158085006641f4339902a806700047ba8085005240c42cf8005216e16c42d985b700662e2c6078c151822305c60d8be5072e176c754818d0f1a30642c086770f0d00ce1a2833f0b6616dc17e803309d213b42568b8717362e3c5c882d5091e2bca019c5b703ae4272017cc45027e2e4a014c029000211f41a282ca8053000432f870f000211f41a5833f0cbe0acc2204027810a2e7a00ac3611bce3daa001c6771d2e398434540018006000400a802700ae30e2013c58f216e2e3c1ff83ab004e30f200ac001002a000c0028029184230e41ca85830b1e00bc0e28f4f178a30fc771877f006633d462140338b3e16c42d985b7187a31045f485db0cee0634385402f8006303c0178003181e00540c986c70d92163c2bb8003184207a40eb8c0117d2028c75783f9176a2ea420980d7105100be2db81d717d100a601490b70002316433990a88053000485b8c0503a601b45f640018006000401490ad184100a60008029000600bc01d8c3d181e07ac0ec8032805f00bc01dc083210d00be001802f171d00a60008003005230f40248f4f0076024a019cc0100662fa2024c003010d00ee63c9049188500a60008015000a00a47a7843718ce00ec32490a918d500ee2bd803b03b62fc201dc71705a20bac63485a30cee173474e87c518921fac1f386a7091a36e2014c001086e07bc60b40018b8a000401d80e718c2005400080c101ce192c2d0803b0096062c6fc81ef002a15ec0028345181a00a40128f7900922e9a0c5c5a10c96176c3e981db03de06d45f2404b802a15ec0028f03171a00542bd800509c613b46fc802516fe0fe42cc804b09721202073c0c10076168400a864b0bb615ec00280e70f8e1f146fc87d103163d3c0da81a9171a2e640128ee316fe06945c141b5856a1e020d4cf4f1bf200542bd800503b62f9c5f980251dc62e845df81a5843e40320c5cb8900da076c5f140e7802a15ec07340c18076168400a864b0af6000c0028c2118022e3c0438dc3000a00945d4821f081639c461f82bf1dc62f12043c1ef181d0126208821f016a1fec738403b802a15ec001800509c613b40418c211802009c1fe8edd0f8e37e40128ba9043e0b1473840278076189427884e91d8a1112000c027010600040f68b8c8003009c00a864b0af617b40028207009207b45bf840b17320e542d0800500022e6c0ea87ed170d012e5c883e70095012613085c518c100be27184ed010e3c44240402780060054002857b1842081c5d481d503da2fa42008b8e802b000c0028015184230ec2ca82211802030461c818b171e00ec0d582a1004e30f432781eb181e021c15f8c3f00922f12013c18b171e19641018f67175200bc0608c390442300400286c30d8a195c01384111ef21e0c3948e1b176a) (ReplayFast.packedGroup 6 0x167e00a884b0b3e0da41b5836510c624cc33488b28b471a14327459f860e0d4c1c685a7106d12be49380151096158c00780210aea041c18383530332064c25786b10c5619642df44af860e12bc49641078d36041c6e84097812e0264438401590960054493862b002e008409285a30dbe1bac183830f0b3e22ba375c3530332064c37586fd10aa0d9c2dfc68f0b7e0e3237ec3530332064c1b48f490d1e16fe3b986850e6a416c07a82cc8b47008400b81250b7e1bac183859f0b451bae280835310ba0da40f68809113516fe0cb81930dd6416c72680f5012a1a8434287b910061c8c37e85bf0722098411346fd8042005c0928195060e2fec03688ae8dd71bac183803a8dd71d144018f6b0bda1cd43b98197032616fc1c88261045116fe2df836910b6214c13d81c70f6516fe2808353071a1dcc6e785bf03da216c7a588528d4306640c982cc8d3f18ac0be403b8332064c164803b058d16fe43a87b3120112be1b583530332064c280868f1ffa138a00ac84b06a615ac0c485750d6a1bac496836b102a249c483851b0b7e12bc1ce80150d1e1dc42c08dc70dca3ab42ed86a10d3e3f622dfc195060e16fc18046eb909624b4378839d0ee2371c37546f1861e22ba375c90718be22ba36fc5251e411b3634e8df68d131dc46e58dc70d111aa63378cb08d1f376c1c6462b829e18aa344ca8310ee3c52338ccc51a3e04b4684466986f606540cc811f1d091986383800d0e0119661b4836510ad195e27c853a8ca3416c327c0f51ba118f627d83588c5f1bdc7d6462b8d8a0e0c6f6461b8b42061a21fc097087d18161c085e1832a065c7b045d38942132a2e6c51302c916f62e685bd102e09ec41745cd903a232c13e886a8b47168c4488315114d17260ca819319b231c40e68cd48b8f32840e68d428b87185c6ad45bf832a005c0108199024a307409445bd84f20a1443c45bb916621a45ad88aa8b5f0c241c845ad905e02fc44345ab86d20dac43245a78ee61cd481e844911ed169641f809b108d1026007801d015e3e14204435986b220222d1c30b061e22520c7c287031d16860a686c31bd9167e2b581950aea066417d830106fa1ad22cdcf6d0ee1166636683908b2b1ac4254458f8d5a12ca2c2c6350de5160e4c8894b129e17d44a943eb84b60fac12a457f818232ca12bc25b04ae031a2becf6902d507fe1b4826f0dd63b42038c1ff00e115ee34b900715d515e627b8e588aef1ddc1c8457380ee051a2b4c4bd0a75159635686a9074d158625e8bac8ab31464768455386aa38b41c745498a2604047974541877e3aca274c36b0321032e0fb80a501963c4a271c35300f60e7225ac72101c912ce29586ec895f0dac24fc34f0a02202224ec6f70dad122e29285050dde0eac37844778c7e18e41d3447380b220b2220c69716b22baa1d5c5b91bf617841d5443f81ee0c547fa8156887717842dd83a68873148477044258d76208435a401180223f92211c011193510860089032856f004415b441d80222dca209c0111f95102e0089036880300445d243fd8022407a1fdc0110c79082e008820a87f300442a041bb802206ea1fbc01121110fce008909081a3004406842dd80220b72063c011018d0fb60088fce87d700447a943e9802218121f3c0110c5d0f960088f3a87c7004434743d1802238221e6c0111cbd0ef60088e548777004472243ab802238e21d3c0110aed008e0088022859713e428b8c910a760c94694424389f2145c16541e3861e28fa013c0270a9e1af2019c00117c62f7c0e68b88804f00cc1d380271a6500ce1218c5900022f840428b9f03be3dbc6054027848631640008be100660fdc2db8bf7039a009a019c01103c6310c1218c590b1a3b9c63783a7179a00045f086c90d8e13a42768c4f095a123c01988db0aee16dc5fb81cd173e00f4727813117b900ce627824318b2078c621800117c20f541d58b9f17ee07240198c0a848700045f081e7004d078e0f1800117c213a427683bb077a31640f081cf18162fdc6dc8ebd048612c21dec3a709c613b42da8e870912138c27683f709090eee85785bf077631641f284e309da3a1c24043bb83c600045f083bb173e1dbc0e78bf687771fbc5ee90af026a313a0f1cc1f00022f8404281e3173d0eae00881950d921b1c1e983cd18b230d42db858d0aed0e9e008800117c21b2436384e309da0e9c6058085173e079c0e68c5917ee06542db85771d0e16347b78480874f00045f081df03922e7c2458bf6848700045f08f6f010a090a1b0c31503d908ae22f84c3090106360b28483090a010c2cb8421076d06067e88dcd0b79024e1428e3e80ff09fc1c8404984f23c2a008c011074e213c0c084b90456060425c804902060632024c1810a6a15842b980490d3601fc296852b012507461428dd6830323440c081d0840f0dac28b84f9040d060641a8361030224aa1b0c36b0a2e13e41aa827f09a106061d3884f06d606041b088a3069e0e34048c0910ef10ea627d8f9d083a0e721d3c5351dd50606081818083230d3c0c843a3871a13dc7c643a184c2096a1cfc5250dd90e761a9804a86c3234418a88a286970ddc7ca84bd0e8d0cde13983751a7d0c7e28b8e7e86070dd47f742fd99ee423c6b840939226024c024893110c239e447042eb8a2e14f2173c7370a710b961bb8f9485ab)) (q (ReplayFast.packedGroup 6 0x98400780170292191c00a861100fa060427e8d2b0aa61a142f6860502be1a841918e7300ea1a220c0c859030222120a4c2611a8a1dcc6e787350ee2371c1aa82890b8619a43608649040616f4425814915f6416c3dc8f6b01ea1a142c086a1113e1a1c152872d0bba18043e4844b031223a44088e43055216a438545bd8512170c2de8611815a184430245bd84c235143b98dcf0ee2371c1aa82890c92080c0c4868f110a23a440884f91c8612ac2de85530b5219dc2c08629100a3ac2347c2611a8a1de43d484fd05d6243a344c19503261aa40f246698102098441b88191c4e1de43d48451105a196628b84f90a79193e03e8b9e8c8f05ec00a461b8e723bb2309c5f509fa0dac2a94605832e064c11645c789f2154a258c45f098612c20e9c37f016106960ca819303a606942e3442186aa078a17ac7171afd02260d0842080a30bd43c7400780a2022400345e185363c6a2e4c4611c3d16fe1438dea85c30ba417080f2838f0d7c13d81c70da116f628b836b06323ee2257c4af1e3d0aa61b58517055116b62008f9e8b4f34140968cac87d70de41a0829d07d5139e0b38ef8855f0d3c157443d8c5610f20d2c261034902be27380ae838300040e044418a1611022d0c34f06c1167e0a7906081830f540604585867638622b0c30b1efd042e000810a8873130c21c450f87021612115c5030455109e2878612868f00045f0416382c6109c05a420f86ae083a11dc36d047506ee2b581ba80f30d1c03c448b86763fea11fc327047d0abe1b282ae82ef004c0bb443d829e412a171c34f05c510261a78f4287fb0df41fe43f3829a1fc219bc0011fb90bf61b78e9085b30df41f942b188be13142a042138d8641ca0efcde90c2e02b433e877d1f6507160fb8fc48333071429d418f8dee122a01dc03b119a2224137883081631b0c1a6403b919a084c0c7803b10960c1c18a81990326407444f403b831e0c1c00781970326007413081550162077c114803b044e3dec15841df862a227a058c1930161063e0c981df02aa0b64058c18f01610b660ef8155002a061a0efc5710ac6065c0c982610102212c6ad8227015a18642f082610ae2158c040884b1ab6065c0c98227015a186430285ed06f20dfc16c81df06aa249a16cc86310b2215c03684fd166e1dca040c08110610b0e1c0834c856320dc142891e83bf06547a481df0ee623ec4998dcf09fa419a109c561102d077e3448f4882270a4c08941cb8ad6158c2e841a5832a064c0e981c903be32620bac2710ef63c5a04bc30905260ac2040c2130d8602047af8dec81030d8c0e58081032e064c0d2837f06f60b0c21e8097045a16fc2f6861705fa05d419b840905b2221457d8840881323ec57d8850866f23bc57d884885fb235c44088cb05b3145c19b4175839605d44968517066e0b6427b88ee85b3145c19b859e82eb072c447888510fe221c28b84f70b4d025e0d2837f06f605c40ba843d039615c42b58647042606542ba87050d6e102482882d9012e232c334888685b306546a38d0f1aea0bf416c887e887b02040cb81930c1e08b46ad8673081334ec20442c38426243a15ec4f7069e024a0e5c62b034902be275843d0959025e142827311010206040800f003a02cc2258213030a003c00e8081016602bc2d0821308523c9c36c408184261b0c04b8f5f034a072c15e844b088e15c42b5800f032e005c0cc862b069a0dfc0ba828b0c8e020434742bd812e084c7af81a5057a210c4358213118a143c3618531080e13cc799851508be230215ec213118a072c0d280970b42093469d836306fe40fc46b85ed0c9e16f446585170fb1072e0e581a504263c9c109861a8397112c04b41a58426061206bc5130349025e1098187012e0a241098ecb0b41025e007801700fa142c2b080d702ca025c2e440d78ac2084c0ca81930586061c0c285a102ea172467580d7192e32340e582bc8ac309fc13b886a8587084c0c382131dea1682109c45104250af600b8eb90579084e46685610b42084c48c837f06f20e04378892d10ba0a141c887711b96392c45742138ac205ec01080170ac21684109837d02461bdc81c82c31612216c08685ad19d10b0e2b082130dee34ec2f688cd0b420df437886590a0a0a141c887770e3e3f1c010801702461bc481c81950d3e0c74161816520a2343c334869a8d3f06546a58d8f19f2346411e869b90aa043443f42138ac2084c2d0468f832a064c3348887050a4262334c26f05f919662b085a10cb20dec317821386c6222449689190426217232cc5610c5e16840bd83848b4b0b0c18e45618ac2233204bc0970b49158622885608ca301f484c45c386d60d9c44742bd86420af22b0c17d0ac2053c361819703320d341bd83208ac3053c2a784090b7e141436185710ad6065c0cc862b069a0dfc1bd86470de2357c2b08d8e8163003c00e82610b7e16f42e180b08c9f232c440862711ad16fe0cb819304c2089c2de456186c60dfc6fd828b0ac2185c1a9838f0ee61cd481e88f28b3f16841bd859f1159169e142859f8a7a1edc3918dba8ac32104424862710a112be39a87ad0ac1041e0e384aa802b005426180150ac6003c0108575020e249c257803b109512be42580150b3e169c257852108be12c434f836506d616ac08f88b68b4f0c1c1a9838d0d1e1dcc34287350ca1) (ReplayFast.packedGroup 6 0x2341bd8295059a010410c865f039e00ac24480fd0aba139400b8201019a05e2106c6910d321a14053817b02e6018c27c80df1fae08341658ec110021ea429d8515048a06943588b20848b05ec0b9806301be0a540818fd70412091459241a59fb6069477e42cb81be292a106c6910d321a147eb808d069205ec0b9806301be029c286837b052a05340548079002203f400b81bd060a1a7435782cb166505ce4bf80df814e05ec7eb8103029a0d5404a837b052a0c6406f899b07221dcc3ac8dcf09561a1473782cd03360cdc0f88219041a254206fc319012a0dec14a806300ea0e443b987771b9e1ccc25580df0d0a02e473782cd066e010404681cf1dfd029e14a81031fae08240bd837b02e6029c17483e907ce09fc7eb8103052a1fcc18383e902f608240b980a707ce02541bd80751c7a1ccc2bb43e9852a040c7eb820913490ba605483e482e7018c4ce4145852a040c7eb803f039e010416680a902e608240bd850d029a0a2404581451e1e080477e85e9020e1f7a0a2c8212012364a01fc03f05d205bc7eb8295020608240bd837b029a029404688211b26277c19b8701059a1a640a283e90512302a1f4c25504be02cc147414584c20fb2053c03f05d20c1c7eb80a702de047c08483e7052a040c104809506f62d8427b814504c20fa40e780a5011a0fb612a808a87d309840818fd7008202a4166808b0d321a4412c8625034a368c6f2403f9fae0a54535803f014a073a0a2cb6d097a269403a81450e760392053cbf9014d0f9e14a81031fae082459840a7814e073a1f2c0fd0329082657586971ffd041e3428aeb1fae05ec081829508be119c3f98289060e0b04104806307ce041c0318b6d097a0f921f3caeb00c617ac1f2c063051219846b4420993363c146b283e51a6225244bc89810412145427c8d290a750f964d284f900360d9c4b1402b852a00ac16642459fae040c2868349029a14b408f8f9708be03f427985e907ca023c7f18f3f019a09143808eb70dc10f96054818883af362c66481d71a9d0f8e0fb829b045216fc0208016878f1434011848880e3101c2138549029a142c36184f30b92072c0388463003a03440fe9085078e005a185c30b061e2b221e8c5050db50eee2828dfd085624f42e686d70a0a1494362846b0bc610f40be43ab880e053429885110d8613cc369844b0e0a37ec7d6842908de1732175c4f705d50e9e249848f1a210b76068825e85b307dc12f42d7867637ba16ac7790f52196205dc5f501750b166888d17091e344a007c00f0b590aa6007843a854b003c23b4275801e159211ec00f0755063e007818e8417003c7924203801e108a0fac00f083907a6007841283cf003c20541cf801e10020e6c00f07f9072e00783fa834b003c1054197801e0fe20cac00f07ed064e00782d881a3003c0684189801e0b72063c00f018d060e00783ec82c3003c1f440b3801e0f9a01dc00f07c900ce00783e28047003c1e84021801e0eea00ec00f074d005e0078022802b1eec36b400f8306064c01d81950042003c00b807d02c2072c01986fb006602cc0c1819300760654010800f002e01f40b083230ad6158c2ea86630396007400a4033816600ec0ca8021001e005c03e8323006606240cb8d930309062619080b38042003c00b80b300fa0692059c319119900760c98021032e08a4007801d1fae11540594183830600ee01d827504ee20720c1c021032a003c00b81930ca106060068f8a8293324c0a48d4d039a331a0a4c1e7039e327206ace471b9a36ea05dc4fd0aa5020616a8c951a5a076c69e402181aa112c01080d5050e02ec435881d029202042b88563032a003c0c9801d0c4202cc45d85ff0136335c6738cdb0cde073c67140bb8302008406a818302920a1c040826103120d5431b82030b560e3c3b98dcf0ee206540cb81e903ea3db41bc80bb0b7507d643e8ff311f502ee0a58dc71b9618dc10185ab06aa1afc324823115063e2478a82d7017616a439685df0c5a1f4c0fa8ff311e5080e0ca819706fe3c620f4c8591cd2214a0c4c44b01a9060e06a80210302052414382611076205c6a287731b9e39a422588248303035401086731c010526040892681ab060429a81850306060429a802101020654007801706fe0624381814901a9062601081810a6a02047cd41838b3a06060c0818301021c1a0c1c18101021bfc01086c5070202040f44181810211cc0c08183031207a606a8015802a23320c4c081004215c42b1819306f2062446588d30892186445d85f51a8106260c98319064234e20c1c00f002e01f42b58563032a064c2e882d483030654007801702930d1c5fb81cd0c9d048e6dd810d1ad500861468021119903560a68dec804320c41308081051205240c0862b0d8a05346f6837d030615d42b185710ad60354007801703121be403e802100ea06540c98c95193e31ec32d823d199d008600b802102461a6c0f441898d8a05346f6836306aa0e3c3b88dcb0c5618444878189110a15e442a41898ab221720c1c5750ac615c42b580d5032a20dc4468863116602fc18681b10b3233bc28c86f9122906060a48081002a18ac0c14149925a2334040828904c2170c33481490302212c57d844b11ed06064468181122a184447b84f7058a0baa0c0c64710c602fc18c8ca28293020414485c30cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0429e839b07321eac3db84dd0e460ccc0ee41658a1a053425c84c1097a24a449788df12121b0c046845f0a56228427988cf069e0c540b2885f081e05cc1df803e82e7143408e803b0046067a0b2c52b0a320da42be8109021a3a2c35888b0810317dc0e3404f82ca24bc04184bd0982237c48488cf0a1a0c64027844f1235013e46786cb009e0e5432481730e0e23d472483ad20320204645416582ca020c174c4bd1211059604184b909820592166c3c1007d059628b84f90d7e0e6c1cc853d0f561eb43db84dd1b9e1c8c199832b0d9e1a14286845f090a040c0b2851709f214f43d58dc707320e6c35f84dd06661b3437141dd914206444674165912e064445c408382ca213404182bf065a1b0427c81dd0a2e0e6c1cc8f0d0666324434e82cd09f2207c29d87b10f26117c1ca839707c20eec45c42cd89f20e6c1cc86c10a2e3c34195853b0f5a373c36787b70e460ccc64885570aaa1544166806d1d461a2a0eec4f90a2e077444e82cd1185077636e851705d2239c7eb809503b90ba627c86cb072a0e5c415853b0f621e4c1f088dd009e0eb438082e8865b0594484892901060afc426832d119e084c1b585170d820e541cd839907d213dc29b87ab0f5a13743ca84150bda36d423f847918450fa629f87b7011a1c8c0c88898865b213404182bf07d2084c19684f711e90cb604182bf0a2e0cb21f4c5cd012a1b0c28b814d03ba33b445e43e78d6600821f2c215096d020e027808312210eee2628df685bf17342898b591b69023608184410b99020e0b2808305be24a4497884d119e023448d883306320742046c6f51a7602347d643af888612da1b0c51308be1a5c08184c509090b7e0b289088107242449782bf05be20cc46782bf06aa217c1b088a1062a074448d8a17010622c21b0c38306c20c1c18788b107061ac46d9436183a2070c48d43598dde1bcc3198706868f143c383433788ca045c07c8eda85bf146416f4335809e061a16fc14b07320e6c35f84f90e221eb432b42c7851e1f720b2c84d057e0b1c16f88cf021204440b2834709f2044419a8337107223e445a8011114a0c540e8844b12410cde088810906320cdc1ac882711fa074437a88f086b31b0c0a6854906c20d6441e43618a921b0c0a681d10896248c1acc53305a60b2e1658e1e866f0dac458801106b10cd619a8929066e0dac1acc8a1012206421a3c51506590cde126892e866b00443de88b4865b14ec3db872307360e641968f0d06660cac19b432d866a0cb419bc31907190ba61ca839b073230cc6188f0c82cb145427b81dd012a3f5c17482cd11260dec40d84f7059a02547eb850d0136059443342e9812a1434454881f06f6026c436816594d2059407d8194859b0d3c18a82cc85bf013c0c242cd87360e640cc8333066a3c3201ac739006907761ca839909ee077211fc23f05bd0b2e2318188858f0afc28a83970736125c38e87af0a7d0b0607a810101f6050c0848194857f013c48841dd83ba105a027c04f119d096637b87bc848b186c6cc420d9b9e1cd482d85a30f71078629084b0809f013c22488f482a7009c279404f88a2013a083c4ff06b1013e027891a811b164430182751ced02062d28d7a809f013c04684b909860204484408d809e052c0a9851f011a07840b3817d029a0da4282844d004e19244198dc9020e2424291845f005a3eac0c6877102060644450408d87360e6404641e1809e059c0be864902a61b7437f844d11c60e5441c807703c2021465d41e19072113447180770a0e05342918027072e152c0f08da5198212fc01e890d1c9e03fa0f0c83911c601dc0138e81198a12fc486843501fd054e0b9892902a6013c208892f0c5e1bdc34b88a103c20d3c1b0890883c3022c45885250d86141c0a6844d072a0e5c3de84c3063a0c2c1dd80ff086a35da0b9c395073205ca040c51d010238ec6e24153809e059c0be404f82a6013c41941c9850a2bea0d2c381031d05ce1aa84fd02e5067e1d78f3882e717d43cc8eee82a7217c0bd884c809f0e541cc903d09fe013a0a2c6971cd5041e1bb90751f2a22c448d88cf1116372c2d0877111420afc6ee887a81bf040c6e840a7850a02ea046c4fd0bea1d5a045c37d031d02061cd8397021e125a01fc52d1ad900d603a8317028d00ae297905280230dec7eb8011011605ec0088261052a040c7eb82090a1a0dec0a68643006a364c6ee802b04321a6434882c1003a06e401f8037011a0c140d2816f0e0209642d88080811b1abc2d98701010100fe28681031fae0a540bd8011029a0dec32180351b2600ac3488699003a06e4130803f01fa0c140638e9a81170514174808a806b1b1c00086bd068e0b340e481e10d322fdc62c85b7003900c606381788023029c0bd817300c613e406f829502063f5c10482a1029a00444108d930e0200040138347179a0b341e580310d0a02346278475098a30d45928587006a14ec3c487ad02a6373c760819e811b040c0088d93004e0dec25c8d33075e0f9401fc03f039d00460bd817300c6037c7eb81030a1a00ac10684b90022023408f85ea811b14340818fd700560dec1f28f9f00863c3c0838482802314340818fd700560a5410686910d3202341a4817b02e6018c06f837b029a02a403c801101fa005c0de83050d6617aa10ccfd7020629ac10c82c68057) (q (ReplayFast.packedGroup 6 0x6c14681851556144c1b382bd00222b6c1a78053071d0af670782bd063a2c0c2359014857b0a8419084668387144c1cc842303862ab45508a7b0a2e0af20e1c47f06f606443bb873314d210ec0e1447f95ba2b4c27b830280a71ddc3998a690876014c16942bf95562d4415f89da88cf15ec56d444388ce110a23bc27f05062c7a1b6c36d164111ce17b867f1f81119e13c827d163d110e522828514c110f621e8a8f050a2aa221ec26f04e62c7a211c36b08790cb636285331c3e118c2e4838306590e7e27c853d1be639a2127c47d085907be0f788ea847f146439285588463048c0b4869d0e9a372c1cf87610ee20796312842282470da4187810d02d21d343a58dcb0ec21da43b8823e80af0da4091401b80362db2027c08503c9006e015844913322c8413f89991642093c015804f08ce11dc02b82310886192400d8ff316a1006e1b58355071e1dc46e38a5710e627ac27e8f151f12154c00d85db0b5219dc2fd862d0ed611fa221c36b06aa26641c787731b9e187c2218eef14ae17dc147854f1add015e4cc817b00ae11ca23bcb551fe62992233c9990dbe110c142835520de119a127c02b0892093a1fcc6c71c550ca636385c8849f2c841fc802b009e093c4cc845104fe2d44194838186d60da450a432986aa0e3c3b98dcf0ee2371c27e8eef0aa6006c47f8b6b142217c42fd8f151f12078c2d486770d4e1e9c23b424f8dbe2664127827f13b60ca41b484d2849f0e040fb814d0d8a0d3432284a90cfe13741308e050bb2093c7e044dd89ba0da450944dd96a20d541c787731b9e1b7c7778b6887f3013c0fb83f9050e38321fcc02b009e2c841fc8998896311ac6ee8ada87f305ec805827f09620fe41b584d395f62d42258c9d113b2184c4ee4493899a0fa2204c44d004d013e20484490055001e0278006891f013c384447f809e1db223bc04f0f4510260158451081111ce4e88ff3136511ae1878b0288132c84204802a88872d3c7f98a6088132664204844316d211041aa8285071e1dcc6e784679dde2d42220c36906ce27c2204c999088210244cc4443888605ec4ec444388860d54142838f0ee6373c777817b13a1110e1b3817b137111065a782bf155110ae5558b0306de3f0a204cab116a10fe65b58ab116a90ca65088ab1141108560138214864b17d413987f90ca60ca41928dd2871701dc07243898a9a3802171c54f0a96366a107c0bf01c21cbc3988dcb0f2a332c768402b80562d9a0d9c35506ce0e243b986bf1e9617dc0f9838b09a6083a015cb6d030e0614590802b0365071614381c4805726640158ff307f100ae171802a880307dc143837f029e1b14299850f0c6a411c1a685d90cfe0bdc35d42e3a0c6298a015c99900562664171836d84de2aaa171c35509f237645b7429786f6070e77f80538856073c2788349211900ae1c1802b03861a74555826f14c61b145558adb06ce3f443b887770eca1ccc2868a6908760b4c084842b00a62c0a0d9cb6d164206140d9899909f209e46f182e316d63fcc5a786d3052d0b8e27c831901010a5e4cc8ff3052e2aa45a78fd10ef21ea429f84c1088e2cea14bc4f9052e3d2a15cc2b91fb506ce590899916da061c0c281b306fe034c1b6840105c62984532839b850a0cd2171c35509f207dc171839b16d5100680586d314ad0db6069837f06aa13e47cd836d14c22dac0fb839a86db0d54142906f1ddd06ce1aa899909f20db40d9840108820b8e14282e3066a2b745aa831503a213042238b3e85c70a1419a906516a906ce2988999029e1b140d98aa914c22d3c1b3826f015a19f428884070b8e17b483f41b3888626640d98a5714620c540e884c108cd06ce0d98aa114f60c540e884c1088e2a6a0d9c2850d8a14c427c814f06ce006c2e385ed0be617bc0d980ad0cfa144484041b3809e3f443bb87330d8a1b744728ad30a1a29a421d868705a604242158af905c606cc20444438886288c8328aa0888726647e887790f5214fc260844314ae119e2238a50888741945a8444195522dac1378dd8887b0d9c556436d93320db45b441b383661a921b6c4f9050a17d42a9829786ce2aaa12bc36d00a503e614381f706fe053c7d189df203602cc12d825701f2409c14b84ed0f3d10ee28680b9019e03240708023200110ae0e78079084b103c8464423a09a090220ec2791bc510568138ddd025106560e7819480af298c02b8b508827111c4b743ad875a132c735440b93be1092200ca6514460c0c53043fd861e3f7a1fdcd891e2232c21fcc44b16a10fde509810d16050ce63358d3a861b05841f142338e921d2c19c8769046506c60d8830d04d6350a1f6cb2b1c8d0fa61b582711b8239fa1f0c37f1c0d0f0617783af81de0eba1ddc6f504990e6e6d1839b1bb10ebe03281288743142c812439b8c4a0e821ccc5130c2e37a420380ad0cfa11fc216433585aa3512057c0af005905561a9905c809f013c0aa8334872f0df435882c6872b33b42238026855308f415484ac86b3117c83d43339fb6117c29983af05a50cb61d883b3054a0b2c0ca832b8bce3f6a15fc3671f91013e02782be85d31c1c02c42c78a5e0d62109c0f50b990776296803b02f1013e027884c838f3d5c1638770833f17440b2c58b0b1236d2041c3c51d65013e02789290106013c1748165042623d427b808d0a2e) (ReplayFast.packedGroup 6 0x2a320f7c46712a507a671f835112a1077e1b38fd11e1629d20d6cb351532293c78e8b1a833f0a147ae8279144d00e60f485cc801b00342278039001a14d43838361030d00e629a8185007207bc0064039801a14d401c82d3089e1c1201cc00d0a6a0a24227811d0a521c143838f271c1e061c01c8d25033d01160d680450082173201cc51315220c74393400d8a6a061419f853503be0034380808d030d00de01b803883bf077c29a86bd029e14d421e818683bf0cfc336853508ee0b4c3808529030e0c7419f8289007e19743338db508d63a540ef867908f217042e68ca71d6a1c9a235cdff08d511de3a8833f1aba045c19f85350d7a0a24294803f08ee1c0432e8667090211fc22244818a5214d4252842f1812061a23fc40f081a08040c3814f1b6a1e447464477863a383c336846b810a1c9a233c06d128d110e0958198851300fc144429d83ee0a72199c11f0d620cca220cdcf1b1a354221fc6c91d3d05960b285ce802b1b0c69d85130029036e22380da887b10cc82a4015802a0072186c43120a90a760db829d1ea20d3214ec29d03720c3221dc6c30a1600b2061c6c5018510ae2958f3e83df05bc15841db8a7e14f426085171695016e02d805f1ad90466070815f023217820ebc1d703de32c40ed8d4a837f3fa465887cf1b11048e0918d1881bb13bc21540db804e3cf206cc1bf01b231ec06e8cd281b306fc06d80d918e910ae276900f0699109627c84f71549086e10d8f9688470d941b38956882709d425942b584de0ad21f7c6b106010066339801883a707dc0e943cd8db63c2400e43ab816e0e0c7ea403f807e1672161c6c503ee0b0a01fc535030a053401f86c50a56117c28684f3081e29a41c1843303b90c2e0978d88824304841858aee87030a141378ab282430c2c1c040178242046400b4381862a2b021a2ca8500da2ada129c30f1615093e129824e860b17d41398652849f0a54182406b9b3e093a01fc03f20ca01aa0f7c1ef03ad0cde1b582bd86ea3b92062c0a5075501ae29a8185007e0cdc296850d14d2405c7eb80a50076005c01882bd098a06241e28e95018a021403542cd89f213dc5b042bd88be0b3463940f3829a0e5201fc0f30a6a061415e8f9f029a117c2868a69007e12e42628027005a14fc20787b70e462ccc1a28f97019e06240118e8e868b2a241c0403f8a1a117c0a6803f0a820f14013802d081e008c0c642bd82de29a408e811705790cfe29a845880630dfc018433b9b12346409a8cb0857f11f41f7848082f314fc39b80e481e705341ca80f309f213dc5b08a690a1a117c29a81850a5a053436184f3081e103401d832b00420f0c01f84b709721a7421985170a5a05e41b186070dc503ce5348535030a03cc08b82be81e729a4286845f0a6a0614296814d068a05e419d833f06c613cc20783af078a005c01180f2875f117c296803f096e12e434e8c90868b29a4286845f0a6a0614296814d0192033c0c4802301e60d1421984f2875702a401d4039807217320efc3111d6507160e281de81c30294070438183222b921b6c29b01610d5e2d483550956419c04986770fa90cae7d68db50c1e1c12113c1f7050e089a15fc189023a0af601d83cd084904b63998f34824704b468340ef829a07a437481f90161014e029845100a611245b48b511332006c0298b2102460af4077836b0392276a077c0ef1c022dba077c2850d861bdc4ee8353207a07243a0873506620e043ad877301de053c1c88a65062a12c215ec2bd057e113459e42bf82f60a1403b8319072222fc3b887770172372c6e387330716025450985cd1de22c147258f151f12008c0848b030c4a1a740db8df0857b06945b7412396d226645908123057d079605f805682472664029832b0036014c5908999057a2dbc21e8523049a11040458a13155602fc581842b08d6048c3a68dcb0d3a1d843b881e50dd90af64cc82bd06570cac6e48aaa865705ec50942bd80361bdc5b742b9875e0952029cb6700a6112c15e8b2105722664195836b0f6e1c8c13f8f0b14c50af602982b9164226640c282bd06570bac5a842bda0c61edc391836d1f6d0ae60c38053003604a45b7429f804236d2094c3bb03090386054801680a72664029844302522c740318ad914be0d5c070843f13ad0386094899901ce0614094899900361b0c029844316ca018c52f8ad906ae2c7418a83910ee61d643bb87330e3e03845a682118a6605343618549084e172416582a506560b4a070c3830a66026c2fc80ef01c2194c0f880b90c4a0ae2094c187030a2c844cc8053088604a45b489990036298c0f983ab16a107ce1a884f7013617e41088fa909aa106c3cd87230eba07ca108c3510f5a1edc3ac872303e703bc1988f5682532c844cc805308862da45558a6306ce07cc1a88f0b0ee61de43ac87a901de14fc2098b5080e314c403840ef813617e41084053933211dc0c3818502522664031801b00a6108c07741298036014c0ef82bd030a0dfc590870502522b6c1a78b6f16a213dc6ec412985420fcc23340ef829a07dc1bf80b10a261b0c29880d31f3e03bc094829f00ca1a0412f843109e5108e0658a69001d0af60c2900b00a5007630a86090039014e0298b66838709340c24053830a014c590899900360a345b487050f7a2b6c0e1831d062a357a029cb211332))) (q (q (ReplayFast.packedGroup 6 0x1eac3d68dc71b9e03e438280c70f7a14d40298c5f09ee12f40c2801115da076c57882491921031e29a80f9000a014c17587ab1b8e317c2ce84f7061206140e18aef03ee144c0a6837b01620a6c53480c7052d0c2607c82eb0f5a373c5968ac9101e2cc20e1c1c3152903e62ce800500a612f427b8ef9061203e400881db066e3242184c97f0b3a14d4184832b0c1e0014029833903ee0a1c31d433985d61ebc39c833883130a5c0b780cf019206240118db6867312f418b8075028e03d42e6809502f20c361368a94861325fc29a8701000a014c25e831700ea0c8c1fd42458d461e820edcd3715dd07561bb81d48097317c4fc4019862a0ce2002c59d000a00fc77c801900960eec0ed404b8b3a006428986c31df214b401f814d0a6a0f940258387078a086c77c8005007e264c52d82791f3e113c0848309048a2ce200ccef9007e001418681db00320c360258387007e0c341e2899316c22bfc52d8b6304f213e41b28e888797296c1a88a0d15fe14641e1c36907f90e1e0258b16869333945624339861e2af2167c2cf0a7d0c9e2858f451fc107ce13c81f284bb17e413d83c280973be4002804b007e076c00ccef9003200120edc52d1f3e165425480d30942129c17a8163851e097200cc52d0a1e3e7c00c8cf080970f2c0ed804b02c6269c13c81f316f1058e01f8a768097076c1e584f70a2e0dac29e87b70e460f140b18351083a3d5c025830f12e5058e1e283cb03b600fc1a48163050a29ba0edc3cb09ee0c9c1e2833906a22c341878cdd0ef21ea422781da867300fc53b8327878a13dc1e58423083a0bac3db87230f5e1ce43d5876506d600fc0028ef902c609841fa8327070e3e7c22787a502120ce40d78d9905b628ea1fac3f50095108e1e5803f09ee269c28b853d07cf1edc391895106a20c6402543e58e0a3eb469d85910c3a178c71043cb966613dc01f8a4b0a2e14f43d887330c6225fa1e2cef920e200121e1c35116ea0cc404f43bf86f2395a1d7c30f13f10e8e1b58a1e8053144c69d802900650e7e7348b0a86eb2b8c7348a34862f0c5c311436185261364736409f9e8e027c7d842e789820b9c1c5435f89f6274a1abcfbb13a50d2601f8950867f2adc7348a288673130452a43338982281a061c6c305a2103c285814d087e0f0c1e2802101850cb627c8b60861b0d441aa8a5c8613130459c418d89d606320cfc19f06c10bbe137833e85a3053482a4289829e0cb210cc34104310a06177895c84d300fc02940ff8a5203fa11cc309047106ee1b4857c831b13840c640d181a206ea03cc34900f1076628e81d884cb1b0c0a79055081e14a408f83cb1f2d086e1878afe83df0d9c1b489f283d313e41aa8198835b13ec1a98198806700cc36b40d985023eda061c02305bd00361908440800b3be40f4848d018600fc0068425156e036400282d1035a07bc1b585171b46098c29e8df306ad07be5538ff3145906b64a1895b06722592002c0050846259428b821a81b30ccc006800512c5003601f80c3035a003406c8b63066a09bc2b740d9818606b41b3800d03de3e5c29a8187023e13e40f4826506ce00fc06c8955194a0c320f7c00d035a13e401f80c303d200140f787730ef2373c3d490670a7a145c4aa85ff132d07be13381ee801b07a429a8397035a030c1b3803f03d200340028f8b1eba160c2e341ad818600fc0f481ad04d2036613780d884d326a44fe886f04d2254a0d6c1e90a6a0e5c0f480051349030e0f4840501862a3454b803f12b22884144839f1cd217fc26a87fe818707a42028535007e030c1df811f1f2e061c0d6837504cb053c22f83af0a1a0ac410a41ad835a260a061c03f03d214d41cb800d000a02dc7c589771302252431280c312f9086e01f800512ae250c4ad830f06a20e8a0f4c1e90a5a053c29a896307ca00120f4c3e70a5a053c29a821b07ca00fc00281e909ee264a0f4c51706ce09ac0f4421b807e0d7c1f38a7704ca099c5b187770e66269c10d800487eb0c3c52043e78a5a053c29a83bf07cb047c7cb818701920f2e06785130d86117c011843f07ca0f9c16f43bf800a25fa10dc09b04350eae29a87050f790d7e2ce824d0666003219cc517073d0c362ff85c6857b09ac7db426786ce099a134c2651bb1099e1328f0a83872cb41818b3281870d7c13487f8800b00fc0618a4b000a099c54a4005807e003400280c314960af418683390a6a070a19cc517073e2cc2186c03f001a001406185351f9a070c0d642bd962e030e002800d007e030c29a827f01b2070e3de8121063a357c19c818682c729dc52d82eb0f6e1c8c6dd8a4081b30b3406c8de316c63fcc5be40d994ea0cd453b40c3800a003429a8fcc800b00fc7a8800d0a6a036401f800506c20a2c7a8800d0a6a10140c38185018606b415e8e37152a189c59640c398160c3405b4005807e0a2c7a8800d0a6a067c00280c301b3061c69d8fad0a26164421f861c8187187c1668d6f087a2d8c19a8b60800b003429a80050386061a002c03f033e0a2c7a8800d0a6a187c6b7818508b20eac7c780b71c1e0f2c1df8751094e10c46a38d630186396c0b1878d01b233846fc83f5000a358221ec43d03e63fcc6f18b7a887b13dc21e8dd91b460d545388627145510f653985f514f10d8619f8a9304fa288219fc27304ce2922144ca210136) (ReplayFast.packedGroup 6 0x58c14a8d930bca00a401982170016087403c83f30b9a03bc0de8c7682c712f4088cb1716ba264c1248ad482172c5c081820281af0584026801f0072001429a87050f7a0d7c039810b1bea058a026c039003e145c00280d7009a133c27c8b5f16a612f420281f313aa13e400889fd04922b5a026c0d70072007c002801b097a01cc3d587ad1b8e373c62f811102ee2c24580804d15d105de01c80730f6e1c8c5ae817701b22c620bbc03900e612f43d68dcf16ba009402680f9148504460028039003e035c00d80730f56371c62f87ad1b9e12f45b0811115d2013457e41119b9e1cd40a78b5d063e009402689c702c62a3452182951bba00040d040d78072001406b84f909ea0d2c5a940d78072007c0b084bd03aa01cc5058a0f0f5a373c4fd804d86d60cd4833864d1ba9007e01c8b63032e013401c8005003e014c25e81830d72076c10386971fae364406b817715fe296c4c981110d4609e4686420795aa158457f41db899e133457481db1c69060e0cb820700720014029818300222b5427482258ef208263d48f92840f065c02680050072014c58b8203020636441e54203941a168456a41f39602077e62f811104890136166801f80722d8c0cb804d0072060c0ef8161097a007c351810315fd077e0c18039000a042e5a880730f6e1c8c2748ad4809b00e45b18183032e00e4002836b0a2e053429a870116a212f40ea8073003e37543d687b70d3a1a8c3128dcf0e4628345b08aff09d20d5410384ab20ce0dec56a819904c21a142f68295060e19d41648efb021601320d1c03916c5065e00280390306274c5a88b63097a0c641d4418380722c5a0b1c349138d0586002803916a1031e143837b029e07dc0b040738a2a15a201cc1971df2167406380731e0e13dc002803900a612f428a853b0f561e7429781df03463e7c254864501a6042434e849b09320ee422d8445081e10340c181770b9a1f040b1418389523e7c08d800f03060ed434983c68347068c55941df832e3be406380731e0e167427b80050072014c25e85150a761edc391836704ce3d740c88dbb146a040c5204197818e3be4805859d00e63c1c27b80050072014c25e85150a761edc391819709ee014c25e85150a761edc39181df07220c1c07c857b0241077e1c080bd84e2267a039c4f7000a00e40638053097a145429d87b70e461eb46e7853500e602f430f87071c02070c1458d6f0b06077c19f40bd80e600e40638ef9070614d416384f7000a014c25e85150a761edc39187ad1b9e0604095905d06ea0c540c8839106ce098419f87a51f3e0be41cf80bc80e700e40638ef909ee1674805800500a612f428a853b0f6e1c8c03980f90689073e0e88b088387067c4b041a3945207cc4b1419781b22aca05eca7500da2902039c4bd0a2a14ec3db8723057901be1b38190807300e40638ef912fe13dc00280530bd6145429f87ab0f5a1e743ca859d032e0eec0378f9f0952042434e849909b6292c04d841b0bf22cb2037c005018e25fc77c80390b3a014c2f58197077614fc3d88733033e01bc312863f0c720a7c2f682b30c622922037c005018e25fc77c80390b3a014c2f581970776067c29f87ad0f2a1eac3ce851509ee3f6c34e81a301360b9c7988179017201cc03782d30212126426d845d0836105c2fc85fd1d562324549877f017a123a0d1c0391495065e28a81c2815309f45254039841213dc13484bd0a2a14e40638ef9070600e42ce8513049a02a431f86390dce068c0cb8203053200720d1c7af0e721eb43ca81210a2600841608db50b9a17b400e809508c2068c20c40a9a01609a425e84f70a2a14e43d587651fb602a4190857a81531a740e74039844a3be2005c00b001202a401c422581f21672104c97f04d23be406380050a6a082438380b70c4a402c5988a9509ee12f428a85390f621c7c1828b2c841313dc13484bd0a2a14e43d58765070614d42ce840103020b1c34e80f9039f2a541348aef1592044412b41a3874a1222081c295020608247eb408f811e068a0a1c0f5020203ec0a181090061068e2b68fda8343373c39a88c6819b1b146c981f906fa0a540a7902d034606840c181cf1fb6093c16940c7818e03340028053044a3e4a124c31503a103364d380c7019a0bac112c7b70e463ef20ecc3070af506261bf80d31f3e14c40c440cd818e03340ec84f7097a0f9c7ce41d9800a2662066c1d9019a36441d541d9818e00144cc84bd134a13dc1b5851706aa0c640cc410b821638a2066c0c705d61edc39184e90492031c11282eb0f6e1c8c27484f7083a092c51a82eb0f6e1c8c274800500a613dc13186a31582183c17587b70e4613a43d68735207a001402984f703b20a5c4df89f5019a29f214bc2eb0f6e1c8c1378e730721092e06384f7000a014c25e836b0a2e092c18c84428497031c112800500a6092c1aa82eb0f6e1c8c27484f704c61a8c56187ad0e6a40f44e081d901f227da125c0c709ee001402984bd06d6145c7398198844b031c002822512d5092606c8ae0844b0dac28b84f7062a0d3c7828198818f2ccc4bf80c705d61ec439986311495070e52587bf166106260fb825f044a0194278841482c303341fc860b02c202cc5a140cd850e07dc1bd814d0b7e092c052829d069a095406683e281f329a42868188818f1674002853505d6)) (q (ReplayFast.packedGroup 6 0x12a432281bc81931b4c00c407389f214541a78019062a12f4039867d015a07a43d687b701ea0cbc3b18dcf0e460ab43688391033617b4130822e806314d40c380310032084477c40318b3a066477c853303e60d6c27c859d00321b1429a80530a2a12f403987ab0f5a1ebc3db879d1b9e1ce439186d10d9e17b43428179062a02741c881c3022a1a74288814d02860324279845b08c612640848031030202ac1f884ca8387258c1c082791452115433e8a9f01ea15ca0bcc0190da625fc02984bd003214442038289088e10b4588844b012a02b403b81c302f107ce00c81f3143a07ec598834f062a0d9c1c687790f5200640b68447169107ee3698ab683e72cc41a785350a3216841e18b6d072e2c2a0f5c3950035079e25e80a083bf0b4402941bd837a0b5a01ac0350e7d076e14385d8839b111c4e7409d862a0d9c0f4401f8a16007c04e41bda16607320a8c5310379035e0a880d683a7053c0e941cf855237ea0d9c271036500560a68014839b0d0423941bd829e0b2a0dac9391e6626b20d1ca1f0a2e24fc79989ae82c314540b0404b943e012c509412b93fe380c5014093802204ac5198a3709f2024a0d0c3b509050676189819c832738941c941818a1212142438463076600c20b0c4bb030100965918025163d048e34e848a822b14cc1a38f8e818f2c1c36b401180223be2060c0f300a502861ca8052810f3a4c06380a10182021a015c1230229004600c844b003200442ce9065051d00460c982a100563e7c0b0848d0a6a0a84015859d06fe053c80b80110642068c10c8b270c8609540d0825a835b1a6434881ca83470d0415c416182c203f402941a193be0ef20c9c2a101a600aa0c4c221190d00161ca8004830313e438d802480573be4009c01300562a52009c01300562b22091c123027204cc6804115991232c40978c82819313ac06440f188de387a064c509075a1222009c115002614d40d181868027006429a818703020044009404d955e111c7f640138a66101c0a786c50a2213cc5fc838300260324067804c802714cc1c1814f05a6004c0788a6d210a18e431f82010816277c1638427054906063628192822b00ac08a85350302006208acb330b3a065c0cc801b0052045427c801115e104561818b2c81fb053c1ca403f822a03f2015c02b007e29f20c0c6970f7a1834382403f8056258c0c4802b029e14d455b84f906aa06841c18181058e1c1c5598381016e189431f87db0bee28a401f826908161454720853d06ca1eb43db8a851b9e1c8c06684ab07221a141839010834300ac55b835509f22ae428b836b01262acc0cbc44b003100ae01581ad06ce00640cb89bf08960e645708a351eae1de43d481a0832f25ac27d83531b7a0ad451a81970ef106b6015896b005606b4134826f06ce390457141ad805639d415a87790f521dcc6e7837515aa06860b6844715a100ae01581898032167457584291fad00ae2ce81a300560d9c4d2895109f23d2c4cf8181134e06244a8402b8b3a06841378367033214d40158515035a13e41aa81ea835b14d4015801116fa094c0c084bd03a22dda0d1d0650031068629a8199005609bc1b380111c8200a4585419981e600120cbc7a900e609a20c9d0210031062616a826682db130429f414b829604341198169046e08d43b34125808e0eda033c0670249057630a86931b69007e0c486390c7e1b9c00f410b8a16042a04fc35d013d043e0878f9881d33e0c56f409d8dae37ec2c8819280ab1dc426b82ec808b144c7668044800f052c1a9836b0d820e743b980550a3e0d4c27f836b073a05740dd84e30ee202740748dcb000e05b200fc50b003e0f320c4c52f06fa1bcc0f3850b0db607ec00f418388be0c9a0bbcfe10c1207d20b1c4c31ad904a62818484822310bc251410b8db62bac31d40ef86460efc19040d783ee0de41b640c79d2602842bf40af81a60faa047c4cd0fad00e6362842b0d6202ba019c14d0585006600580330b3a006401c80050a6a014c25e8129011e2c5c187899303a22d72047cae9043603ba019c0330032002c01c80050a6a00ac25e8aff011e031c4ca8b19061e07440c08b5e818f00e400c8535000a00ac57f84f900e61edc391806d162d023e29a8005018e00aa026c2b7011e0802019c0d7000a0134029800b007200cc1dd816281df2ba40e7897081af00e400280530032048458b8ad5097a145457f834f06ca0cb40cc40c7803200e425e8a0d15fe0cb47d2404d803200e4002812116a212f428a8aff162e0d940d689d2806700e400c8005024200cc56a8b170b422832019caf914122b4c58a810d0a320d3c0dd40199df2167400880050066014c25e801900720442019cef90b3a002c01c80050a6a014c58b804d1f261edc3918f9b0065013658b804d162e12f428a80c716c22b544c98a5b0cae0c5403cc2790d05013625e851500661de43d4865716c100ce5b089931fa22a8a00fc68d0d26073200cc1b50017068c00f804d001600e40028053097a3be40148afd15d20dac01989c300322bac34b89710a7e07443db83070e46401c7ab8a3c803300640e8897080670dac0a785170072001427d83a906a613446ea801907d209ec3128a81031228f2014c4bd0a2e0dc435181df099e3242005c161009a00e400f80d70a26053436185350e0a34ec7d6810b06f6) (ReplayFast.packedGroup 6 0x53c286843f004217340268045001e099418e843b081e030c04e80930a5a0dfc7cf806b03ba05cc0628005006e0104021866d0ce600a202cc147030e0b7c2e6814f0876103c13286c30a1a10fc007807305620162039c14f022e05c406287910e5501660a3818705be053c21d818d08ea173475a850d087e00840268045001e099418e80c308be027429684b71dfe202c2d98f27031619cc039404d830e003c0a38265063a053c21d840f0186143421f845f013a14b4067816f00463acc15884b70b9a0b7c23a8eb5004216cc0c58080808b051c0078187012601642868d23008a113c69d8265063a053c21d840f018602743358665009a047401d8023006e17340218029831600a2026c147030e34ec04980590cca19ac007850d1a46113c0a7843f03ea3eb4132831d0186117c04e852d1f3e3acc25b804d08ea17040604147830e117c28680930036113c0a3840f029e10fc219814b0e020e0c163827505a607742e981010341052e0c3800f08be1434049801b089e051c2198f97063a02740408077010a32c20a3c52d029e054a0a1c0991c4503060318072815b0324056826b018101ee1a9807b056904f675d822c800f05d4003412b86d21aac7ca410f874e360207cc59707a1033636280cd20b2364a079c14b00a903c6282849c806b03dc01a905a81d3147c1bb8ff702d5015608685af00aa08e2073c0e7031204fc09e8c7c81cf3214689813b19f9036e13981a8813b028418a809d001f003c0494073815201cc0d880aa800b00140734059800a0162064c005213d0306002895e815b00144bd40ab800a2bd2054c005161d02860028b28813b001456f4093800a266a048c00516e102060028b4080f300145674073800a2a72038c30f021a0da413780bf046101be069817c80d71ab481a40639ab2354c1e78d54803300640548b2c809b00145124049800a291c13b897a806300140744029800a2c3c529819d159d00960028b0f131209bc54e401b800a0ba200cc28504f229ba009c369050a166c1c7401186d6071a007c00500c5002e28e81fe800b1674018800b089600c4005814d03ce009400d8013003200c40058005002201c41b58517001e024c04880488023009400d80130032003c00880310016001413481c5005203e455f839b15850096009800f002201ac4a28269009a0092035c00f002225a4009801b003200c4005800504f60cd4038896c803700c4005814d0142006c01485170032003c0088031001600145638abb009a28bc70180711595013607c8018804b00a44b3401b801e00440188acc8033004c018800b029a0284008800f069627d2009c00f002200c4572400f8062002c2258031001605341ca800f062a014c28a84bd00260dac0f4801916ee12f4007831503a22692009c4bd0a2a003c18a80310026006c4d18b7b00e6195c03c8a72803712f40078315006207444d484f900e602044aa4013801e0c5427384bd002600c400580710009004e0188a1b03a22502007c19700361b2c018800b029a003c25e81ea801f00c400d86cb06b6004c27c85170022002c0a680050a76090c3d685ed1b9e013400783950049003e009851700361b2c0028031001600441ad82430bda13e429d804d0f561e742b081d500d605342038447004e034c2988f9f03fa387c194810908b6125c1dc844503960ec426f80ab001e2b9c5768161147101ae09589e8809b14440fb80ad14d208b4203806a804b0094522401b96620066018800b000a01c477c401380622cca002c197000a00c4005806f00360064009814f072a027425784bd009a26ec12489b6813b2a3c4dc836b0c79013600984af12690016018800b080e01bc00c853100260a840a78535013a00140298561097a013438180c1033e0a2c6058d6908d211c46818d730556069a060c019029e0014029801b002603e453f8073150d013600c80310016053c0028053097a01bc0098561013a006c29a86c3073215240cf828b088e054429f87b10f6e1ccc39184e9151629fc1c5837b012a3bfc2e684cb0099027600c806f0036004c0a7895909d21de43d480051f262662037c019003600c455a8013029e00c44b2800b15320c540e884bd072a2ab200dc0190062002c0a7801b072a3e4c029401b8062002c00c801b00261eac3db8dc70e4613a4225831f1659006e00c801300de1b2c018800b029e0e5400d8515097a0274599406f832e14d40c38031001600640a780a1018200640098031097a01bc59a824916f501be25e86c30062002c00c80130542053c298840707320114177828b088e14fc3d887af0f6e1ccc39c872300de2c4c03b838b012a173407a80f108d2051c6b382a71a610306018800b0032053c4c1810f0032004c112806e8033065c00c80c91431006600c8517028609a406480c101b606d44f340db80620c0c27d81a3135503060a180c08033050c134801901b603240188a1513de03cc01889b109f60b3c2238332828703240b6814313e505b60648031143d050e18f82091019036e49f80c98a6a05fc06480c181820062064c34b019200c455c40c9803203242ac81431b92372c3d5853f01b63bda0a1c0c90ab2372c3d58019047e13ec7c980c1006205b40e640c992c6006429a80c91ebe043e1ca8998819303244cf8627021d03264d3803180623be40648012822b)))) (q (q (ReplayFast.packedGroup 6 0x53400e803102ca03c42a5809d01be02ac65680c9195100c6007801d0b6a005c2a78030803b003c5348082802f152c0074003801e005c06b8379029a07dc058817b00ce00747c880e100c21614111854f00050076007801701ae05340fb837907f205ec534815d0356003c6d681f71cfa0072033c00f0a0e296400780171b5a035c0a681f706f20fe40ae81ab00ce0076068801c80cf003c07c800f002e0c8c18080d7029a07dc1bc83f90a0e3e4407080670f86097c11e85450a9a016c7614067801e00ae7c880298a9602b200bc37901fa003c033831706463e44052850705460534014802b002e0fba015c00f00ce3e440a6850705460294191831700520b0c01580a9010e1f0c03b40a98712003a015c00f05e6153c7d04029801e07dc1bc83f90dfe341c014802b1daa32c42a580a880570de4180802b0d6a1f0c0774029801e341c00b8d19005604c404284c7005103f631b81da80f3100c03c40f982f639f2033c10100cd03be2dc825e80cf019c075c449001d02ce0fb8da71bd5019e0078323029a07dc1bc83f902f639f4059806706020bec14d82dd001e16e40778fb308fa299c07540ef801e16e449d8ed90b2603ae1158ec31c021ad2059c1db0166182c2df4067801e0de404985d7004e152c00780eb1dae05ec73e81f7029a0284033875300f2097c218854308d902860078507029a148422f82bf0279024e226800e8013201c0048ee8801f003c0c2409181560392018c021004a0b8c0678daa804b02dc0088d9c804303bc662401b86de3e1a007c187000b003c010817b012600c402980750646001404280c7099632b2002c17b0062113c04980350122006c00280a100ea00941c8807f01721dd404a82d30e72173408480f500e500860bd802081e7107c23640f1886a334205ec4371b61027e04f897f017a258a036c69700d902be7008a9481472cb452585f9162d0206290871705ea028a022c4d706c100d613f80a101e202bc0fb80810a4e0114130844d01f200d408f8162806b011407880fd00a6031c831828304fe03cc01a8ae081fb053c0138ddc81f30dec70b8f9f20e2046c1e440af84ee09fc525408184ee0a0c13f80af01022932057c28304fe03c40579063165d02be07881f7008a09840e9810b0c2a02ba079c17b01f10116079844d008903e614189c8815b057c0434045808a02b40fb826101f103ce07e845101e503f607e8261015a011482f845881fb098422480ad008a07dc07cc47b030903ce141827f165903c613f830c81df33240648cba81d3331466480c1198102065258dad1659003e0bd800e807b00f41db855b0101039e16280e71afa12546c340e78922043a06fc0d5133d01fe03f827f0969007600e8fb280230f6c00840d58b960042067c3dd002103261ec8010818f12fc00840c587ae0042061c3d5002103061e98010816f0f7c008407786860452039c319028101c6039800e80db03c400740638b1a0492021cb2d00862ddc03883550d7e0c3c03683c303da1dc43b984cd16d21d946e790570d0a01dc4f080b715c2018c17e9043156502de06f809080ef08340484071965a010c5bb8355016d010e596830f02ce01c403b8b791c96372c3a78771101a394402189e1011a33ea03bc07104b20242038cb2d15c20d3c03b807116f2380455980550702267a038c99f15c22cb4187811316d20244290851f07da1a7428286c302ce05f422f814d00e213cc21784ac80ef024437b80b680e30c3c048810d09721534263801100ee03a45bc81a500e22aca05bc1e316f102ae03b8010813b34546c28135195d021e04e808701cd02a609c9068813f09fc141826d1525027607385a7026204d463f404d820a0132043c12f026e04cc64040839c2a03e41db408180be10bc01683c880f3021c008406385260da418a834f01e500be22f8eba802b3afc198809e80270dac0c887711b8e0c5428f85a11f1206ec084869d03c2014a008c98d002a00444e6801316962c441b58b3904fe2bea008c081162200bc5028449002100be0bd808080272c440098081005e1be437b8b451692263400a8b391562018a017c01500260e0c040802f031e2d22017cb39131a004c05b862506aa00bc7fc8b44805f3e2c009c015140a004c588401588920202009c98d0023004403c8b38802302042a78083168a2ce41b480a7169202040e489cd01162d2c6e48a9f06f205340138d3b1f5a164400a861d14aa17941a88011005e004a00ac379029a009c0fb80ef002a175c04281b903ad020e228808080f3020457b8079153e020c1428279168a295436f8dad169610845a4408381020da40248b4b0dbe06945a280a7169101e657b826f03c901ce28286c30986117c34b8aeb19da2532035cdc5080e077a031c17b1399016662f899880231924008404d8d2e4162024c51f01a9011613f804880872de47c48a188083130c759402d8a0600b201dca5b06ae2d82014cd1f06163422012c285117d00860c3814f08be14340a3843b081e011402680210202008c01d81dd01063c9c23c80c6804301340228187001e051c132831d029e10ec20780c30d86143421f845f01fa0274049852d0b9a0b7c34280210daa00a403980591d660ac425b8eff08ea329c2d9833d1e4e19cc114819b004a0324031402580f202a40558025055d00a60a3818705be) (q (ReplayFast.packedGroup 6 0x40f40034085917e001a03dcab1000d01d66e4800680db3fcc003406b817e001a032c099000d018e072800680c301d4003404381062cb2020c08313c100be041828a803b0a14003401981062d72009c083000e004450c8ea713c205340218b09004e2de4362837d01162ddc1aa8019003a2acc005801300a500660038083004e2de40218b0906fa022c5bb83550d8a0da400c8a6f071e3fcc3b88b5d1b9601aa013c0270037372c00d8dc5160a00dc0208052804f001c3b88fbc8023020c59680111401006e6e5835905ca014a008c083000e03ac58b80110036006452580a3013600b40038a95004e02fc1b9808e8037020c0038011005e007c015807d15de02bc04f8feb003500be041800701d62c5c0088b31012602ac016809f152a02fc06d832501c61474312872f00a610ac6e5801b15dd00b60148e00804f020c003809f041e2a52008c01101d62c5a008c007010605f45998dc9152a104400880a30bea01845984011800e020c208817d1666372454a814d00ca1bfc0318093004e004400e8e7b1c9e049c017802c80cb001c0be8b331b922a5403080638126020c0038a4b0136006459980910e5e372c056806300a501863618001003a2bbc83a808d00a501660038b631b922a8a00ec14d0109000e003801d0006287455889ae809b001c1a9849300f500fe7de800680732b2401487bc800f001c4bf401581260352009ce49006e00e2003c083000e004c4b58005126e02dc575814f01d6264c4cf825d12a200544ba837b01520a5401f81c103f201340ca4015800e004c4b58005126e03ac4c984ff016e1a5c00a89a7061e0554271877101ea371c03280588027001c00a89a706d603ac4c98005020e24da003c083002a269c4cf893f002624dc07589930162001a009c015134e02dc009896b011a040c4cc907512e9005604180b700da25ac00a893f00fa021c4b1809f00aa25d200ac083016e01b401580eb1326267c1d0806112a224dc13d85f91e02005205bc083133e03ac4c989a5043e200c39180d880270d3c00940859bba0002033c02b1c9100c6018845f00b6000c015808500ce159c0e7858e81531b0c6c9406380b60d62012c02500c500be02d802e8073008c01c4085805605da033c05b0305018e02d806680c300ac126405f81060a32010c0211401011e03a80de808304240208010807b026c13d8f57025a1dda010ca1d1fe62832008c085002e035c01080270012017c0238011018e04d402980e9173a01840548e8a802300840418cc51b5603140558da5133e3d34016864b01790026075809301da00246908bdb17ba032406080b71a36347401e8c88801300241ff8031002e018a004c017012632245ed8bdd1a3e00440618d1b1a3a002401180fe81db005c68f4063810a2f6c5ee8d1f1912004405b8d1b1a42018c02f40af817e02ba073c00102f903860148d5e81bf0a0c04c82bb02b1035e04185d681a300c427940cf9f020fda065c369074502ce14782d9051902c618c897e805b00b40588017005236a40618dae80c703cc031402d805a02c60148ccc805b00a40168011002e36ba016c0eb016200b46288c290b1a082a016c0b3005a38746dc8009029100b6631842f005902ce0148da0816302c465c80eb172a17146318e1d004640140a440b1802e02dc0148dae815b2ccc1728a00804b008c22f8214804300840128dab019e366a054c0230221029649f8a19135e072450040819a6a3eba017c061004600ba007c081001d00f601e800e8027004c00740a18252003a016c02d001d0276204800e8117063c00740878116003a03ec1a5001d01e6106800e80ef078400740698c5e003a032cdd1001d0186290800e80bb13240074041898e003a018c523001d00ae37b800e8053153c00740238a8e003a00ec507001d000e282800e8003003c283814d02f607dc0018001003a2a440118f9101c200a41bc829b069a13b41708317001e2f0c5c5813b1822153460f4029801e0c6c0938028804700740658022803b003c00e8003036e048418d806500d200040bd814d0a96014c030807701cd0076007800300ba01940db831b00550006007800302f6141c0008f9105463b3c01881b700ca0c6c2a5801c8063003c070811908ca152c0404001801e000c000806900ca117c0204001801e03ec290800302f6141c0a68a9101c200c403c8ddf048e38cc007803100020a040f04079820202ca000c32303ee02c41a68001044e1bfc18b8c1e8063003c0fb8e130b823a9474c837905ee0bc435880b10002089c01386ff098e01e200ece7d010d000e0078003063a048400b8031003a07dc0bd807d037e01e46588d891a1639ec0938d830186114c73e8457014101f603e808388a2003a03ec00f00060c7400b8031003a05ec0a686ff0a4a0b0c03e808701da12a203ec251024e08147b98e1080f333cc19d813f1f7d01de07682c280bf19c402f82ff1911017e09d81351a0100de2a6800e80633d8c007401d803a000c01b803080b7130c0074037801e148401b808500fa131c02d4031801e00dc18e8121034a05ec042807d00be1324030401d802e003c0188003063a04840e281a502f6007403040679f6a003a030c053024e1ae4073401d801e36b400e855f087100760078079089a0072018c00f089a003c001831d024207146d686c30a0e) (ReplayFast.packedGroup 5 0x2e01a80008013000401a8003011e1d043998065000f018403140038002010c00289cb01d62c5c03d8b31000603dc01c40038002010c0758b17000a011c4e5400181d60044009801d000e000c0008aff00ae01240358b63005a2a8a000c17d0022000c1b480210026026c003801d00022c2c1298a7500ae01246dd80b900d62df43b88ab7095219143b2812300650006008800306d200840038013003a00045208057009201ac53b807d14510006000808d00060044009801d00a6076409540018022000c0098007003a0484000812b00ea014c0188ab9161a01545724003800e0044009801d141a27e4001801f06ca26bc04d8021143a27b41d78dbb0ee21dcc3bb87630e3e002418e89f500020384005806900561a1469d80970446084a005c9f313f227d41498011069e371c361814d002600740258a1f070a0fa411d8627008a1a7432981f10bda03741a68d3b1b6a034433d80370c823cb2004c0110026007400389f9141a007c4d78dbb0eee1c7c3b88dc706ca026c50e802113da0024046804a80130044009801d00d200ac34a8fe10bda182432986250826033c0938008800f0044009801d00160a5400d8a0d003e26bc0138a1d000e02ec4f681ef0066032a013c01b141a007c4d781030015007e0098011013201ec033401b80220da400f80130136002c7a8817d0206006c3b880d8803700441b48013003a372c3af8dc500a6006c5be8595085620840138ab6803f00441b4800b0026007400f8b6106aa2e8c3b88dcb0ebe37140298f5100362d8c2ca842b10422a8c013c62503e201ac120401f8022021c0138b62801700f407380a50022004c00e801f15aa0d3c5d187711b960da402c8aa300d6002c0b4805302121ac403b401f802202941b4803d0026007404c809b003e2b8c4f18001010a2ada00fc17d007a007c00980a500220074000807515ca2ae4042c31500d60184042407580220da4009807514fa064400d8770814b00f40088013003a28344fa834f014e287400f80cb014a287c1c780010eee27cc38f86270ca617b40148d3a814f0044009801d017601ec0f78001135d00f6008803d141a27b4036802100cf28741b1808b019500f601e8a5b15aa00441b480131eae1dc46e58dc5062a006c0298b6300ce16545b081b3154500f600883690026007404d8021146a29d41a7838f0ee200f40438a76807b006c0084021802600f400840078042001a023c047000d00f601e8006807700ec0034083810602ca052c08301490246048800680ff01fc0034035806a001a039c073000d028e0a180068017002c003409f856a001a04dc0a7000d02660e48006811f))) (q (q (ReplayFast.packedGroup 4 0x1dc43bb87650e3e00344e2830f05b606bc12f8625002a1952006c1f706fe3e7c069814f20e201442c2805301061894007400b8012000400280eb13a6000c020801d0016278c03680bb136a0d9c80589bc801700041c1808a8013000c1a98001000a053c004800d02de01bc07580191546002c1f4851b00a60ac4012400b80020014006806f0012002c5b1400d81d60032007c36b1f5e146c6df400d801e002400183530002053c00c8aa3013e1dc43b98dc700162d8c026906b01ee014c56a809300f201c45b0400b80060d4c0048aa3013e1dcc6e7873506ce002c00083830022022c5b0850120b6415c24f80f50d0a2b54066805f0019004600c8001000a02d40c9802f007600ac670400f80120004002801101d6003c5b1807d201600ea007c00101d6004c7cf81090012002c00183531f5e1dc43ba879d0e72005c56a800f08b6117c188805301260ee428d80c7092d005e0008f9f0212000c07b8072801f00040a7802301d6004c04e80d10eee1ccc3b987350012002c0018353001e39340ab809116c203d402e8144801f027400080eb06fe3e7c002814f032637741f0859f002e020c00783c080270024005800306a618943228b6306d63ebc3b887731b8e1cd437284cd0a36056c822805301ea2b5422f805b035a0282008c0eb0031) (ReplayFast.packedGroup 2 0x3e7c0848009000a010400180eb13a6007400589e506d602ec4f186c3029e074c148800d069e26fc6ee89c5061e36ec3fa83210ee2014c030807f0eca047404a82db1de206bc049808901ae013a006c00100120014020800301d6274c00e800b13ca0dac05d89e303a60a440fb8f9f02120dfc06986c31f5e)) (q (ReplayFast.packedGroup 1 0x24000800500162794020800301d6274c003800d137a189c00e836b0176278c3bb871f0ca617b40148fe0800f007405180810eee1ccc003400d8002) (ReplayFast.packedGroup 0 0x3007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23749 : (runProg 6 (evenMask 217) (s23749,get4 s23749 0) p23749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h94 h96 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23749 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1091,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1091,Z1091⟩,⟨Z1864,Z6460,Z1864,Z1864⟩,Z2757⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4378 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1219 20),Z5523,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u106 Z2183 106),Z6757,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u106 Z503 106),Z4678,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,Z5678,Z1410,Z1410⟩,⟨(R u45 Z2339 45),(R Z7187 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4857 u72 72) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),Z5960,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z7703,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u72 72) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5420 u96 96),Z1134,Z1134⟩,⟨Z1957,Z6536,Z1957,Z1957⟩,Z2785⟩,⟨⟨Z268,(R (R Z4459 u60 60) u124 124),Z268,Z268⟩,⟨Z1307,Z5553,Z1307,Z1307⟩,⟨Z2225,Z6818,Z2225,Z2225⟩,Z3016⟩,⟨⟨Z558,Z4715,Z558,Z558⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5740 u60 60) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2409 109),(R Z7387 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3337⟩,⟨⟨Z926,(R Z4899 u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7762 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R Z5451 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u103 Z2021 103),Z6596,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2831⟩,⟨⟨Z321,(R Z4530 u96 96),Z321,Z321⟩,⟨Z1348,(R (R Z5595 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u12 Z2260 12),(R Z6855 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4783 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7560 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3455⟩,⟨⟨(R Z984 u84 84),Z5125,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z6188,Z1800,Z1800⟩,(R u113 Z2616 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4244 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z5495,Z1201,Z1201⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6684,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u104 Z2876 104)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4580 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1388,(R (R Z5647 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2315 109),(R Z6981 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z710 80),(R Z4822 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1510 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),(R Z7651 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨(R u20 Z1002 20),(R (R Z5187 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1840 u40 40),(R Z6400 u64 64),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u113 Z2708 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5279,Z1113,Z1113⟩,⟨(R u109 Z1905 109),(R Z6489 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2769⟩,⟨⟨(R u1 Z195 1),(R (R Z4410 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5531,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u106 Z2187 106),(R Z6778 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z2967 u42 42) u60 60)⟩,⟨⟨Z512,(R (R Z4683 u60 60) u124 124),Z512,Z512⟩,⟨Z1414,(R (R Z5702 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7277 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3317⟩,⟨⟨Z830,(R Z4863 u72 72),Z830,Z830⟩,⟨(R Z1627 u16 16),Z5984,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7717 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u94 94),(R (R Z5428 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1966 104),Z6552,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2802⟩,⟨⟨Z290,(R Z4471 u96 96),Z290,Z290⟩,⟨Z1323,Z5573,Z1323,Z1323⟩,⟨Z2232,Z6829,Z2232,Z2232⟩,Z3037⟩,⟨⟨(R Z562 u76 76),(R (R Z4723 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7495,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3375⟩,⟨⟨(R Z932 u84 84),(R Z4903 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z7790 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4174,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R Z5460 u96 96),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6640,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2840⟩,⟨⟨(R u103 Z341 103),(R Z4537 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1355 u94 94),(R (R (R Z5605 u60 60) u96 96) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u106 Z2279 106),(R Z6873 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4802 u72 72) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2478 104),Z7582,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3462⟩,⟨⟨(R u20 Z990 20),(R Z5144 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1815,Z6212,Z1815,Z1815⟩,(R u20 Z2644 20),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1205,(R (R Z5500 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u106 Z2166 106),Z6696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2881⟩,⟨⟨(R u1 Z408 1),Z4602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R Z5654 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R Z7067 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3254⟩,⟨⟨(R Z745 u16 16),(R Z4834 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z7672 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩,⟨⟨(R u20 Z1006 20),(R Z5211 u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u104 Z1851 104),Z6416,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 Z2726 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5299,Z1119,Z1119⟩,⟨Z1924,Z6508,Z1924,Z1924⟩,Z2776⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5537 u96 96),Z1254,Z1254⟩,⟨Z2198,Z6800,Z2198,Z2198⟩,(R u106 Z2982 106)⟩,⟨⟨(R u12 Z522 12),(R (R Z4699 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2364 109),Z7344,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6004,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7731 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6565 u64 64),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2820⟩,⟨⟨(R Z295 u72 72),(R (R Z4503 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,(R (R Z5578 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2238,(R Z6838 u64 64),Z2238,Z2238⟩,Z3044⟩,⟨⟨(R u12 Z569 12),(R (R Z4728 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7505,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3393⟩,⟨⟨(R u20 Z941 20),Z5072,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u106 Z1755 106),(R Z6098 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2602 113),(R Z7829 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4186,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z5467,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6656,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z2853⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R (R Z5614 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6894,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),Z7625,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3496⟩,⟨⟨(R u20 Z994 20),Z5159,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,(R (R Z2676 u84 84) u124 124),Z3818⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4334,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1210,Z5504,Z1210,Z1210⟩,⟨(R u106 Z2174 106),Z6719,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u104 Z2885 104)⟩,⟨⟨(R u65 Z447 65),Z4607,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5661 u96 96),Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z7107,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R u80 Z756 80),(R Z4840 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z7684 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨Z1042,Z5229,Z1042,Z1042⟩,⟨(R u104 Z1855 104),Z6436,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2742,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3994 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R (R Z5307 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1947 u40 40),Z6524,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2781⟩,⟨⟨Z262,Z4435,Z262,Z262⟩,⟨(R u93 Z1287 93),(R Z5541 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z6807,Z2212,Z2212⟩,(R u106 Z2992 106)⟩,⟨⟨Z554,(R (R Z4710 u60 60) u124 124),Z554,Z554⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5723 u96 96),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2386 45),(R Z7352 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6020,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7748,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4043 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R Z5443 u96 96),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6580,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u103 Z2827 103)⟩,⟨⟨Z300,(R Z4515 u96 96),Z300,Z300⟩,⟨Z1341,(R (R Z5585 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2242,Z6843,Z2242,Z2242⟩,(R Z3048 u124 124)⟩,⟨⟨(R u12 Z579 12),(R Z4770 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7521 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3434⟩,⟨⟨Z980,Z5109,Z980,Z980⟩,⟨Z1765,Z6152,Z1765,Z1765⟩,(R u113 Z2612 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6672 u64 64),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z356,Z4556,Z356,Z356⟩,⟨Z1380,Z5638,Z1380,Z1380⟩,⟨(R u45 Z2305 45),Z6959,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z693 u16 16),(R (R Z4815 u72 72) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z7637,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨(R u20 Z998 20),Z5179,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,Z6284,Z1832,Z1832⟩,(R (R Z2680 u84 84) u124 124),Z3826⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4354,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1215,Z5508,Z1215,Z1215⟩,⟨(R u106 Z2178 106),Z6741,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z491,Z4615,Z491,Z491⟩,⟨Z1406,Z5674,Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R Z7127 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3298⟩,⟨⟨Z776,(R (R Z4853 u72 72) u96 96),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7691,Z2522,Z2522⟩,Z3618⟩,⟨⟨(R u93 Z1076 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6449,Z1859,Z1859⟩,Z2750,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,(R Z5266 u96 96),Z1095,Z1095⟩,⟨Z1868,Z6468,Z1868,Z1868⟩,Z2762⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4380 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1220 20),Z5527,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u106 Z2184 106),(R Z6763 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2942⟩,⟨⟨(R u106 Z504 106),Z4680,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1411,(R (R Z5695 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7237 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4858 u72 72) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1595 93),Z5964,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R Z7704 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,Z5425,Z1137,Z1137⟩,⟨(R u104 Z1962 104),Z6541,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2786⟩,⟨⟨Z270,(R (R Z4460 u60 60) u124 124),Z270,Z270⟩,⟨Z1316,(R (R Z5556 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2229,Z6822,Z2229,Z2229⟩,Z3018⟩,⟨⟨(R Z559 u76 76),Z4719,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R Z5741 u96 96),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7390,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3339⟩,⟨⟨Z927,(R Z4900 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6057,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z7776,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4146 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,(R Z5455 u96 96),Z1175,Z1175⟩,⟨(R u103 Z2022 103),(R Z6600 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z322 u39 39),(R Z4531 u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1349,Z5596,Z1349,Z1349⟩,⟨(R u106 Z2269 106),Z6863,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4799 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5782,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z7567,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3456⟩,⟨⟨(R Z985 u84 84),Z5129,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),Z6192,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2617 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),(R (R Z5496 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6686 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2877⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4583,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1389,(R (R Z5650 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2316 109),Z7022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1553,(R (R Z5815 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z7659 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨(R u20 Z1003 20),(R (R Z5190 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u104 Z1845 104),Z6404,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2713 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5281,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z6492 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2773⟩,⟨⟨(R u65 Z221 65),(R (R Z4411 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5532 u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u106 Z2188 106),Z6793,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u12 Z513 12),(R (R Z4684 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1416 12),(R (R Z5705 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7285,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z5988,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7722 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4027 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u94 94),Z5429,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,Z6556,Z1969,Z1969⟩,Z2809⟩,⟨⟨Z291,Z4478,Z291,Z291⟩,⟨Z1327,(R (R Z5574 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2235,Z6830,Z2235,Z2235⟩,Z3038⟩,⟨⟨(R Z563 u76 76),(R (R Z4724 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5745 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),Z7496,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3384⟩,⟨⟨(R Z933 u84 84),Z5058,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1736 u42 42),Z6074,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),(R Z7822 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R (R Z4178 u60 60) u124 124),Z88,Z88⟩,⟨Z1181,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6644,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z2841⟩,⟨⟨(R u103 Z342 103),(R Z4538 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u94 94),(R Z5606 u96 96),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6876,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4804 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z7587 u64 64),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3463⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,(R u20 Z2647 20),Z3813⟩⟩,⟨⟨⟨Z139,(R Z4326 u96 96),Z139,Z139⟩,⟨(R u20 Z1206 20),Z5501,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u106 Z2170 106),(R Z6700 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u104 Z2882 104)⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z5658 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z7083,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3255⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5859,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z7677 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u20 Z1007 20),Z5216,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1852,Z6424,Z1852,Z1852⟩,Z2731,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R (R Z5300 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1943,Z6512,Z1943,Z1943⟩,Z2777⟩,⟨⟨Z244,Z4423,Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z5538 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z6801,Z2199,Z2199⟩,(R u106 Z2989 106)⟩,⟨⟨Z531,(R (R Z4700 u60 60) u124 124),Z531,Z531⟩,⟨(R u20 Z1424 20),(R Z5716 u96 96),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2365 109),Z7346,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6008,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7734,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,Z5439,Z1149,Z1149⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6567 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z296 u72 72),Z4506,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R (R Z5581 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,Z3045⟩,⟨⟨(R u12 Z573 12),Z4730,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2424 109),Z7506,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3395⟩,⟨⟨Z954,Z5096,Z954,Z954⟩,⟨(R u106 Z1756 106),(R Z6100 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2603 113),Z7835,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4194,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5468,Z1193,Z1193⟩,⟨(R u104 Z2067 104),Z6660,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u103 Z346 103),(R Z4546 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1362,Z5619,Z1362,Z1362⟩,⟨(R u45 Z2301 45),(R Z6900 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4811 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5805,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),Z7633,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3505⟩,⟨⟨(R u20 Z995 20),(R (R Z5162 u60 60) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1826,Z6268,Z1826,Z1826⟩,(R Z2677 u84 84),Z3820⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4345,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1211,Z5505,Z1211,Z1211⟩,⟨(R u106 Z2175 106),Z6724,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u104 Z2886 104)⟩,⟨⟨Z455,(R (R Z4610 u60 60) u124 124),Z455,Z455⟩,⟨Z1402,Z5666,Z1402,Z1402⟩,⟨(R u109 Z2328 109),Z7111,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R u80 Z757 80),(R Z4845 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z7686 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1856 104),Z6440,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2745,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3999 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z5309,Z1128,Z1128⟩,⟨(R Z1948 u40 40),Z6528,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2782⟩,⟨⟨Z263,Z4446,Z263,Z263⟩,⟨(R u93 Z1292 93),Z5545,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,Z6812,Z2214,Z2214⟩,(R Z2994 u124 124)⟩,⟨⟨Z555,(R (R Z4711 u60 60) u124 124),Z555,Z555⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5724 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2394 45),(R Z7361 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3331⟩,⟨⟨Z883,(R (R (R Z4895 u60 60) u72 72) u124 124),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6024,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7753 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4046 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z5444,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6584,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2828⟩,⟨⟨Z302,(R Z4518 u96 96),Z302,Z302⟩,⟨Z1342,(R Z5587 u96 96),Z1342,Z1342⟩,⟨Z2247,(R Z6847 u64 64),Z2247,Z2247⟩,(R Z3049 u124 124)⟩,⟨⟨(R u12 Z580 12),(R Z4774 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5775,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3436⟩,⟨⟨Z981,Z5111,Z981,Z981⟩,⟨(R Z1788 u39 39),Z6160,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2613 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4238,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,(R (R Z5478 u60 60) u124 124),Z1198,Z1198⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,Z2873⟩,⟨⟨Z359,Z4566,Z359,Z359⟩,⟨Z1381,(R (R Z5640 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z6966,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z694 u16 16),(R Z4817 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5810,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z7638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨(R u20 Z999 20),(R (R Z5180 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,(R Z6290 u64 64),Z1833,Z1833⟩,(R u49 Z2682 49),Z3827⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4359 u60 60) u124 124),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1216,Z5515,Z1216,Z1216⟩,⟨(R u106 Z2179 106),(R Z6747 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u106 Z492 106),Z4618,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z7165,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3304⟩,⟨⟨(R u80 Z807 80),(R (R Z4854 u72 72) u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),Z5871,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R Z7696 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩,⟨⟨(R u93 Z1077 93),(R Z5259 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1861 104),Z6451,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2751,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R (R Z5274 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,Z2764⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4386,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1221,(R (R Z5529 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u106 Z2185 106),Z6768,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z2946⟩,⟨⟨(R u106 Z505 106),(R (R Z4681 u60 60) u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1412,(R (R Z5699 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7241,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4859 u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R Z1604 u96 96),Z5968,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2530 49),Z7712,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R Z4014 u72 72),Z35,Z35⟩,⟨Z1140,Z5426,Z1140,Z1140⟩,⟨(R u104 Z1963 104),Z6544,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2787⟩,⟨⟨Z281,Z4463,Z281,Z281⟩,⟨Z1317,Z5557,Z1317,Z1317⟩,⟨Z2230,Z6823,Z2230,Z2230⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z560 u76 76),Z4720,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5742 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z7489,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3341⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4901 u60 60) u72 72) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,Z6059,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z7781 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,(R Z5458 u96 96),Z1177,Z1177⟩,⟨(R u103 Z2029 103),Z6632,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z323 u39 39),(R Z4534 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,(R Z5599 u96 96),Z1353,Z1353⟩,⟨(R u106 Z2270 106),(R Z6868 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4800 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2471 80),Z7572,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3458⟩,⟨⟨(R Z986 u84 84),(R (R Z5135 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),Z6200,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2628,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,Z5498,Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R Z6688 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u104 Z2878 104)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4597,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1391,(R (R Z5651 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z7029,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z722 u94 94),(R Z4825 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1554 29),Z5853,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z7668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R u20 Z1004 20),(R (R Z5191 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1847,Z6408,Z1847,Z1847⟩,(R u113 Z2714 113),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R (R Z5282 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6496,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2774⟩,⟨⟨(R u65 Z226 65),Z4414,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z5533 u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2189,Z6794,Z2189,Z2189⟩,(R u106 Z2978 106)⟩,⟨⟨(R u12 Z518 12),Z4687,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u20 Z1418 20),(R (R Z5706 u60 60) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7341,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5992,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z7725,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u94 94),Z5430,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,Z6560,Z1975,Z1975⟩,(R Z2810 u39 39)⟩,⟨⟨Z293,Z4498,Z293,Z293⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨Z2236,Z6832,Z2236,Z2236⟩,Z3042⟩,⟨⟨(R u12 Z567 12),(R (R Z4726 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1472 29),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),(R Z7500 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3385⟩,⟨⟨Z934,Z5059,Z934,Z934⟩,⟨(R u106 Z1749 106),Z6076,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2589 49),Z7825,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4179 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,(R Z5462 u96 96),Z1184,Z1184⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6648,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z2844⟩,⟨⟨Z343,(R (R (R Z4542 u60 60) u96 96) u124 124),Z343,Z343⟩,⟨(R Z1358 u94 94),(R Z5607 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6877 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4807 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5802,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u80 Z2480 80),Z7618,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3464⟩,⟨⟨(R u20 Z992 20),(R (R Z5154 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,(R Z6232 u64 64),Z1820,Z1820⟩,(R Z2649 u60 60),Z3814⟩⟩,⟨⟨⟨Z141,(R Z4327 u96 96),Z141,Z141⟩,⟨(R u20 Z1207 20),Z5502,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u106 Z2171 106),(R Z6708 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u104 Z2883 104)⟩,⟨⟨(R u65 Z440 65),Z4605,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5659 u96 96),Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z7095,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩,⟨⟨(R Z748 u16 16),(R Z4836 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7680,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u20 Z1008 20),(R (R Z5219 u60 60) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1853,Z6428,Z1853,Z1853⟩,Z2734,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3963 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z5302,Z1124,Z1124⟩,⟨(R Z1945 u40 40),Z6516,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2778⟩,⟨⟨Z247,(R Z4426 u96 96),Z247,Z247⟩,⟨(R u93 Z1281 93),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z6805 u64 64),Z2209,Z2209⟩,Z2990⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨(R u12 Z1425 12),(R Z5719 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2383 45),Z7347,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z7735,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,(R (R Z5440 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6568 u64 64),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2822⟩,⟨⟨(R Z297 u72 72),Z4507,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1336,Z5583,Z1336,Z1336⟩,⟨Z2240,Z6841,Z2240,Z2240⟩,(R Z3046 u124 124)⟩,⟨⟨(R u12 Z574 12),(R Z4754 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1476 29),(R Z5752 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,(R Z7511 u64 64),Z2435,Z2435⟩,Z3397⟩,⟨⟨Z962,(R (R Z5099 u60 60) u124 124),Z962,Z962⟩,⟨(R u106 Z1758 106),Z6136,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2604 113),Z7844,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,(R (R Z5470 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u104 Z2068 104),Z6664,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R Z347 u72 72),(R Z4548 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,(R (R Z5622 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2303 45),Z6947,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3195⟩,⟨⟨Z671,(R Z4812 u72 72),Z671,Z671⟩,⟨(R u29 Z1504 29),Z5806,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z7634,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3506⟩,⟨⟨(R u20 Z996 20),Z5163,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1827,Z6272,Z1827,Z1827⟩,(R (R Z2678 u84 84) u124 124),Z3821⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4346,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1212 20),(R (R Z5506 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u106 Z2176 106),(R Z6730 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2888⟩,⟨⟨Z459,(R (R Z4611 u60 60) u124 124),Z459,Z459⟩,⟨Z1403,Z5667,Z1403,Z1403⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,Z3292⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R Z7687 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨Z1065,(R (R Z5244 u60 60) u124 124),Z1065,Z1065⟩,⟨(R u104 Z1857 104),Z6444,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2748,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4006 u72 72) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R (R Z5310 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z1950 u40 40),(R Z6529 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2783⟩,⟨⟨Z265,Z4447,Z265,Z265⟩,⟨(R u93 Z1293 93),Z5546,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,Z6813,Z2223,Z2223⟩,Z2999⟩,⟨⟨Z556,(R (R Z4712 u60 60) u124 124),Z556,Z556⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5738 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2395 45),(R Z7369 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩,⟨⟨(R u20 Z894 20),(R Z4896 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z7758 u64 64),Z2574,Z2574⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4047 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5445,Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z6588,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z303,(R Z4519 u96 96),Z303,Z303⟩,⟨Z1343,Z5589,Z1343,Z1343⟩,⟨(R u12 Z2249 12),Z6849,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u12 Z581 12),(R Z4778 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7556 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3452⟩,⟨⟨Z982,(R (R Z5112 u60 60) u124 124),Z982,Z982⟩,⟨Z1789,(R Z6168 u64 64),Z1789,Z1789⟩,(R u113 Z2614 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4242 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z5479,Z1199,Z1199⟩,⟨(R u45 Z2096 45),Z6680,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u104 Z2874 104)⟩,⟨⟨Z365,Z4567,Z365,Z365⟩,⟨Z1382,Z5642,Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z6971,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R Z695 u16 16),(R Z4820 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z7639,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3534⟩,⟨⟨(R u20 Z1000 20),Z5182,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,(R Z6292 u64 64),Z1834,Z1834⟩,(R u49 Z2688 49),Z3829⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4366,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1217,(R (R Z5518 u60 60) u124 124),Z1217,Z1217⟩,⟨(R u106 Z2180 106),Z6748,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u106 Z495 106),Z4619,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1408,Z5676,Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z7177,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4855 u72 72) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1592 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z7698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u93 Z1082 93),(R Z5263 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1862 104),Z6452,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2753,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,Z5276,Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6484,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2768⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4406,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z5530,Z1231,Z1231⟩,⟨(R u106 Z2186 106),Z6772,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z2953⟩,⟨⟨(R Z506 u76 76),(R (R Z4682 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,Z5701,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7247 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4862 u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1617,Z5980,Z1617,Z1617⟩,⟨(R u49 Z2532 49),Z7716,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4015 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u94 94),Z5427,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1965 104),Z6548,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2796⟩,⟨⟨Z282,(R Z4470 u96 96),Z282,Z282⟩,⟨Z1322,Z5558,Z1322,Z1322⟩,⟨Z2231,(R Z6828 u64 64),Z2231,Z2231⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z561 u76 76),(R (R Z4722 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5743 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z7490,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3373⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4902 u60 60) u72 72) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1733 u42 42),Z6060,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2579 49),Z7789,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1179,(R Z5459 u96 96),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6636,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z2835⟩,⟨⟨Z340,(R Z4536 u96 96),Z340,Z340⟩,⟨(R Z1354 u94 94),(R Z5604 u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2273,Z6869,Z2273,Z2273⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4801 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5785,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z7577 u64 64),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3460⟩,⟨⟨Z988,(R Z5139 u96 96),Z988,Z988⟩,⟨(R u103 Z1810 103),Z6208,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u20 Z2638 20),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4319,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1204,Z5499,Z1204,Z1204⟩,⟨(R u106 Z2165 106),Z6692,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u104 Z2880 104)⟩,⟨⟨Z406,Z4599,Z406,Z406⟩,⟨Z1392,(R Z5653 u96 96),Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R Z7030 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨Z724,(R Z4826 u72 72),Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z7670,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩,⟨⟨(R u20 Z1005 20),Z5208,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u104 Z1849 104),Z6412,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2720 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z5283,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6500,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2775⟩,⟨⟨(R u65 Z232 65),Z4418,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5536 u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2197,Z6795,Z2197,Z2197⟩,Z2979⟩,⟨⟨(R u12 Z519 12),(R (R Z4698 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),(R Z5712 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2363 109),(R Z7342 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5996,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7729 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4034 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u94 94),(R Z5432 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6564,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2817⟩,⟨⟨(R Z294 u72 72),(R (R Z4502 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,Z5577,Z1329,Z1329⟩,⟨Z2237,Z6833,Z2237,Z2237⟩,Z3043⟩,⟨⟨(R u12 Z568 12),(R (R Z4727 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R Z5748 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7501,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3392⟩,⟨⟨Z936,(R (R Z5070 u60 60) u124 124),Z936,Z936⟩,⟨(R u106 Z1753 106),Z6080,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2591 49),(R Z7826 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4180 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R Z5463 u96 96),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6652 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z2847⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u94 94),Z5612,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2298 45),(R Z6880 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4809 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5803,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z7622 u64 64),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3465⟩,⟨⟨(R u20 Z993 20),Z5156,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z6244,Z1821,Z1821⟩,(R Z2675 u124 124),Z3816⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4328 u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1209,(R (R Z5503 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u106 Z2172 106),(R Z6712 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2884⟩,⟨⟨(R u65 Z446 65),Z4606,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2324 109),(R Z7106 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u80 Z755 80),(R (R Z4838 u72 72) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z7681 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R u20 Z1009 20),Z5221,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1854,Z6432,Z1854,Z1854⟩,Z2736,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3990 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z5304 u60 60) u124 124),Z1125,Z1125⟩,⟨(R Z1946 u40 40),Z6520,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2780⟩,⟨⟨Z261,Z4431,Z261,Z261⟩,⟨(R u93 Z1286 93),(R Z5540 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z6806,Z2211,Z2211⟩,(R u106 Z2991 106)⟩,⟨⟨Z551,(R (R Z4709 u60 60) u124 124),Z551,Z551⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2385 45),Z7351,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7740 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z5441,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6576,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z299 u72 72),Z4510,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1337,(R (R Z5584 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2241,Z6842,Z2241,Z2241⟩,(R Z3047 u124 124)⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1477 29),Z5756,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7516,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3399⟩,⟨⟨Z979,(R Z5104 u96 96),Z979,Z979⟩,⟨Z1761,Z6144,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z7848 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4206,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,Z5475,Z1196,Z1196⟩,⟨(R u104 Z2073 104),Z6668,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u104 Z2869 104)⟩,⟨⟨Z354,(R Z4550 u96 96),Z354,Z354⟩,⟨Z1376,Z5623,Z1376,Z1376⟩,⟨(R u45 Z2304 45),Z6954,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z692 u16 16),(R Z4814 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5807,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),Z7636,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3519⟩,⟨⟨(R u20 Z997 20),Z5178,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,Z6276,Z1828,Z1828⟩,(R (R Z2679 u84 84) u124 124),Z3823⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4352,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z1213 20),(R (R Z5507 u60 60) u124 124),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u106 Z2177 106),Z6736,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z471 12),Z4614,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1404,(R (R Z5669 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u45 Z2331 45),(R Z7117 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3293⟩,⟨⟨(R u80 Z759 80),(R (R Z4850 u72 72) u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z7688,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩,⟨⟨(R u93 Z1070 93),Z5245,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z6448 u64 64),Z1858,Z1858⟩,Z2749,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4007 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R (R Z5311 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u104 Z1951 104),(R Z6532 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2784⟩,⟨⟨Z267,(R (R Z4458 u60 60) u124 124),Z267,Z267⟩,⟨Z1304,(R (R Z5548 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2224,(R Z6817 u64 64),Z2224,Z2224⟩,Z3011⟩,⟨⟨Z557,Z4714,Z557,Z557⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5739 u96 96),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2398 45),(R Z7382 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3335⟩,⟨⟨Z908,(R (R (R Z4898 u60 60) u72 72) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z7761,Z2575,Z2575⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,Z5449,Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z6592,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z308,(R Z4520 u96 96),Z308,Z308⟩,⟨Z1347,Z5594,Z1347,Z1347⟩,⟨(R u12 Z2251 12),Z6850,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z585 12),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),Z5778,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7559,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3454⟩,⟨⟨(R Z983 u84 84),(R (R Z5124 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1796 103),Z6184,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2615 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4243 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5494,Z1200,Z1200⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6682,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2875⟩,⟨⟨(R Z374 u16 16),(R (R Z4579 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1383,(R (R Z5644 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6975,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z708 80),(R Z4821 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z5812,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z7642 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R u20 Z1001 20),Z5186,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1838,Z6356,Z1838,Z1838⟩,(R u49 Z2694 49),Z3830⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4374,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u20 Z1218 20),(R Z5521 u96 96),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u106 Z2182 106),Z6753,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z502,Z4677,Z502,Z502⟩,⟨Z1409,(R (R Z5677 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2338 45),Z7181,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5956,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z7699,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R u93 Z1083 93),(R Z5264 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1863 104),Z6456,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2754,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23749 ok23749)
