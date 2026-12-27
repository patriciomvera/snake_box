import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29769 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8707836061681529323540) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 819738703387082776) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 98964502855732) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8781280757807751200776) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 83571339976728) (lf 972878680487821344) (lf 7453250302387237781643)) (node (lf 1417261) (lf 8264952078723155656732) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623630) (lf 1008922871206674504) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1080994218401956012) (lf 1098953083654111240) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190542357) (lf 98966986276916) (lf 891813892429643814) (lf 46731190542357)) (node (lf 103916265447573) (lf 7896026205547059920926) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856315822102) (lf 137998104789004) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 974965) (lf 7969732107153134878732) (lf 974965) (lf 974965))) (node (node (lf 31337759285257) (lf 117660831432790) (lf 1098987173883838532) (lf 31337759285257)) (node (lf 1564851) (lf 918828890439909420) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 1071934784022118414) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3318163) (lf 936831191234248726) (lf 1089541)) (node (lf 10773348923200854310916) (lf 918817895323631640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 864791192469504054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 666607513789169672) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 954848888547205148) (lf 130855172161568) (lf 918828892453707908)) (node (lf 8707709974640019669132) (lf 864776898684125212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 1008918475173527628) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 972886380290703368) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 105558351306816) (lf 108864805044272) (lf 117110136348821)) (node (lf 65424633159703) (lf 918821193858514974) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 882790748645785614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 860249) (lf 891820487754678284) (lf 860249) (lf 860249))) (node (node (lf 119309428007063) (lf 6420169582758764707864) (lf 1044949476047650896) (lf 119309428007063)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 138005219033136) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7969930266636251168782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1107994370051588118) (lf 11074183301)) (node (lf 12282355879) (lf 83571340443672) (lf 12282355879) (lf 12282355879)) (node (lf 15772262603) (lf 963870384137617462) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 738665108095631368) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214715405) (lf 918821190502998046) (lf 1099008059235991584) (lf 2214715405)) (node (lf 1071961176664260774) (lf 8855392004271011168284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1008923972597448790) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 9076842994153359736840) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87421443301511) (lf 5235081283) (lf 1062963868517138480) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 86869875327006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 1130537656821645332) (lf 48933972287513) (lf 48933972287513)) (node (lf 8523849793) (lf 9076897039547911536652) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269899) (lf 8855148807692109463576) (lf 8560262142076933308496) (lf 1269899)) (node (lf 4228309023) (lf 963865983540903982) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 127556637646952) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 8707538824106122330132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 108862791532576) (lf 13355835527)) (node (lf 15637717129) (lf 774704902646890524) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871693) (lf 105561572622400) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 891802895299936264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5436088329) (lf 1008901984982138926) (lf 891820489365291044) (lf 5436088329)) (node (lf 12282405043) (lf 7084333437505344225310) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 137997836353544) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706416615604) (lf 675616912067182604) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900678) (lf 10939760718) (lf 1044943977549987896) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 7527091331768779194412) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 16845946912) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 972855590743441422) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 783709903281045528) (lf 9076897090125446414440) (lf 86441664369572614550798358)) (node (lf 4362477601) (lf 819754096549871668) (lf 4362477601) (lf 4362477601)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 972858889278455828) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 82466593570838) (lf 1335429)) (node (lf 6509830173) (lf 8855301930079440338968) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 963869284625989684) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 6051171642093026263048) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167751181) (lf 774708756574732316) (lf 1107986671322202144) (lf 5167751181)) (node (lf 59926672416805) (lf 7527091322972686172188) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 117656200593480) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 7969822176946659196936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321931657363) (lf 100060390514742) (lf 7969930279830390702118) (lf 86321931657363)) (node (lf 134702859460773) (lf 7527136360068471586846) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 108862054170636) (lf 119311441748119) (lf 119311441748119)) (node (lf 974953) (lf 828739301008605196) (lf 974953) (lf 974953))) (node (node (lf 48930482233353) (lf 123156242088032) (lf 8707800059272789360708) (lf 48930482233353)) (node (lf 1466539) (lf 954857687324721196) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 107762541953072) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 7674674275065304383502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 891813891355901974) (lf 4630585349)) (node (lf 11611185285) (lf 83571205849112) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 918834384776822838) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 7674512142180183867400) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301854223) (lf 107212853706780) (lf 1044949469739221024) (lf 5301854223)) (node (lf 26941189349391) (lf 954848888547246108) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 116556554731598) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 1107994369112064008) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 963875879145463872) (lf 1062957271447273520) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 1080950779504345118) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 972862741193359374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 972886380559138828) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007049) (lf 702645109988229144) (lf 1107999870830952528) (lf 119309428007049)) (node (lf 8389107741) (lf 819750798014988334) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 9076734911060837531662) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3506557) (lf 9076734915458884042774) (lf 1105927)) (node (lf 100617059360903) (lf 6715326497336932417564) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1080963974449463350) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 882780298318970888) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288457225) (lf 89620801880094) (lf 7674593222366639472676) (lf 3288457225)) (node (lf 8781505959233624260750) (lf 963856090620674076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 117656200904790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 639588115048153100) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 13087244360) (lf 1044953867785797680) (lf 118207768879239)) (node (lf 4362543159) (lf 7822203208151649861676) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1130504671606538262) (lf 5973286937) (lf 5973286937)) (node (lf 8523751521) (lf 675618011578810382) (lf 8523751521) (lf 8523751521))) (node (node (lf 85837127663781805736280084) (lf 6715389545532692463640) (lf 8707908152260916215888) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 95665967972398) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 138004682817646) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 882786895388737556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 864780748853870616) (lf 107756703318048) (lf 7305658333200028598407)) (node (lf 127554490237064) (lf 774704906270769180) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323533) (lf 963875881695756352) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 9002749773083725561864) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389090458612383756) (lf 95668451393582) (lf 7969930278730879074340) (lf 10035389090458612383756)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 882790748243132424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 828739301008474124) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 13087260750) (lf 9002947957855609290808) (lf 13745439023113)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 138004279394336) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 1098956382188863502) (lf 3408145) (lf 3408145))) (node (node (lf 855771350710796430) (lf 783709906368053272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 864790092823658548) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 1108019656671526939) (lf 1876131) (lf 1876131)) (node (lf 3539273) (lf 891813891221684244) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 972859988789952534) (lf 1335431)) (node (lf 303139) (lf 954846689523990552) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 1080962874937835572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 891790800671850504) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 1044942872669356064) (lf 95118293049477)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 131949851967560) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 891820487486242824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 100063880175670) (lf 8781623047872106397734) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 8855301933377975222302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1130537656284774412) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 972854491231944716) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252200188107210772) (lf 131949717749827) (lf 8560262135479863541828) (lf 84628054252200188107210772)) (node (lf 2056347) (lf 1008900882987483180) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 114359611818032) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 8560172033800502018062) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 7674728322658879438870) (lf 4630814725)) (node (lf 99517413499013) (lf 954846692342661144) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 963870381587415094) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 675614713043927048) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 1107999865461932064) (lf 96217938911367)) (node (lf 61026049777679) (lf 7822338307344378200092) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 123153758814286) (lf 16309215443) (lf 16309215443)) (node (lf 7584194609) (lf 8781587002582412951560) (lf 7584194609) (lf 7584194609))) (node (node (lf 17044108140551) (lf 1080971125838446656) (lf 114362497499184) (lf 17044108140551)) (node (lf 100617327796375) (lf 954849990877544478) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 1071941932995690510) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566573) (lf 1107994369380499468) (lf 8389566573) (lf 8389566573))) (node (node (lf 7969822186296669536392) (lf 702645113209454616) (lf 1098997069622706264) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 138001998446660) (lf 6510338079) (lf 6510338079)) (node (lf 3408175) (lf 8707908115977032499214) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 9076897045045469675542) (lf 2617368583)) (node (lf 12416508069) (lf 7822131141761518780444) (lf 12416508069) (lf 12416508069)) (node (lf 100344827939109294114947140) (lf 105561572573248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1044909887320227848) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219407) (lf 107212987940894) (lf 936838887815643172) (lf 5436219407)) (node (lf 4362477615) (lf 1080949680932519964) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530389) (lf 131949852065904) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 891790800940285964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 954875276826345539) (lf 1099005860212703280) (lf 118209782145171)) (node (lf 4362543129) (lf 783720901618548780) (lf 4362543129) (lf 4362543129)) (node (lf 119311374647448) (lf 1130537656955863062) (lf 119311374647448) (lf 119311374647448)) (node (lf 8389533793) (lf 9076473702282449567758) (lf 8389533793) (lf 8389533793))) (node (node (lf 990878240020267148) (lf 7822194189957278826520) (lf 9076897076931306881104) (lf 990878240020267148)) (node (lf 12819292335) (lf 963865986225324078) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 1062963871671484496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 1062930883167911956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 107212584845336) (lf 127550328537120) (lf 10268778631)) (node (lf 1400875) (lf 783712102304301084) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1080969472007602240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 828737101985349640) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 98960878886964) (lf 8707836070477622345764) (lf 1543675923)) (node (lf 31339638464533) (lf 7084360459103108497438) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 972862740790706184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975031351) (lf 972854491231813644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31338296188951) (lf 116561319788628) (lf 9003056044246666379320) (lf 31338296188951)) (node (lf 1007679) (lf 864785694777147436) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 747675606690611214) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140077751713934) (lf 810731500642664472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 98964502806580) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 630578717843881992) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 891820488291549204) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 738672805482364950) (lf 1597579)) (node (lf 1400995) (lf 83571340017688) (lf 1400995) (lf 1400995)) (node (lf 126458200121538) (lf 7822284278442500816950) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676933) (lf 8781289765007005958152) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 107212853280796) (lf 114362497499168) (lf 918820095354028164)) (node (lf 846771849111306380) (lf 864776895597117468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 8855392030659290234956) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796782) (lf 8707745983091911983112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190661) (lf 105557948653632) (lf 108863999639600) (lf 99516071190661)) (node (lf 31339772698647) (lf 86869874901022) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 137998239006734) (lf 135804116164759) (lf 135804116164759)) (node (lf 958521) (lf 1098955282677366796) (lf 958521) (lf 958521))) (node (node (lf 101715094462613) (lf 8456732739) (lf 8707908145663846449220) (lf 101715094462613)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 127553751547952) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 972886380693356558) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 936857584211197974) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1008889887736987672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101460473106039078920) (lf 8855392018564662329398) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911047) (lf 7674521149379438624776) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988618) (lf 819741998096760862) (lf 1062977062656868384) (lf 95668115988618)) (node (lf 96218744414351) (lf 1080949679992717340) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1008922873085821012) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8707836055084459556872) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 105564056043584) (lf 130855172161584) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1008893186271871006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1130493676355878932) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457101795695841518534718) (lf 8707908114877520871436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253979) (lf 711652308840333336) (lf 1071986466974711916) (lf 253979)) (node (lf 4362592303) (lf 95665833705518) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1062957274601717828) (lf 8523604047) (lf 8523604047)) (node (lf 3211569) (lf 675621310113693716) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 702645109250031640) (lf 1062939679260966944) (lf 11208302727)) (node (lf 15637880999) (lf 711654511487467548) (lf 15637880999) (lf 15637880999)) (node (lf 130306155323595) (lf 918839885556187200) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 1107960283042938888) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288604685) (lf 94566322036780) (lf 1107975676205858852) (lf 3288604685)) (node (lf 7583834161) (lf 7084324430306089467934) (lf 7583834161) (lf 7583834161)) (node (lf 121510599237781) (lf 1130481580922486792) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 8781289767206029213708) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 112158642372675) (lf 1108019656671526960) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 8264952087519248678956) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 138001057775648) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 828740400520101902) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 774702707247513624) (lf 9076861052532334362712) (lf 1302559)) (node (lf 1581121) (lf 95665968349230) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 1130533263338471512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 89620399226904) (lf 135247849455648) (lf 9597722763)) (node (lf 15772000427) (lf 7084360458003596869660) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 112158642372680) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 972852292208689160) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 108862791614502) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 810734802801426462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856315822162) (lf 1130533257969762312) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805928259766) (lf 1107962482066194444) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846103) (lf 117656066375747) (lf 936857587298205764) (lf 48932092846103)) (node (lf 1548467) (lf 94566456295468) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 882783596853985294) (lf 3424537) (lf 3424537))) (node (node (lf 35736342749209) (lf 7084369463003828371480) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 918833288352202804) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 7674476113383164837896) (lf 1990851) (lf 1990851)) (node (lf 3408207) (lf 1044943975134068756) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 9002983966861419020308) (lf 1106053)) (node (lf 35736342732825) (lf 819738703521300504) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9002641686692668473352) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 107212585287704) (lf 1044936275599491104) (lf 1155085)) (node (lf 26941055131685) (lf 810733703155580956) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551566) (lf 116556554731592) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1067481769849749676) (lf 1107960283043069960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 98964502765620) (lf 7674728331454972461094) (lf 46732801155093)) (node (lf 101716973625493) (lf 8855256897381701435422) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 85221546786828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913385) (lf 9002749775282748817420) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945329673) (lf 123156242071648) (lf 1107994373138595908) (lf 48929945329673)) (node (lf 1564843) (lf 1008900880974069804) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 1098956382188994574) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3375457) (lf 972859988790083606) (lf 872488965)) (node (lf 10773348927598900822020) (lf 954846689524039704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 963870381587365942) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 666607514862911496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 963856087936163868) (lf 134153707094048) (lf 1171471)) (node (lf 1062952877763625100) (lf 864776898818342940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034097868) (lf 1080976069077368908) (lf 15034097868) (lf 15034097868)) (node (lf 7584211053) (lf 1044943974328762376) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 954868685058244672) (lf 936856480001851440) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 954849988058923038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 108862054187022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 860217) (lf 8560172032700990390284) (lf 860217) (lf 860217))) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 1062963874557165648) (lf 101715094446217)) (node (lf 8389107765) (lf 7527091332868290822190) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 138001998348344) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8707800029585975410702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8560226081394077073430) (lf 13221666949)) (node (lf 11745419399) (lf 6346391615862070296604) (lf 11745419399) (lf 11745419399)) (node (lf 13758980235) (lf 963870384271835190) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 747672307484590088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288457229) (lf 86866653634590) (lf 1108015258624950304) (lf 3288457229)) (node (lf 1071952929991475342) (lf 954848891231698972) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 1008923972731666518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990160) (lf 9003074032256896827400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 100615985504407) (lf 116553870278723) (lf 1071971067906097200) (lf 100615985504407)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 85222217744406) (lf 5973385241) (lf 5973385241)) (node (lf 1040497) (lf 666610813397794830) (lf 1040497) (lf 1040497))) (node (node (lf 1286173) (lf 711652312329994264) (lf 8707836094666878156880) (lf 1286173)) (node (lf 8523341879) (lf 1008901980485697582) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 138004280164456) (lf 14967038111) (lf 14967038111)) (node (lf 3506485) (lf 738671705165398036) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 783715955561054232) (lf 1071947978161569824) (lf 11208417415)) (node (lf 15637880969) (lf 7527046286976412385308) (lf 15637880969) (lf 15637880969)) (node (lf 121510062301381) (lf 8855392024062220468288) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 7674584199774221926408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219401) (lf 1080971124630487086) (lf 936857585150722084) (lf 5436219401)) (node (lf 12148170899) (lf 783713201815928862) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 85221278351368) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416484532) (lf 675616913140924428) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7896026205551422750854) (lf 8322138179) (lf 1062958376059502648) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 7896026213243641315372) (lf 12416622745) (lf 12416622745)) (node (lf 1007711) (lf 114359611818016) (lf 1007711) (lf 1007711)) (node (lf 3547567) (lf 1044913185855111182) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 7822203197156533583896) (lf 9076870070726705397868) (lf 86441664369572614550798350)) (node (lf 96716463925156082222497824) (lf 819754096684089396) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 1062930883168043028) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 828744798566613014) (lf 1597573)) (node (lf 4362346521) (lf 864774699660869656) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289221) (lf 963869284760207412) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 639585917098639368) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 774704902311346204) (lf 108864805044256) (lf 42334217805837)) (node (lf 59926672416781) (lf 819740899323330588) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 123153624596552) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574767) (lf 8781478916191355863048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190675) (lf 107214598111286) (lf 8707800042780114944038) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 864777995108745246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 138001997987852) (lf 122610110881991) (lf 122610110881991)) (node (lf 974937) (lf 882782497342357516) (lf 974937) (lf 974937))) (node (node (lf 48932092911641) (lf 123153758814275) (lf 8781587035567761784900) (lf 48932092911641)) (node (lf 2056371) (lf 963864886579478572) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 138001863180336) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 891820487888896014) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 7969822184643240591382) (lf 2483134469)) (node (lf 15369347237) (lf 83571340066840) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 7969660047360073564168) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301985295) (lf 89620667678748) (lf 1062963868517138464) (lf 5301985295)) (node (lf 26941189316623) (lf 85770229055516) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 116556688949326) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 7969930263337716285448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 963877535526600768) (lf 1071964470836232240) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 86869740732446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1044920335231418382) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1044943974597197836) (lf 1040507) (lf 1040507))) (node (node (lf 828746454143238280) (lf 8264843990133075312664) (lf 1044953874094162008) (lf 828746454143238280)) (node (lf 12953559221) (lf 819750798149206062) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130538758749208632) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 8560262105793049591822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 8707836062781040951318) (lf 1006706695)) (node (lf 127005875364007) (lf 7084261378811794538524) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1080963974583681078) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145191) (lf 108860778217480) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940873) (lf 86869740642334) (lf 828752495148138532) (lf 5435940873)) (node (lf 35737416622125) (lf 1008892086760243228) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 1080987064193646688) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 6124958620587021942796) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 8456306755) (lf 1062968266563715120) (lf 118209782161559)) (node (lf 3825655833) (lf 7895990184446622285868) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509781) (lf 138001998069782) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024113) (lf 675618012652552206) (lf 1024113) (lf 1024113))) (node (node (lf 85837127663781805736280076) (lf 7084324427007554584600) (lf 9076843033735778336848) (lf 85837127663781805736280076)) (node (lf 12953575607) (lf 8855392014166615818286) (lf 12953575607) (lf 12953575607)) (node (lf 106389051217826615441096736) (lf 138005085470836) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359035) (lf 108861583523860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 864774695835664408) (lf 13287948320) (lf 1122313)) (node (lf 1044936279761125512) (lf 6715398554930970476572) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306960629957) (lf 963875881829974080) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 747672308155727880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389090458612383752) (lf 107214061682734) (lf 8560226089090658467876) (lf 10035389090458612383752)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 108862054137864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 882782497342226444) (lf 8523800663) (lf 8523800663))) (node (node (lf 31337759301653) (lf 1080980466318344259) (lf 8560262128882793775160) (lf 31337759301653)) (node (lf 499763) (lf 864785691690139692) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 129752774836256) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1107963581577822222) (lf 3457297) (lf 3457297))) (node (node (lf 999886538786652302) (lf 783709906502271000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567420) (lf 864790092957876276) (lf 12953567420) (lf 12953567420)) (node (lf 1925351) (lf 1108019657007087732) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 7674674278363839266836) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1062931982679539734) (lf 1597575)) (node (lf 319523) (lf 1008889885857742872) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1080962875072053300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 7674485120582419595272) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 864776894858919964) (lf 1062957271447273504) (lf 112710479093893)) (node (lf 103915460010125) (lf 819740902410338332) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 8456732744) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657349) (lf 100066497904694) (lf 8707908129171172032550) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 864777998195752990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 698139315632504846) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 1044912086343614476) (lf 7986683961) (lf 7986683961))) (node (node (lf 84628054252200188107210760) (lf 131954482577520) (lf 8707836088069808390212) (lf 84628054252200188107210760)) (node (lf 9224227824150015983770) (lf 1080958476891324460) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 138002668585008) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 8707745986390446866446) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 8560172038198548529174) (lf 9463472261)) (node (lf 125906229502117) (lf 963853891463200792) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1008906378532208694) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 675614714117668872) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 1044953867785797664) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 8855355975473992138780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 131949717749838) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 9002947931467330224136) (lf 7584161841) (lf 7584161841))) (node (node (lf 30238650343447) (lf 105564056027200) (lf 118760544075824) (lf 30238650343447)) (node (lf 135801968418967) (lf 8855401012569777553438) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 1130534357884059662) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566525) (lf 8707800028486463782924) (lf 8389566525) (lf 8389566525))) (node (node (lf 972878684850667656) (lf 6346391613663047041048) (lf 1108004268877463640) (lf 972878684850667656)) (node (lf 12685058205) (lf 8855301942174068244526) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 936856485035114564) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 8781713106670514438158) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 90163174998048) (lf 2617434119)) (node (lf 11208532105) (lf 8264852999531353325596) (lf 11208532105) (lf 11208532105)) (node (lf 100344237589254090412032012) (lf 918839882334961728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1062924286098145288) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214699017) (lf 810742501865848876) (lf 972867685371478052) (lf 2214699017)) (node (lf 7583703087) (lf 85770363699228) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 7674485122781442850828) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 1080976073842098252) (lf 1099008059235991600) (lf 100615985488007)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687640) (lf 1130538756467507222) (lf 123159866687640) (lf 123159866687640)) (node (lf 925761) (lf 738668406630514702) (lf 925761) (lf 925761))) (node (node (lf 990895282651873428) (lf 8264916047727113371672) (lf 8707908156658962727000) (lf 990895282651873428)) (node (lf 12819292319) (lf 1008901982364893230) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 1130533262801600592) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522875) (lf 1098959680723746836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10268778629) (lf 918817891968114712) (lf 129749620228128) (lf 10268778629)) (node (lf 3154485291) (lf 8855220867485170778140) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 1080969472141819968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 882780298319101960) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 107214463893556) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 64325255864357) (lf 7822230222052832739358) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1044912086343483404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48930482233367) (lf 116556688949315) (lf 9076843020541638803512) (lf 48930482233367)) (node (lf 417835) (lf 864785694911365164) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1130504672546062372) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 7674593210272011567118) (lf 3277079) (lf 3277079))) (node (node (lf 18144022470681) (lf 8264952076524132401176) (lf 18144022470681) (lf 18144022470681)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 6789032397843495747592) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 7674728321559367811092) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335443) (lf 3473755) (lf 7674584207470803320854) (lf 1335443)) (node (lf 1466531) (lf 918817892102406168) (lf 1466531) (lf 1466531)) (node (lf 117661100425350) (lf 7896071254737473241142) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676901) (lf 9002650693891923230728) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 918823944650850332) (lf 118760544075808) (lf 918828891447050372)) (node (lf 1062952877763674276) (lf 7822284264148849655836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 954875279510765644) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268718) (lf 9002893888271801679880) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136316053) (lf 107215269199936) (lf 936849882931986480) (lf 117110136316053)) (node (lf 65424767508519) (lf 7896125284738862252062) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 738675560569667598) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597337) (lf 1107962482066325516) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507029) (lf 13087260796) (lf 9076843027138708570180) (lf 119307280507029)) (node (lf 4362575901) (lf 7896017207143898185774) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 138004279394352) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 1044943974731415566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 972886381230227478) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1008889887871205400) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754527527676485861384) (lf 954863184882860086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 7969669054559328321544) (lf 16040911015) (lf 16040911015))) (node (node (lf 95668115988614) (lf 864780749256523806) (lf 1071984262045827104) (lf 95668115988614)) (node (lf 105015105872015) (lf 85770229104668) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 1080980467123880020) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 8781623031379431981064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 105561572532288) (lf 134153707094064) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1008893186406088734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1130504671472320532) (lf 5973401625) (lf 5973401625)) (node (lf 1040509) (lf 8781713105571002810380) (lf 1040509) (lf 1040509))) (node (node (lf 1286299) (lf 7526983234382605828120) (lf 1108015263993741420) (lf 1286299)) (node (lf 4362592287) (lf 95665967923246) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1130533261996294212) (lf 6375989279) (lf 6375989279)) (node (lf 3244337) (lf 675621311187435540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 1098968476816801824) (lf 13355786375)) (node (lf 15637733513) (lf 6420241642551826022428) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 954868679756595264) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 738665108900970504) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436088333) (lf 94568939765804) (lf 891813892295426084) (lf 5436088333)) (node (lf 11216124835161333678124) (lf 7527046288075924013086) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 666609712812425228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7895918115861830975622) (lf 112163273293900) (lf 891820490707468344) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 8855247897879028072492) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 107762541953056) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 882783596853854222) (lf 3219847) (lf 3219847))) (node (node (lf 18144022421519) (lf 6715398552731947221016) (lf 9076897081329353392216) (lf 18144022421519)) (node (lf 35737953509409) (lf 7084369478396991160372) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709823844560) (lf 1130538760896692312) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178821) (lf 828743699055116308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624254603) (lf 83571205759000) (lf 882806686598234144) (lf 13624254603)) (node (lf 11745452171) (lf 810733699665920028) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806795) (lf 131948912164936) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307497500845) (lf 1044909887320358920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 1080962877555081268) (lf 936839987327270950) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 7084369466302363254814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996333166656897046) (lf 1130537656016338952) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 135805928128694) (lf 738667307924226060) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 18143619751945) (lf 117660831416406) (lf 972886384317235268) (lf 18143619751945)) (node (lf 1548459) (lf 918828887218683948) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 108861181001742) (lf 3490073) (lf 3490073))) (node (node (lf 53328528793625) (lf 7896026202248525037592) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663171) (lf 963869282075787316) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7969624018563054534664) (lf 1990819) (lf 1990819)) (node (lf 3440975) (lf 1098987170662613012) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 8707908119275567382548) (lf 1138821)) (node (lf 53328528777241) (lf 7822284261949826400280) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 954862085371232308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 9076428662987640897544) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020136461) (lf 711654507528044572) (lf 1062950674377408544) (lf 3020136461)) (node (lf 59926672416811) (lf 810733703289798684) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 116556688949320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 891813890416377864) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801187861) (lf 864791194952532022) (lf 936857585284939814) (lf 46732801187861)) (node (lf 134702591025317) (lf 819742001921966110) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 137998104920076) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913369) (lf 747674507178983436) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846101) (lf 123153624596547) (lf 7969930296323065118788) (lf 48932092846101)) (node (lf 1564827) (lf 94566456344620) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 1107963581577953294) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1098960780235505686) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 1008889885857792024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 100063880216630) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 6789068426640514777096) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723147) (lf 89620667662364) (lf 135253218738208) (lf 5301723147)) (node (lf 1433647) (lf 918820090991411228) (lf 1433647) (lf 1433647)) (node (lf 16107839692) (lf 1080976069211586636) (lf 16107839692) (lf 16107839692)) (node (lf 62129856946225) (lf 1062958372838277128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 972885277557686320) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 963857187447881758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 936833944174329870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 729145) (lf 9076680866765797359628) (lf 729145) (lf 729145))) (node (node (lf 119307280490633) (lf 702645109585575960) (lf 1071971073811923024) (lf 119307280490633)) (node (lf 4094009373) (lf 819750794927980590) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130522266074546232) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 8781587005880947834894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 8707800033984021921814) (lf 13221798021)) (node (lf 15503581351) (lf 6420178592157042720796) (lf 15503581351) (lf 15503581351)) (node (lf 15772246155) (lf 1008906380411404342) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 74770012176392) (lf 1908841) (lf 1908841))) (node (node (lf 5435940877) (lf 963857187447791646) (lf 1108016358136594464) (lf 5435940877)) (node (lf 1071961176664260750) (lf 954848891365916700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 1080981566635507798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124957392) (lf 9076861008551869251592) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118208171548823) (lf 116561319460936) (lf 1098992666072973360) (lf 118208171548823)) (node (lf 31339772813337) (lf 7527055302971760164908) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 137998775877654) (lf 6510288969) (lf 6510288969)) (node (lf 1040481) (lf 891794099609436174) (lf 1040481) (lf 1040481))) (node (node (lf 85835946946058649289785356) (lf 711652312464211992) (lf 8781623070961850581072) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 1080959575597367342) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 129755660902508) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 81367081943060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 1107976775717404704) (lf 13355901063)) (node (lf 101166211170440) (lf 8855211860285916020764) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323589) (lf 954868682440998976) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 7969732104954111623176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5436219425) (lf 95668451377198) (lf 972886382169751588) (lf 5436219425)) (node (lf 16308936883) (lf 7822203200455068467230) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 137997836484616) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 738667307118886924) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 13087244366) (lf 1071965575314260024) (lf 1253401)) (node (lf 12953526425) (lf 8264961094718503436332) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 138002668584992) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1062927584633028622) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572064459407374) (lf 8264925054926368129048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 7822284277342989189172) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 1071986464089030764) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 1071938082557001748) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 108861717741590) (lf 1138823)) (node (lf 6509830169) (lf 864774699795087384) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276964839618) (lf 1008905280899776564) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778560549) (lf 6789041405042750504968) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 936856480001851424) (lf 95118293049483)) (node (lf 59926403915789) (lf 7822239228152575868956) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 123153758814280) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 9002839845076273135624) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235091) (lf 963877534855512118) (lf 8781587019075087368230) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 7822284265248361283614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1130531059214909452) (lf 122610110881943) (lf 122610110881943)) (node (lf 974905) (lf 108861046784012) (lf 974905) (lf 974905))) (node (node (lf 48932092846089) (lf 123158389571680) (lf 9002947964452679057476) (lf 48932092846089)) (node (lf 1400987) (lf 963864886713696300) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 13288824880) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 7674728318260832927758) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 9076626829067826954262) (lf 2483200005)) (node (lf 12148056197) (lf 8265096191712208519192) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 918834387998048310) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 8707529810309797806088) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 85770363232284) (lf 1071971067906097184) (lf 43433863667727)) (node (lf 61026184060967) (lf 85770363273244) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 117656066375758) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 8560226073697495678984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957885309060) (lf 1008911880586788928) (lf 1098986069003108400) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 86869874950174) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1130531059349127182) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 1062958373106712588) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 8855139800492854706200) (lf 1062968272603676760) (lf 972861642219094152)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 108864805044251) (lf 6510338127) (lf 6510338127)) (node (lf 3506477) (lf 8707836058382994440206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8707908120375079010326) (lf 1543577607)) (node (lf 127005338427527) (lf 7526983236581629083676) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 100064014860342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 936823494652723208) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288604687) (lf 89620801896478) (lf 882795691481890852) (lf 3288604687)) (node (lf 3288719405) (lf 1008892086894460956) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 1080987064327864416) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 639588116121894924) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 13087260744) (lf 1071975465952673840) (lf 100615985488019)) (node (lf 4362543157) (lf 8855220876281263800364) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 936833944711200790) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024097) (lf 7674521152677973508110) (lf 1024097) (lf 1024097))) (node (node (lf 85837127663780156267462668) (lf 7527046284777389129752) (lf 9003074071839315427408) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 954858786970566702) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 138005219688566) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 936830091722489876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 878307490654584856) (lf 114354578391072) (lf 4899151881)) (node (lf 127555698213000) (lf 7084333436405832597532) (lf 127555698213000) (lf 127555698213000)) (node (lf 121509793800333) (lf 1008911877969543232) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630434348) (lf 8707610875103090622472) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10035389090458612367368) (lf 819754099167117364) (lf 9002947946860493013028) (lf 10035389090458612367368)) (node (lf 8929043885775664726162) (lf 783713204902936606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 138001997955080) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 108861046652940) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945346069) (lf 116559172304980) (lf 9002983986652628320312) (lf 48929945346069)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 138005084799008) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 738668407435853838) (lf 3490065) (lf 3490065))) (node (node (lf 999903581552459926) (lf 6715425574329711493144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567416) (lf 954862082686779444) (lf 12953567416) (lf 12953567416)) (node (lf 1990887) (lf 5239505895649074839560) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 7969822183543728963604) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1098960780235374614) (lf 1204363)) (node (lf 1351843) (lf 1080947480969412632) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 98964503232564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 7969633025762309292040) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 878307490923020316) (lf 1098986069003108384) (lf 112711552966797)) (node (lf 130304812884133) (lf 819740902544556060) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 112158508171340) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058031) (lf 7969876220142187741192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339658901) (lf 100064014393398) (lf 9076861025044543668262) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 864777998329970718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 698140415144149006) (lf 135804116164807) (lf 135804116164807)) (node (lf 958569) (lf 1062926485121531916) (lf 958569) (lf 958569))) (node (node (lf 84628054252200188107194376) (lf 131954482593904) (lf 9002983993249698086980) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 1080958477025542188) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 118757658394672) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 9002893891570336563214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 8707745990788493377558) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 963853891597418520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 100063880265782) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 6789077433839769534472) (lf 15638257831) (lf 15638257831))) (node (node (lf 86871016292486) (lf 810737553727979550) (lf 1098997064119549984) (lf 86871016292486)) (node (lf 91277957943850287122169894) (lf 918820094212669468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 131949851967566) (lf 16309182611) (lf 16309182611)) (node (lf 111225344864161882050265136) (lf 9076734907762302648328) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 47830836387863) (lf 105561438314560) (lf 127556637229104) (lf 47830836387863)) (node (lf 135801968320663) (lf 963857189998084126) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 698140415546802196) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 9076734909961325903884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850651272) (lf 6420178589958019465240) (lf 1099005865715728488) (lf 972878684850651272)) (node (lf 12684992669) (lf 864786794288775214) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 972885282054144068) (lf 8523604055) (lf 8523604055)) (node (lf 3506479) (lf 9076861011850404134926) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 108862657298464) (lf 9597689991)) (node (lf 15637733541) (lf 8855148809891132719132) (lf 15637733541) (lf 15637733541)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1071931485487104008) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288440841) (lf 819749701120606252) (lf 1044925280483147812) (lf 3288440841)) (node (lf 4362477613) (lf 6420241643651337650206) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 7969633027961332547596) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 112158508154947) (lf 1108015258624950320) (lf 118208171532423)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 123159866671256) (lf 10402267168) (lf 123159866671256) (lf 123159866671256)) (node (lf 794689) (lf 747675606019473422) (lf 794689) (lf 794689))) (node (node (lf 990895282651873420) (lf 8855211858086892765208) (lf 9003056061838852423768) (lf 990895282651873420)) (node (lf 12819226783) (lf 1008901982499110958) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 1071971070926241872) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375425) (lf 1107966880112705556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 83572078723204) (lf 83568118751256) (lf 130849266073632) (lf 83572078723204)) (node (lf 11745468587) (lf 783712105525526556) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 105561572999232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 108860778348552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 918833290969448500) (lf 9076861023945032040484) (lf 14161191059)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 1130531058946473992) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 1062926485121400844) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301641) (lf 116561319805012) (lf 9076861034940148318264) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 918828887084433452) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 7969741115451901263886) (lf 3375385) (lf 3375385))) (node (node (lf 2214846493) (lf 810731504132325400) (lf 2214846493) (lf 2214846493)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315)) (node (lf 3539277) (lf 936857584076980244) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597587) (lf 3490139) (lf 9002758787979561713686) (lf 1597587)) (node (lf 1351717) (lf 8855355973274968883224) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 8265006136212335362102) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443547845) (lf 9076437670186895654920) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707914) (lf 918820090991370268) (lf 127556637229088) (lf 918828892453707914)) (node (lf 1062944631225090188) (lf 8265006121918684200988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965257) (lf 963882478765523020) (lf 7583965257) (lf 7583965257)) (node (lf 131957436235950) (lf 9076680864566774104072) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516339626117) (lf 918839882200670272) (lf 1062950674377408560) (lf 99516339626117)) (node (lf 30239992635415) (lf 8855355976573503766558) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 891813890684813324) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 9076861041537218084932) (lf 101715094462601)) (node (lf 8389140541) (lf 810743598760230958) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 129752774836272) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 1098987170259959822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 1044943975268286486) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1080947481775046680) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 8559964864919107715080) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 864777994370547742) (lf 1099005860212703264) (lf 783713206178758790)) (node (lf 131403384938639) (lf 85770363322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 1080980467258097748) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 9076770936559321677832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421443301523) (lf 107215269642304) (lf 135253218738224) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 1080950780309930014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 882790749048438804) (lf 6510288981) (lf 6510288981)) (node (lf 8523849841) (lf 9003074034455920082956) (lf 8523849841) (lf 8523849841))) (node (node (lf 1302683) (lf 711652309242986520) (lf 1108016363505369198) (lf 1302683)) (node (lf 8523358271) (lf 918829986730311726) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 114362498113616) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 6789077440436839301140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 711652308504789016) (lf 1107975676205760544) (lf 10134610055)) (node (lf 12416491657) (lf 6715389547731715719196) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871749) (lf 1080969471202017344) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219405) (lf 864786790463569966) (lf 7674674287159932289060) (lf 5436219405)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 698140414741495816) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 666609713886167052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551489900690) (lf 131948912164931) (lf 936857586492899384) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 810742499248603180) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 138001863180320) (lf 1007709) (lf 1007709)) (node (lf 3449251) (lf 108861180870670) (lf 3449251) (lf 3449251))) (node (node (lf 86440483642843358226989070) (lf 7084333434206809341976) (lf 9003074085033454960744) (lf 86440483642843358226989070)) (node (lf 4362543153) (lf 7822239241346715402292) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1062977065811017832) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 108861583654932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476787339) (lf 107212585271320) (lf 108863999639584) (lf 11476787339)) (node (lf 15772016811) (lf 7527082315773431414812) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 8322138184) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152652) (lf 1062924286098276360) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220629) (lf 98966986260532) (lf 972868784883105830) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 698136016963354636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338296188949) (lf 117658683949142) (lf 1044943978355294276) (lf 31338296188949)) (node (lf 1548443) (lf 7822338316140471222316) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 138001998200870) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 936826793187737614) (lf 3375389) (lf 3375389))) (node (node (lf 4362346527) (lf 8264961083723387158552) (lf 4362346527) (lf 4362346527)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 8559919828922833928200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 8707800032884510294036) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 9076861015148939018260) (lf 1204357)) (node (lf 4362346525) (lf 8265006119719660945432) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115943859833552900) (lf 954862085505450036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 639585916024897544) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167620109) (lf 878288799225069596) (lf 1098979471933243424) (lf 5167620109)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407095822) (lf 117656066375752) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1957999) (lf 7674674271766769500168) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 864791188510081078) (lf 972886382303969318) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 819742002056183838) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 1130504670935449612) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913337) (lf 8707610877302113878028) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188937) (lf 123158389555296) (lf 8560226106682844512324) (lf 31338296188937)) (node (lf 2056383) (lf 8855392013067104190508) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 138001057775664) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 891813890819031054) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1107967979624464406) (lf 2483101701)) (node (lf 12148121765) (lf 1080947480969461784) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 100064014434358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 891794099206782984) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154370575) (lf 85770229014556) (lf 972891874627551264) (lf 3154370575)) (node (lf 26941189349415) (lf 85767142047772) (lf 26941189349415) (lf 26941189349415)) (node (lf 16107962577) (lf 112158642765900) (lf 16107962577) (lf 16107962577)) (node (lf 62129856913457) (lf 1098987169857306632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309074) (lf 954870336271843392) (lf 1044942872669356080) (lf 7822230220957885309074)) (node (lf 101717107957927) (lf 1008893184392675358) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1130517865209397262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 936857583540109324) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007061) (lf 7526974227183351070744) (lf 1098992671576195152) (lf 119309428007061)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 1130531062167699512) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 9002947934765865107470) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 9002947939163911618582) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 6641539521041959993372) (lf 12282290311) (lf 12282290311)) (node (lf 1053954476615417994) (lf 1008906380545622070) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161865) (lf 828737101985218568) (lf 7584161865) (lf 7584161865))) (node (node (lf 2214715401) (lf 1080971123556745246) (lf 1108019656671526944) (lf 2214715401)) (node (lf 1071961176664227982) (lf 963856090486456348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 1080981566769725526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506990739664) (lf 9076897037348888281096) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 100615582834823) (lf 8322089027) (lf 1107999865461932080) (lf 100615582834823)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 738675561106538518) (lf 6510288921) (lf 6510288921)) (node (lf 1040449) (lf 7674512145478718750734) (lf 1040449) (lf 1040449))) (node (node (lf 85837127537679366701088780) (lf 6420241640352802766872) (lf 9002983999846767853648) (lf 85837127537679366701088780)) (node (lf 8523341871) (lf 95665833754670) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 130855172530286) (lf 6510321745) (lf 6510321745)) (node (lf 3408183) (lf 828743699054985236) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 101158828245024) (lf 13356032135)) (node (lf 127555698213028) (lf 774704906136551452) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724033677) (lf 954868682575216704) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389081661311385608) (lf 95665833664558) (lf 1062958374717325348) (lf 10035389081661311385608)) (node (lf 12282388627) (lf 7895990176750040891422) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1130504670667014152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705476960436) (lf 76969035431948) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 18143619768341) (lf 8456355907) (lf 1107994372333289528) (lf 18143619768341)) (node (lf 864792845495992472) (lf 819749698637578284) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 127553751547936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 1071934784021987342) (lf 3375377) (lf 3375377))) (node (node (lf 105014031999119) (lf 8855220865286147522584) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 1130538762373087342) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 1098959680723877908) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 936831191234117654) (lf 1204359)) (node (lf 6510092321) (lf 83568118792216) (lf 6510092321) (lf 6510092321)) (node (lf 954875284410613892) (lf 1008905281033994292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906709733) (lf 7231763262812585050120) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 972885277557686304) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 7896026204447548293148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465229) (lf 131949717749832) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 9076626821371245559816) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626131) (lf 100066497888310) (lf 8707836071577133973542) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 8265006123018195828766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1062934733606715404) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 936825693676109836) (lf 7986815065) (lf 7986815065))) (node (node (lf 84626873552489231146975240) (lf 131952335093872) (lf 9076734940747651481668) (lf 84626873552489231146975240)) (node (lf 2056363) (lf 1008900882853265452) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 16845946928) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 7969876223440722624526) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 891820488425766934) (lf 4630683653)) (node (lf 15369281669) (lf 954846692208443416) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 954863182198456374) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 107212853723164) (lf 1098992666072973344) (lf 96217938911371)) (node (lf 61026184060943) (lf 918820091125661724) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 117656200593486) (lf 14295916691) (lf 14295916691)) (node (lf 7584194641) (lf 8707800026287440527368) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1107993268392067120) (lf 1237015)) (node (lf 135802102669463) (lf 954849990743326750) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1062934733740933134) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 1098987170125742092) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667668) (lf 702645113075236888) (lf 1071975471858434136) (lf 972878684850667668)) (node (lf 12953559197) (lf 864786791201767470) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 108864805756996) (lf 8523620447) (lf 8523620447)) (node (lf 3359023) (lf 8781623034677966864398) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 711654508266242076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 105561438355520) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 972852292208558088) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5436088335) (lf 86869874860062) (lf 108862657396772) (lf 5436088335)) (node (lf 62125695688749) (lf 1080949680798302236) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771155) (lf 123153759043680) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 7231763265011608305676) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 112155421147203) (lf 1098997064119550000) (lf 118208171532435)) (node (lf 3825639449) (lf 783720901484331052) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493337) (lf 1130531059885998102) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024065) (lf 9002686725987477143566) (lf 1024065) (lf 1024065))) (node (node (lf 846763051944411276) (lf 774702704026288152) (lf 9076861048134287851600) (lf 846763051944411276)) (node (lf 12953575583) (lf 963865986091106350) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 1044949473161969744) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 972858889278324756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143286557491204) (lf 83567716098072) (lf 118753161773088) (lf 9740205143286557491204)) (node (lf 127555698196616) (lf 7527055294175667142684) (lf 127555698196616) (lf 127555698196616)) (node (lf 130305886822541) (lf 1008911878103760960) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623227781164) (lf 9002758780282980319240) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1204243) (lf 864790095440904244) (lf 9076734923155465437220) (lf 1204243)) (node (lf 1482805) (lf 783713205037154334) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 936825693675978764) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 116556554731587) (lf 9076770962947600744504) (lf 18143619768329)) (node (lf 516139) (lf 8855301941074556616748) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 90170355744804) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 7674584203072756809742) (lf 3522833) (lf 3522833))) (node (node (lf 999903581552459918) (lf 7084360455804573614104) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953551032) (lf 98964368588852) (lf 12953551032) (lf 12953551032)) (node (lf 1892547) (lf 630578716770140168) (lf 1892547) (lf 1892547)) (node (lf 3440973) (lf 9002839851673342902292) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1107967979624333334) (lf 1335435)) (node (lf 1368227) (lf 83571205799960) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 864791189248278582) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 8707502788712033533960) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 85766739353628) (lf 1107993268392067104) (lf 774704907278172292)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 112158642389068) (lf 5436448841) (lf 5436448841)) (node (lf 131957436268774) (lf 8560172030501967134728) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525703317) (lf 107214598553654) (lf 882806686598234160) (lf 117108525703317)) (node (lf 1499191) (lf 86869740683294) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 85221680873486) (lf 118211661586583) (lf 118211661586583)) (node (lf 958553) (lf 1071933684510490636) (lf 958553) (lf 958553))) (node (node (lf 84122774184073) (lf 10939777148) (lf 9076770969544670511172) (lf 84122774184073)) (node (lf 4362575925) (lf 94566456721452) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 138003205521456) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 936857583674327054) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 9002893895968383074326) (lf 11074084997)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321028) (lf 100064014483510) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16577847527) (lf 7231799291609604079624) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 810734798842003486) (lf 1108004263508508704) (lf 95667109314694)) (node (lf 91277957943850287122169870) (lf 918820094346887196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 8456732750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 8560262102494514708488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 107215269625920) (lf 129755660517424) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 963857190132301854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 85222083526676) (lf 5973401673) (lf 5973401673)) (node (lf 8523800687) (lf 8707836057283482812428) (lf 8523800687) (lf 8523800687))) (node (node (lf 237595) (lf 7084261376612771282968) (lf 1108013064970485864) (lf 237595)) (node (lf 1564735) (lf 864786794422992942) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1044942876092203076) (lf 6376054815) (lf 6376054815)) (node (lf 3522863) (lf 9076897040647423164430) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 936838887815544864) (lf 10134560903)) (node (lf 12416508041) (lf 711654511353249820) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 918839885421969472) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1098953083653980168) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435924489) (lf 94568939749420) (lf 1098968476816900132) (lf 5435924489)) (node (lf 7583703085) (lf 6715389548831227346974) (lf 7583703085) (lf 7583703085)) (node (lf 134705007239381) (lf 698136016694919176) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 8707502790911056789516) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 112163273277516) (lf 1108016358136594480) (lf 118209782210711)) (node (lf 101717107974297) (lf 7896017206044386557996) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 8254783520) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 78068547059726) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 774702707113295896) (lf 9076843038133824847960) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 1080959576537169966) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 1044953871208480856) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473729) (lf 738671705970737172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 954846689523949592) (lf 134148203610144) (lf 1138699)) (node (lf 11611234443) (lf 6715425576528734748700) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 112158508154952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 936823494652854280) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 954862087988478004) (lf 882796790993518630) (lf 12013723795)) (node (lf 64324987297813) (lf 810734802667208734) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928259798) (lf 1098955282677235724) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 117658683932758) (lf 9076897063737167347768) (lf 48929945346057)) (node (lf 1564861) (lf 94566322077740) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 138001998184484) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 828740400520232974) (lf 3408153) (lf 3408153))) (node (node (lf 2214846489) (lf 810731504266543128) (lf 2214846489) (lf 2214846489)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 891789701160206344) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 972886381096009748) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 108861717872662) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 918817895189413912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 864791192335286326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 85767142006812) (lf 129755660517408) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 8855301932278463594524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096337) (lf 963882478899740748) (lf 7584096337) (lf 7584096337)) (node (lf 131407344877742) (lf 936857583271673864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670533) (lf 918841539252813888) (lf 1098979471933243440) (lf 117108525670533)) (node (lf 65424633258007) (lf 918821193724297246) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 85221681004558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 8707691942095406694412) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280507017) (lf 6346382606463792283672) (lf 972891882009591888) (lf 119307280507017)) (node (lf 4094074925) (lf 810743598894448686) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 138005084799024) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1107994369514717198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1098987170796830742) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1080947481909264408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 8855401025763917086774) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739465) (lf 86866250981406) (lf 1108013059601661984) (lf 1006739465)) (node (lf 855780147877691534) (lf 8265096193911231774748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 116556689277012) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990184) (lf 8707908112678497615880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834835) (lf 112155286896707) (lf 972891874627551280) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 1080950780444147742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 138001998053396) (lf 5973385289) (lf 5973385289)) (node (lf 8523849825) (lf 9076861010750892507148) (lf 8523849825) (lf 8523849825))) (node (node (lf 1269907) (lf 8264852997332330070040) (lf 1108019662040252532) (lf 1269907)) (node (lf 4228309039) (lf 954858784151945262) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 138003206422616) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 7969669061156398088212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 91262686642208) (lf 11208351879)) (node (lf 15637880997) (lf 7084324429206577840156) (lf 15637880997) (lf 15637880997)) (node (lf 112713566560397) (lf 105561438404672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7231862342004387381256) (lf 1941613) (lf 1941613))) (node (node (lf 3288604681) (lf 107214061289518) (lf 8707691955289546227748) (lf 3288604681)) (node (lf 3691421747) (lf 774706005648179230) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 85221278220296) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 9002677717688710758412) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7896026202252887867526) (lf 131954482479182) (lf 972886383511928888) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 810742499382820908) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 13288824864) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 936826793187606542) (lf 3482023) (lf 3482023))) (node (node (lf 86441664234464075638292494) (lf 7527055291976643887128) (lf 9076861061328427384936) (lf 86441664234464075638292494)) (node (lf 4362543137) (lf 8264961099116549947444) (lf 4362543137) (lf 4362543137)) (node (lf 876647) (lf 1130533264412213352) (lf 876647) (lf 876647)) (node (lf 3293509) (lf 936830091722620948) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624270987) (lf 89620399243288) (lf 936849882931986464) (lf 13624270987)) (node (lf 15771984011) (lf 7822230220953321111580) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879407095882) (lf 8456355912) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1080994218402152620) (lf 1071931485487235080) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004497941) (lf 98964368547892) (lf 1098969576328527910) (lf 29139004497941)) (node (lf 134702322573477) (lf 819741998834958366) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713788950) (lf 85221546655756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135805122822326) (lf 891802895568371724) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48930482233365) (lf 117656200593475) (lf 1062958376864809028) (lf 48930482233365)) (node (lf 2056381) (lf 918828890305691692) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 936839992360697894) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 972855590743572494) (lf 3391773) (lf 3391773))) (node (node (lf 6509830175) (lf 8855256894083166552088) (lf 6509830175) (lf 6509830175)) (node (lf 1613893) (lf 98964368638004) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069)) (node (lf 3539279) (lf 9002947938064399990804) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p29769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c2c253318a2a1612997c5750bad4cb61f8802908094a560cc9294a64f0fdc993532b8eda1e2a994c2130c5a0c8411f53278086104a992c3f70c26104a991c2ab04794bae1e992eaa643000c009861d09b6104a98fc4df060e04a298ec5d70aea11c298dc5f30d3d143628685090b09434606f90d0a56f0ab411e452787f24ada292c5250ae6149a98cc06724e94c5e2558522a62b1b2430e85fc9043187426d92b88f6f0fdc3db476586424c4220fc8210ec90cfe31e805b083d0cf619e8381067d4c4e01986fea623084c985530f800e000c0ac530d8006056a985c62700a608fa20cc3f908314c2610980f102d60c6411f813b260f1e94982c8370ee50c56030841c86230c541bc8310a60716742df85d2a60305142e18522a5ff045c2d284eaa5fb143c20c52fb8c26193a373c1611f8e060c8404161830206347e7415d82c2003c0ae46e381e6048a342c6e70bca1b8a340c6850bc61a023d5c8390f554be636b86d918c94bde0e880f324254bd613982b6a5e7188411a44d589aa1612978c079012d4bbe36486e0a5db1b2430e86e083df0df41bb85c103dd4bae1898366a5d34ba450481fd13814ba60fb820b16214b9e1e88336a5cb03cc0ad52e38fda21143fc49e593ca07dc1068ae893cb27940ff89b4a5c30f3c1f44221842200ac1468220a59f03cc09452c5a58a4b3c76980d91ef94b7e03c80b6a5bb01e405946ff80f2026a37dc6fb0bda1bfa96dc3cf07d548860de92210b094b6610b824f8c7e093a51bca37040226b40fa89c0a5af0f349324a0d94161cec50645db86f60e0c1f545d98bb615a42ec52d590aa1f4e1ba87d90fa51f2641f87c8a5a71bbc3758a02a5a30cbc29041d583760752096c12d041e083410489a2936f17042e9499d936e082c0fe8207133926de96889a303ea26da968c1f70402292a967c0cd01823c3a966c07901314b2e0e081bb01314b2625686d0a58f01e405a52c5819e036c0728ecca58747dc1b28122a5830f341f252bf802217f28b7d2bf0e3a1c6c8b752bfa2ee1c9c8ed516b85c20e4a383c7070e0a45aa95ec0f90a1212da3ddc83d0f754aee324823d0d3a20aa6d4c00f002a02d26a0cda905e23502402c83f10094ae61fb92b78072104a112c21124aa0892201c3f108054ad61088220a567015c03a4d3581a6038406f8f0e99bb05ec0b781871f79336e69a8cdd02ce336a69ac17b02de34d2958c62f0c9d4ab639692aca55f0fc4300842508054ab636585848143028406e80c31ebd028676480d11ddd027604e800501414aae24c81ff01d1483e1e9920ea55306e41e0813303c14a9e0dc83c5015a078a0f6c1bd03d94a9627e8ccd8eba1e3251bc9ad03ee2952503c74b0e7633321f7ca3714721cf451d412d825a26ac1038a06825b08041058a9c824f049c003812c87db0fbc1bb83eca547010c207475b8966007400785230a4218f420e475980021d6c3ac52a18cae111a94fc07b08b6026a210c06508411de641f877888430fe428e863d08414a76309840ca50f180c11044e187f24a1a269c4d309c2161237ec63d0d920cbc37e529b85d20e4a94cc2e106714a5e0218128a52b03cc0af529387f24a2a948c3f7042a011400f4d3389561612698cd331a621612947c621008a10423efc8210fbd1e5e4218796a51b1b2437e528b8a22106a944c63324fd4a1e288841ea50b143c37e408183820202941c07f01694a061fc841aa4ff0fe420e527d8c7249ee32082c0a4eb0fe493a5279a496347a935c229003d1e269358788a4ef1204905c75f0f1d1ff690587fca4eb190420e5273842e093a938c0f702b149be0798158a3df16848f7526d876a074a935c84d104549a608f8111003d499e2f986e0a4cb09d416241d38b4a074a931c3f9084149861fc8641084149660dd9258a4bf0ebc1f552578376495a3fbc84d0fed1dc641b8770906720f4419525d8d921b7a92dc59f08e51f7642187dc90172134405475f8ebe1ff23d4c8450f511d763ae880ea4b3169c92bc3af03a949563ef88210f39494e1d6922ca3e3169c8f852518f8220fc3c0524f828a06ca926c7dd108620b2925c1bd038202d2423c7c1107e211a924c2750581491e318864ea48b178437c5083a1061c6c38e9080a107420c38f90b2a487421c85a8727217949062f685f30d2d48fe2f085e30d2d48f68f68848a47718dc37c5239875a0f9291bc36507c948d61b091f4a4670d041c482c8a463024c0ea522f8432086c1c9522d84ea0a7a915c37b058148a638287032165489e02e80b48eff1d7c3b580e88edb21143bf47618ec21db2912c22707620a62911c0b103dd488607c81ec8f7f21143df521f87f60ff42c2521d85be0bf290dc2e1243309d41d88392a42f06dc2cd81c8a42b0ecc08a91e4a42707540e883b30251484616f8324a41f06f40a181eca41b184432747b78c3a104a3cfc7950d3b21043cf469b8d3617ac34e40bb814e3d5a05cc0b9001a02ea3b1c7630f6d482e41c8850a4130adc42887b390721eca3d7c84d0f5d481e079801ea40b06f40f75203895613aa900c055016947fe3ea91fd909a1e228fdc8530f2320a43c851f987ca0de419c51f786be47d61d583e4a3e70ec414d51f1837602548f7c3b503a947b63b08784a3d706dc04281cb23d303a48f3c77f108a1da20e9c1bb022e074a8f2c1bb03a5) (ReplayFast.packedGroup 6 0xc523b8c2e10675041e3b8810688f33cfc019847926f645d40d491bb1f6b016c03a4f3fa6f645d412b911522aa4e0c827805304c6477c313825d21ea3cfc0158287103a1e5434e93231f6a015411e82a508f206a49afd35f00e94e0e23c90dd23754df60cf92b2a6f74dec9be538189ae1432926c403249a19229bcc02b050e4ad29bbc02f05e2088a8f1c51125e5476626388051031473e2b48522a33b178493f5007876248b23edc797105a192223cc4792375101625e8404859f00c43019377080a1f6c3ee869d105a08f4167864888f311e402b91d922aa473c0108039006e00d4019919d21ea401c79f84bd050e478c9bbc4292709478e94491dea39f11e48ec805700ea06748ba937700ae4a2223cc47927023ed223cd1d9209e4e0c79f847921ea015401991550e4a45d412b8263222a477c02986032376473c41e91e2a39f4de4217919d239e20a42f0831488f309741308478a70f00dc14e53858c1a4ad492a8404a6f310a49bc91dea707455406c90c2a703455406690c2a6ff0e0c14f537d8e46477a8f1d36f23c54dee42191ba88f311e48ef5379a51246ea3cdc44909491dc63b8879aa6ef1c9c8ef4115822a0ecc2d391e4a6eb00c43018649105a1f743cb8403256a1124140931288f31c9c8ba447588ea15b423c5273857a18ec93950eb89b243aa9b0c35b07c94d76170830aa6b309f42fe5355a1961c4486c52418c6e49029a7c5a726214d3631c9262a67f1674274533d8b3e11c299ac37706814c7e01c93158c2610428f5d31523d63d4a98ac2a3019e03448295311875e4792985c07b01314c1e3189348a60717040f552f789ca1eda979c05b2501110e02d90828103110c040523387a248ca964c38906814a9e9538601005e20b43ee8404a57b014415592bb8c4e08f2953c6010c914a8e30c8410a483490437b52a1a47e4ac28f5d1eb05454a1e1e992438b824812918c5a103a1488e2cf85d6a427167427751eb819e03947b650838c66498a426d21f26b921160dd92f6908306ec909483f874a47aa41ec627257520e6841924290530fdc41e4827834e4c7a40fc3f726291c1e3818706903b08449434161830e05820e4c1b7039107760dc81dc83c706e40f147358b4e48c2203c7290e69087e108821e8447084411141cb836e072a0e6c1b7039907160db81c4838f06dc0e3423987e2101a0f2c1b903c907860dc81e083bf06e40ef4213842608e211ec213047908ee109823a8fb30f5491147398e561ce23c9c7d90f251e1e3ec87868edf1f643b747cf90521f3a40dc829104d1fce41487f28ef720a43bd47f190721fc23f3c8390fcd1dae41c876a8fcb20fc3f247c1907e1f023e6c8450f991d5e42287568fdb21143f64815909a20523e2c84d0f89000642080008acf207c2b348199032159a40bc81b0acd205640a85668f9f20742b347cd902e159a1bac7cf06e91d5e3e6837480031d5c000529d83764cf2949c63908314a3e2a59302867f0fe419f431587f20c52945c21525e548e639692c88443181c11051ef87fa4af2877c3fb254143b62dd92a6a1d30fdc95150e3879a48e286ec065252543261fb929c89c30194270501b837647ba07dc1bf01f51b4639686d0888f0fec22341cf8376073a0e8c1bb03a1075e0dd81d6846b085411a440f87ee103a20ac3f708291976397865c85db086c17644b787fa12da0f5c1bd03d507c60de81f083d306f40f4441187ee1042206c3f708193f661fb928e907b119c20846fd87120e0c19c42a38546438a28ec4ab0a3d106e09e801e8547415c151805707f2106c94590e888370a8c41e87270e1e1c6c86e90ef21da147437e42a3a0ae106c02c927521c50a7614e837b0545106e80d90c9269e106c9ac47d18ace0dd43e8881c906f014c1099335260e4c2a3b9c63d24fd106e82b90e300b6106c99f934c8837415c02990e326d643bc19081a9107a4c443d288370ee6106c09d80ef01e23f6401a931f26a9106e82b805b07f213cc20d534f907a43749b090dd107a438c82b936b269d4dce0918015012d4dc602d936f8c7249fa9b6c05b24e94dae1fc850f067d4da6329867ca5d70e041bb92ea88db1864236521b87a2486a3c2c78506ea1f4641487d0a6cf15ac28f5365864e0e4a95dc213055a1a9c95d536380fe02da9b0c72721d14d7e00280b6a5fb18f497e4803908a200a9acd35921d14d76956858501f212da271c06724c1135627184d4a6b7084c158823c880b0fc4202423f842608fa127c063042e0cd412753598e4220f295bc213256d4d5e27c880f8ace203c41f8818a6ab1c0c876535380c2498a9a8c6010c4a1a9c324534f8e2243ba99ac0f102da04ea998c51b26614c260329334a1d713442c24f6f80a64c22731c5a309d5210e319841d87f2107241ed0e321d618cc1fc883d083b016c20e483d9cc6438c7b790e3251243aa418c843106120d641e8834a69b4d147ec532789ba4c9a3e5c84d0f960dd27b7c0611edd4d2e31992faa647084c99150d1812a049282bd05721a2398a9a4c6c90ded4d1e308925ca68b0694278c03500e913b6276856b09e14d0e1d68298a68317042eb533f82ce415a209c3f708254cf62d281d0a677178c34c533986f60afa236c3f7007e11b299bc0f102754cd631984e0a66717bc2f8801e9edf3dbc063905688db11bc208445f88da)) (q (ReplayFast.packedGroup 6 0x521a11ed4a91bba11c46e88dc526de379431283f9295a36e430081bf0376070499980972946007c18a82811b0608546978d7900a20ac4018823ca95f1e7c95a54ad807e119c96554ab871a0df40dd81c10132027401e829aa9534a246e254a788ee1292a51c1bf0382085c033801ea6f300cc04c423d847a4ad2238d4a326f2343c244838d06fa0a6c2c181bb0ae2070404e8097007e11c2a51d3791a1e12242c181bf0ae2070401e94a3294e34bc0688d9ca94f367402a80e319ed528e948847125954de69bc80d719ed4de606293791a5d52262a68418a9034ccc93f547b8b7a078a9bcc055249533f66c88dd521ea35fa669d3791a12334c68180d30182338c02a8d1e99a7037c06c80cd19a6015467e53799a12355467f80c301aa345c02a8cde9a13522468480d929123424061947a880700c4306840326f151ee9258d169a1333fca448d0928f6528a684c38d070a520416280bd1a1152960dd81bd1339523630c80392919528e0668cfc8807495420154a1884a36baa4fc36304c952769258d30a4cf499c33f423d8f3e08f2a4dd24b057d52560de9494a4f718bc5ba4d29a6de33ac216949a9a2b345421684331b653456677842519d102f61c68385038206f405e927b0629012e025804d1a52138468a549ba6de36baa4cc4db0819525e2f98682a907520c92594890192035467e5495a83e337aa41d4892906334aa49c0430dc552266818d5524965222a48c1bf037a14440ad548f8c3252362328410a66706fc0e09332a91717ac34154898182347a5bac60f0d7a193a530ca61010e2dd2a43d41f1ad5344e9258d12a90b1aec2525483a496030c66b5481a6de3422695d24b1a554bee31792faa8ff07040de82bd01791ee63cb87b89ae30cac9874d47837e06f40b2818102d235c46a3832b02b151f602790f4a66f01340b49336a8f707040de80bc8fb71f6c40e4a4b826a077a107c20f149551e604581caa8ef09041ae826c8c87091432154758e5e195c2c254738b4a01fc03c858506fe0752a38c58f279551be0a78155003d51b61fb83fb08e151ae1e985c302ae07b2a34c5ed0bc21b92a33c58f04125162a32c3d3028607a2a31c5c3028a07aaa30c6eb09f2517e240945d8ebe2042a2dc5c3028a07b2a2cc3a5010a072a525c20903fe292aa2bc209112151562138e84a8a7090416154478caa111a165c3990596511aa28c61f04690b1e1ae824704c90b0e16383830585513e08b929ca88f09cc147541fa83e511c9f6544184da5104132544d89522052a25c241067951262d085d6a88f07f4a0054458e9e324aa21c2410dfa0b02a20c615046950fe3759408a87b168490a543b815a0ade34782b6a0a304e482854398b7e15342e9541fa7ae507aa1bc6d70db2320a904c68f24121ce2a1ac3cd058150ce1ad83ec991750c4645873b191950c63a2874d192550be1e69236a85b1d0ca12542b875e4d828fdc5bd07921bc48fd542984e602b415b52618842498419c4763856e1d8c242540d874a4eac36d878710965032a13c6cd096d50963a58c9285070a0c17c54238656018c93751fb82721ce48fd81e4a83f507c50c94218e76285aa0fc1f728015076a0c82b6a8371d5c3e38322a8331e443da54178d1e3ecaa0ac3ab26c15006a008b16a74f16749d3541384820b02a08c2df068e0beaa07c489280d50363338597080d0dce1b9828305f5502e21f8454a81312a429784fca80f16fc2eb54058cee19cc2fe540386b20f92a00c73b16314ffe113830aa7fb18d432753fb848e0cda9fcc5a12036479401d808d0212007a9fbc3c10b6e04e437781e5064a4fd63e4878ca7e715342ec53f18c3a10429f7c5a123c94fb6628873b189d4fae05c8f82a7d312bc07d53e78f0e20229f2c5bb015a07929f1c36500e206ca9f0c22706194f7e1d693baa7bb12ac2904c238dda308a9edc5bf0a9a17529ecc05f003d4f5e1b283eca7ab1b5436b8bec9aa333ec0b78d50a417482c24253d387960faa1bac5c1241d0ad61ba87b305694b5639586f105be4b529e8c6370ded4f3e31e841889ef02b42dd872b0d1e12143fc87ff0ebe1f343c9885103ca13dc39c53cd8b7604e493b81e4a78b4f1423f53cb81fe0722423c84705f94f261c4829aa78f0e0c14d53c58ffa1ce29e1c12123c94f063338acea77f1cec64747cf8f9e214a9dec80509854b5696a8738a7770f341f553b98a6e46ca9dbc3cd05894ed62678584994b1cec65253b38b424c429d8c5730ba94ebe09b8324a74f16fc9d353ada74a114a9d5c39f0b22022c0e6c10503994ea62ce85d4a74f152c2ea47638ec61ffa9d2c7f10f054e8e31e841ca7432cf49cfc73b167d4e762238584a7371db43bb51f587960d4c8fa539989be1a129cbc241057d4e563af8480a4af168492b53938b4207529c8c06525014d861e59360a557022405382cd03c64aac9c7c76b0f1d4de63069378a71b065c972520780ba481a939c05f24e54e2e01d809aa71301849b753858c4220a2861c62121854bee35d92faa707170c902537b901a13e297bc03f081d4ade3019378882b18840228414a2ab17cc2f186e4a1870114209450b8a1614142c24107820e088a762c4dd21d111e623c8ec522aa037c86151df8c2620a28ddc04325ed20a601f8828a2eb115488ac7f1102d43d631592b6a09f01949444f3f8c66) (ReplayFast.packedGroup 6 0x12442405219878a078a171c1bf05c64862a4cc0b129314f2605383c527910b2e16594b18f561e0a127c24f04d508c611892cca95b481403c91fea9531b7c187410f821e047400f54a38fe24f329ecc5970cce4f62a50c01901694cee2f0933aa1a300ec868549d810634529acc38906f60e349ac549b892a03aaa4cc0af003d5256085801ea44307b4910815ea83b43b41e2941c863b0acc18e81dca923169c0eb5487848602c41615481a3ca4e2c0ea5359a45e4d641c9547f807a4bc2a3cc1d523ca00ec37f5473844e09a2050c0a11dce41b40628f56a8e3035c773545f814e078aa11c8330f3147fe0f6920500ba02da1f1d1ff07c5502e00a815ea7f302a42dd81e2a7c304840eb53d981124f36247940aa563199c95853cb8e9e2f9a9e4c5b703c54f0e1da8095053d4e5e053938d82660772690c2271a420c2a9bbc2790cb94cce3a78c6e9b9f0ecc6e75323827216dc0f052fd8b36516295fd2910d7d4aee13a91f2a563022414747f38fe61eb2957c3b323c94aae113826ea54f0ec411992a584ea0a6a948c6930d2a17f2945c3c1279949e61e292aaa2df06eca394373873e0dca163c071058d45b61029470949716dc525505787424f2a6f2c3b127c1101601784049bbb01449914db3874a36ca68ac3a91a293756032949083330664a114dd180ae4e326e7c5a52785371e1fc92fc9b8b0f3c9214dc1a2de1c0c388870f22d91cd60dd87348fb306f43ec4dbd875e074a14bc61b052d0116022928a9b730f3ca2d4db38b3251e26d7c5c10a9e17526cecfd908da0a626c6c24700aa09a26c1c59302020ea40e44d7f84824b9a6bcc59f094217421ccc39905aa0f8a687c5991a1d145631e851524c535d61da93f89adf35ac2fe872d05ca48626b5c2450d2a49226aad2a503c135360f1938f01d5351e2db813503c134f616b883e9a5748ac1f34d2987a24e5a691c14307a60cda690c38906f2089c14d4d1d85820b1403c93d89a370ec49e4830c9a2b166c0e54d1387060ddc33c829e9a1f021c0e5446b8d0e1b0a14bc03d052e08d222ec45d08d6161267ec5b30952517c27d4cf7809e4aea012c1bf03820092675c50f0df5335e001927e905f1804214883c88df0d941324021804211bc02d8d0f290102f603a81a904cd0086675802119a608f42368ce308de20bc6798d1519ee337c001936f017a033466b482f99a6183c3198303105e193a675c021292911be0108ceb19fa08f40de846f1a2634242368d1b283e357a68dd4a11b79344e23780551b1a36f40688d2288df343c2374cfd99fa3702687c0030066342267ec23d0c1e343c9fe8d0f047a183c9588cd31a26000c0dd81c119fa0a0404b4cfd847a344c0018d8d009234a467b846d00aa371c11e81bb0382025c14b8d1b1a4234943ca869d21ea33f40688d1c9a4336cc0688d209a370a8c0688d1a9a5300846754d258062183495a4d1380423424689823d1a1e183c999864e9a1f08f40108d0f1a1220bc689c03319d5343e11e800319a620be0dd81c1012e160e33c8098809735340b78d628043012c010846f8b06334a010c02108de038c6de446f905e492c2378020905f0084030846e8c4b017c963446f81c63492037c013257d00866c6802100c2347c025823d017e340c0658d0e8097012c6c680030043008411e806f1a7a3642025c04b1af20324691441f8c1a4dda181c003251101be3198b748097000c944802180d608f4669802108da35ac025842d1a2a36bc2c180031a5202f4689404b8042334c11e846d1ad636dc2138dcf19ee000c0254025842a00f400f4021804200946cc404b819234aa012c0df1acd0086669806b047a06ec0e08d9d07f211bc02580210052009c01294a31b060c0c04f882f052e415a025c46f1b3a334c025841f00de189420f83f9294651fc01f8d4680df334c6ce846f0096107c1fc806f294600fc6aa406f99a611bc025841f047a06fc0e08d55252220bc1518dd51b2235fc301806e9aab492c6a3cd891a270324690482f8c3220a220fc23d1b06000c965404b88de3674669823d0096000c0308cf71ae9012e025846f1b3a107c312c82f0c4a492c6924625847a0e341c28624905f08f41c683851b221896a4d8698883f012c300846f19a601ac20f8d910b0600f4134458399ee08f220fd24b019234742c1806f809e20f2025cd9d07f2334c03394a3007601bc064804b1a2501be033924b1a3e031c6aa404b9b720fe4a51803d0c82019c30080c90b0635bc31286a7105a20bc9538797083e12f46a3806f2496012a6dcc06726dd35d66c88d25819234926b7d24b0b064d4468f45838b0615e42b8857f2939351e6a38103044511be237800301c634f6065927888df34f46698d75047a06ec0e080e3012e35bc92a846e9aeb4b2c6694d3d9b3a0fe4669806b047a00840148027004a528c23683039aea34f430d8297046a0c0c1364d9d9b1a037c6af446f889211a42378d91255e36226b7c23d05020a5c40e8d6e9b0711a42378db29af3000c9254d6b9b3210b46c446998ca618e435c86989a5f31743a38cb49a1f364467bc4692595182e10081f70e96295a083c60b05ee041a11ecd0f19ee371411e80611a5e03246ce4d0f847a016c6e2423d847a343c9258d2f018235aa238c61d293108f6a548ddd08e237440de94ad1b7208f40198cf7085a))) (q (q (ReplayFast.packedGroup 6 0x1b648f655c98a7604d4a8f8d46ab8f07f457a432787260c9c15f55c59ec61c247b555c3949614ecae0c135242d500e1d79402a9930f04a6455b18696064aad0c61f0dc1562ead0958b1819568636b95b0ab235644ad085fcab5b01740ad54cfab5a5432199c229299d044e0488113039d03de19980f6ab7f34d46fc80d91ced56f636d81051c5d56ee7738e45017e3d5aadcc03325993c3e0028f0eab6f06740f655b5800a000c05a55ad802a003c05955a180de006405942ed8c9e099a07bc0f70d9e0bb29fac3c127e9559e2dc80ab2b4107361d085950399294e0db81b914a5169e2d381132b59558609f9560953b2a7410381fd14a52a7654e81f5161d54be0999566831f063ca9781dc97eb47c45fa552587865492ad9c0a71a99106e1e3841a957f03fc55f55b18daa300aad7c3c30b7a04cca8ad51503c156b604981d0ab5755bc3649556908f211cacf4323aa86538a153c2a7064556a6ad494c6a9931e343e494c8ab531e343e486ed2991569e1e083c9188d5696139839f0ead568e1d792daa78719e49e154c985be0d14a6455a18d1e55e2acfc3a3080d56762f6931aab371e2c3df82fcab33001400a8128ab2f48fc9b454bfa97e4fe2691c24106ba348aacac22b0539564e14c86530c3619f28f6c3a123da0722ac8c017002202caac7c015001e02daac6c3450649562e36c8cb8a4a3494482b54c585be1e125f3d58b298a2f9aac5c34d068e3072ac4c2e90671561e35f825505855616120958387a24922ac0c4b50da153c637694f0aaff00540038098aafb005404c55258b6a549255fc103157d55ee10a821704cd55e621f848f090947b608291ecaaef0eb49e95575879e48daa7ec3cf19970eb41f54a07940e332a69ec52b29f90dbe2b18d3d01d20dbc2ad87670ed21fdc3d484850d460a3aab9c0a9149555c61e69402aadf1b2437c556d8b324f32ab5c6330bf955a63468484a98b0d245ef415787a6055a429c3c90b7a0f3412083592ad21e4442983e706f20dec19c94c5058155a61ac83c90b7a51ec0f080a3025e558eab18d28aacf0f043e291fd0646077411b80a3057d5596160835d2ac70e246bf551daa3a1e029b9c03b26e555861738d7eaabf0d641f651f984820f3c8fc555d8e76303a933c61724cd556e12482be86630cc415f55598c2a0a72159c3c5056507261d08595020a0722991c3c12645555e2f086e0a7eb04e42db832527ea0782aaac6110dc147b692882fc909321248f690569097166c1d4884b1a29554e01e803b06155546aa794f1188d553e37686ef198555369958db2aa97032c722554982023882aa3c7231de5551600181248c4b0b1431282c0aa870034001809aaa8300640058096aa7f16f41e481e0a8f70f24a3d553d87564eeaa9dc35307d13206a9d85490a863202a9dca2d0a7e284aa9cc3ab258154de1e69234810309ec0478080aa6b098418855338c2e1a0aa98c2c1058609ec900552f8ef21e32a96c063058554ae10c82170581432e88e90cb051a3c22a94c055258d549e12282c2aa4b1bc439c551785724b9a0a9c0a9092a1dfc999414d82a6053400f533387824fe2699c5a31a653c3e00180b681af4ccca8b40c5818a035c05f80cb1e1d533605194cca6671cec99955238d92491436f53af8dde4ebaa90c4b30b090ace8fe87af03ba0acc0978237066d547e3c6951d8ef20642a8dc30b0c3e0c3aa8cc3c701561a3c2dc848f087e1d8a9fdc3d327f5545ea658c6c9aab16dc2988d54a41316e490455158f1a1de40c7551390a61ce20f8c1f11471544601a8124aa1f027477a54b1a9620a3aa86c05d02b12f5601f92f097a72f545e9550b953a1d1c5665509a5ba000c97842b7878e02ac15b55078b2a04042a184ca83e31cec51d41578b86055c0f855058c7a1be2a81c3bf078e311a27ec6ef095214bc09c84fc8c7f18fc37c484b8f0e212aa80c3c5078e2ceaa7fc56909d153f60978190a737200c2634195a7360652a7dc59502020722a7cc05500b20afa17fc38905fe0a6a34bc5ef0bea1a5aa7bc5c302aa07c2a7ac087038d53ae1d48d0ea42f53ac3c64c6f8752485a337c66f18de53ce1af83ec9aab12a46aa549b8152526aa78c6eb187953be1708336a9db1e34036854929d71de40c9484b9096101a5eac73b17a9160e2c18298a9d307b402e9204a0bf417c7ab82b120e9035e7058ecd01ae3df2062ce0b1be2031473b54e780ae0562a72c3890531538e0198074a9c3029c70354df8c621be2a6ec05525bd536e3e2877ca9af386c3988e1698df535c39d8c6ea9b3015c0af54d78cde31b41af94d69a3700cc14c4ccb99961d0c66742338466346aa6bc66f07da31b2a6ac3cf23ed534e7888e79017e3dfa96cc26f04ce016496c54d1806a0c429fdc15327f54a9e33b92a6a99f024414c54cd825e07c2a65c747199d53260998324a7c316949f054c78b7a4aa2a5dc49101d519be3a394ba8cdb02a42dd8d4c8bbb19bc2ee866ca98b1ba43438738a9871d9c3b487f70eda12142ad81caa983089c33c829c8ac712549fc80a90efd0c7618e856303c552fe9958d0ea97b125407454bb8e9e333aa5cc679053506860d081eca96f4c6429254b587020c2aa2fc67925991eb6397827907250c760dc91fd0f5e0c743e5441b8b7a517a0a0c14108351dfe3bf878e8ec303a43b087aca967) (ReplayFast.packedGroup 6 0x18546a98cec9b03144c37b4d538e5e1cb41fc956a9a9f03cc0cd815e9a97368c397872d042a0fe46968da70c2a55aa696c3e50c8a09b25d4c7310bb91c461c58387066e0f941c785770afa09b43888d2d0c5e18cc16085291a9636ac6c28da11aa6379c18c82ad17521cec5d54d4b870e0e2c19b8da3071e0e1c1608d8f1afa372418d82ad1a932e9c3758baa9a5b08541c58387066e0f9413686150e221cbc39685fd0aee15f41fc852907160e1c19b8d7d1b9a243418d83211a91243648b86eb121934166df8db1085633b2388c72d29bd0f96129825d07ca1c4468293a31a5a0e2c1c383370aee15f469fc5210df534b69b58ddb07160e1c19b872d1b4635f46a586fb09e63dbc69f871d0df2372c2f084df0dbd2a762a692f2841f083c54e4d0584ba0f9439187091b551c4669690dd04ba34b421083e50e2234b412e84211a0a0f92696c25d1a5a0f92388c7111b4934b66968da30e4e36fa696c03726f90f9613083e51b852e8660f873b18410f961308d9b04a6360412e8ba11a5a36046d38d4f06320e2c1c38337071e37849c482c107c937866c08da71a9e0c641c58387066e0e3ca894ba184c2094c6c0825d1b4e0e3c1c3838b0842378c19c831b1bc22e84a89c2bf07cb366c6d3837f070e0f925d0cde104c2094c6c0825d1b4e10846f1831b07160e1c19c8d9b071e0dfc9c482c107cb0f946b483db174137861308d9b04a63604696c2ad055637849c48d2c9e2718f418a4f118bc21bda764c6370d3d1886397872d042a0fdc31085fc9bb7189c6be4d058e4e1c3c6d547118e22376a681c6bb1a0a128404e8d031bfa4dc47954d059a0a340ca894d05894202746818f110d761ae435093711a0a3c4c7968ec9013a58aa764c09d00aa3b247908eed07c258c43918f1cac674df401b8266ac6301540d4807504ba001477f80b705120a9469287b98f720b6a9d8c28925693b267ec80390822103c76480750c3a167413381a3276213aa789d371094202746818f131e2158be38a8f3ca6bf00342234d05a6e2128404e8d031e2234147894f0185123c02789ced1019a3bb2788cdf126e23c32764c03900ea153c2074d0580b249cc15e80b906ea4d7a681c4a1013a1aec7648f131a063414786863926de106400690ef2c5a1c84788562d8b9e142ab14c61d24053b26250809d01be0324b1493891d9158ae3908f28ac53037c7765513894202746f784a1013a37c40668ded271237da0e7c3af039d1e462de83c721da1a3c3c8951286630e24198562782025474a7d56258cf21b0ab11c5c1079e07b2b10c13325520d14a8f42258c1a0892b0fc51b279d587602a8074a2d30a8c8b48feb85ee3faa64cce8902e638d25c3cb870cce3262b0dc5bf27b958662d184e6844b089411c5545801e551292ad2550471585e2d081d6a40716742a59202ac2b31bc99581e0ac2718cc20c560d815a482aac0c6eb0a0153d689a842d224147e61ac91f889fb16dc27e52c58b3253d2050d2c501414f861cd93e083f307e4b0641e587820792ab0c35d2ac154ae1d792e09b5f16746d7516d874245b2a30c2eb2b010e361c680210cbe0df414f52d5804e0a8a930c5b928c10b3e31382ce9a3b54ac68e514d87864b5227bc3c909ed44460329260a1fb0f0c5d04faf87820f245d542338c2208ca74ace95084a3ada7bad0fd1eea3ebc1568f7ea1fb44448a690fc83970e940e5561186ee0cea9f0c3a527c116be2d785b10b562cdab07c0e1019e38727d4ceb5018e3ea2b06c3bb1a8d48660539218ac17031406480c301a237e2b04c0e301ba37b2b03c06524c558060068003012d578632085fcab7756ecaf08e0701aa3b22aa5c03f08213e867d0913ea9a7534c76ad6011c2a035476a53b5aa964ed470380e31ebd09fe13f865caba357447d080e31c293e86ae88fa0ac0b57cc750560380ca07aab00c0c3019237eaaffc2cd16e52d4616882d516a157f61c08377061957ee07a8124abef0854afb423187620a6c118829ea7c30ea45b846dd87664f82172c2e50db946162169184821f043c8f25423a84619a2afcc29b007a0262af9d5f3235557de10c829aabeb3a84af9c42d22f557c61688b4494bf57c452f82d114b557c616a82cd14d957be8618310abdb3f6420690e90c3a0c42adfd5bf081d5766551808718b12a3e3768a8e85ff0ec417f55bf8766047401f81ce9c8b391469ad5bf1a6a036c0728df09c8b576472254978bca525a521c0871485011e1168046abd7104400485fcabd317a42fb8682a9171784a455495807210429dad54b0192034472646dd8dba48e226bc4d7276906ae1b181ab04ca085401d9494abcf186420655e587020ddc18955e3806a0c4aaf0c0c9018637baaefd4ab1a1157763c481e0aa973d5caa5906cabb702240428a4c95b3065c0f64ad595aa2b62aecd5d91dde035472655d981ba038c6f7547187120dec1894e45a0da51c472255d7a4c657562f684b6aba7017402f94eea0c70abc1559062aba303240688eaa95b32b641668ae0a2230abc1559110a29b0ac48a655cf8bda178436f549f844e527a0d5c363036a09b498481aa95ab0b541688ad4aa373c4414690d2a953546ca544fe1a04639e40b48fe0a8170034a0555cd801e000c09541e58b6e04e40f247758bf2179c372432583221dd43bb87c50eda0c941b594faab97)) (q (ReplayFast.packedGroup 6 0x1bdc4869183214a46a47548427283d21b692b800b00320e1c2bb8ccb0bae128404d409f8bea17bc04f956b0c751a5e1e981ec8c77425431d409f9b7e261c04f86970942369c33c83f707f6167caa08472813f21b404f8dbf130e0bb42e785cd1b86247e90f891b870e22561bf83ea813f21b42fa85ef112a21b42fa85e70016006404f86830d2e0fb436382631c8922be05a80a0915322bc39d88a8912b4f7c34f486d9b7e261c005801912ae247c44a8099010e24ac4368cff092e246a495c93d05da17bc2fc83f70a9a153c49586f712621bac792495b87be0f8488d49579b7e261c005801901321d1c7b7895b19fe1d3c4ab495b8e8e256c247896892af255c04388a899ff0bb477785cf0b9a33fc6c249319262246aab5cd7d0d3d544e05382cd1e9521b6100886c921b243437686ef130154161fc8d5ea9ff0c141c7837f053553d63bf81e2a96b06047df54a1a9f604040ca483f8b1e082441f546d815655e23c4c7890b95508e2d184eea83b0cbc1f653ff81fe06429f8c3c52b654ec6a5a83e6898f07249f384c6a70709cc056941ca6cb12fc7e7532d8dde40b28b1c3ab22c54b2e16f83470dde4fd28b2c34722ed458e1708353061d445e18981a706194406abc87f70ef9436e05480e6a12b1d1c3a7899a9edf081c45745798af217526f1cd59283d370e009800b2596342227bc43f091e13da6b4cd6901a6037c78a4d699cfa03646ff49938182031c6ff494d9c2e034c76b48f3929a23cc4c9494d8e8623cc4cd49498bea179c6d38945a3e219fa3bac5bf0a3d0bb63ba82ed12360bb44a482ed0e8225323bac77507d9231e46380a711c524be46880a711d523ce3a5873b132922660668f5090e316fc290477586ca179c2fc835f0eea16841d791e50dc2370a3bac2ed113221c400e800b06be23cc09180ff212a1dd44a285430db2400a3dcc3cf2705151689b90cf051a3c32176c92f1bc6151488b85e71ad217bc7b782ed07f2193c35086bd0d76098412d872521b6440488c916322ca0a246d282ad0f7124be2a2911705da0fe41fb872522b5151617683f707f21514390917c8a8b35a4009800b0a8a01d2493c013294115161fc82ed0852151499691608a8b0bb42148d6907f2068c7fc84bd1ad2068c7b782ed06ca249c84a8545125d4cb639282ec9bc70bb41fc932d1bc610a421191a0a65b35a4176936508460fe4996536587f20fdc8bc912101ca422a996c2630e4a457288bc2631ad141ee83d83df07c2445a83dd07b07ba41a27b7c2ed1ad20fe47b78263265a10a489a83e121394cb61fc83f722420f84845528d8b8248ae2d085d4a12b0fdc1fe933e9edf0fe47b7911907c241f27b7c3dd07be0fe48354de387f20fdc8be842f22f1378613183ec9b4b0a246924d8187aa516a498c91f0802249a1edc56923c90bb66b483f905da441c12b915f04b63782176c3f91ad2004c00582ed22be01d41fc826323560fdc2f7819d06c60d740d187150e1246c48d987751b024a32176c2ed07f2378c899834307f2439411b83f722f6099c49883db213524c6350860d0062426c072919f0d761af48d791ad055a0a243dc93b085db378c6b480130016369403a8931046e17bc2f382ec9bcf0f34915493187f20d94899909b07c224c26d2c3f90c8e36948d54de39ad2098412e83f922be378639191aa9bb70a1c79b4dc3803a002c1fb83fd1b8604a26e6d5f3086a10ac8be4dc98c0a00c41449423276135a66b4898d9b7e261e4c3873b1319370e27385a5024536fe3a687451335089601882249b6310a47514d699ad236c41fc83f70856422c06f91209b630fe47258d691cea0f846d885370a7e36fa6d8c3f90bde17e41f683590df21c2c7544d699b6235a41fc80df226536c61fc909a9ad30fe41fb95f51d6e36c42f785e70c9e004c0058019094239e46a580d91bf635a404c4dbf924e4e9c4954db187f23a841fc83f71b62109c8bd4db187f2467a6d5c3d52409369e2cf946c9b4b17bc2f3864e9b4310b474f4d9f85c20ec49ff4d8f815251ea6c3c3d503d93616680921e86530ca49b2423b86360ab411d421f8c0e1e5c10f82ef0dc1360625594ff27b935f61d793ba9ad316849638d598b8217526a5cd4b1ab2393c0648f609ab3037c0668e149a973dfc73c80c720dd1136a7a8e748807113420144bf897e3f2425d8fd2897f12fc25e9094926f13a49f884ea9107181c9d8487d8aee15bc2eb4711a632220a31dc9370e7624f230fc63b0d3d0f964b2873b12d10c161828d8f1a960f92182c3e5060a094412a821510fa187c3888d6901be35b438e8d589ad3361c38e8d9e9a97037c6b0487d8e5e1cb41fc95e087cb0f94182825519ea09443918ce68c431cb4a82430587ca0c1443e86211a0b1c5467d46219a0a1882696c601085a4cb2485c70308f10c16310872d060a188443e890b1a5a037c6b64d2d8e2a21f2682c72d0609242e39687151b3e0c1618295a091071cbc1c783870c724e2415f869e90fb188412f83e519ea1c466cd80df1ad1188631083e504d918866a586210c62085430a8d531215188610a86151aa634b46a5871107ca1cbc39686210bfa21f4682888312171c346e648838e5a360243ec72d11061bdc37c8513029621f46df48839afa0e1c1c583391b9a0c6c485487d831a220c39d887c9a5b34b41f2821519ea) (ReplayFast.packedGroup 6 0x17ec10a8ef5210a4164624955511a60bcc860488d875e0eac004801b042a0d949618ef51fa2312444442098bee17a400480110cfe1af444740db8bee17a4004801120e619fc06d86bd111e085c10a826881b70ebc0048017012e39141d585e90bf60fb413190710dc21c5483b40c1804248bc1d78009002e025c00880db0182226c6b440c1a45e0ebc0048017012e17dc2f480110cfe0824060888d1a6a226e6f0888f911e55ea446c5f1042e086400880170d720b0493f80b71ef508262f8801124fe3c3206dc021245e0eac1d780db0012005c04b85f70bd2004406c80cd041219fc4468d3507da223e1b28074911b17c410b82190022005c35c82c124fe02dc768420981ca03647998209111e129a104c21701b23c1c10c82c11e760ab447082091119223e35d8f390bd217ec370962e81b7002400b80970bd2085c10c80110bf61b84447889b01b6036407280cd1e7a3ccc76b88fb1a060b0405b489b8bee17a400880170cfe57a42cf84a1268222ba06dc88f0bd217ec3708009002e025c78a915301b623ec69c914101120214250889a911f17a42fd86e10012005c04b85f70d4219fc6ba8f1522a634e4042888f1af71b5c4524d758bee17a4350867f0bf61b8406c82d71a723cf24c7c0090022005c0dd80971a1123ee47d86d7131d23e647c86d7130505fe0be8e1e82c305840bf8189031638920b0c1611d1205f4715416182c205ec7f6417382e635d40b7817b1f7d35d60b98e2b02ce38ea0b9c17f031205cc70f4187830e05bc8154583875a002410c8215002e160cafb4d738b82004400b930303da0f5405b48579326215c4344993841608044484857840e215a4a6c993129935be05494bc9aab389c7fa84271fe135060fe81f5112134fe2c884f69a7724cc3a389969a73234c36b88d690cb219436b88789113234c43080ff111134c6477874f11f902ee16680ba9a3b16c42de85bb196133fe0bc8e4e98932fdc82c828720e52fde146828b20a52d7647e86d912d923de36a88f696b70b7cac6499b84824a62062c0c52c16582470980d51da52656044808714d1263600680030131261ea8e8c6e930304e41a386ef078248424bdc7290b261f322b2c4530aca13124bac3d5248525c68808d0e92d316cc248848692cb03cc8f2495f87aa002a4abc0751c8d254e4a98c4889ef06e427b49538e76312a49ec3af0b424e4c49e91e49293020c0734945a9b2001c9be493dac46247c6e244eb89d6524c27347d98b821f62498c1f70835002e2e09243001607b2497d51f03c124aeb0690ec898f165408284c6924f04d46aa423f804e013ca57823e85230a4414a8392923f01e401d800a923748141bb81d4922f09d4924837705352436030928091e7583c7d448eb83ea53aa28ec5bf0a3918a62d895dd0b9508ee314823a8cab195403d84468017002c90348e3801657aa087c00b021d06ae00581aa829b002c0a641418016050246fc00b293123460059358918f002c68e48b3801635ba454c00b1ae9221e005940490db002c948485f80164afa42dc00b28dd1f6e00592688bfb002c2fe401f8016007a39ec3ab27611abe93f85eb088d1ab626e92968cfb00e420746218aee15f43108d3e8c771a1497684e88c0b372c1798da28bf317e43028b530cc22d6a302c6670cc62fda2fccbf916ba199460842f5860a17e46b98d7b05ea34e22fccd4105e60bdc69d41d780ea00d40eb40138026374a2fac6ad0c0a00c414487da8bdf00d402b819700e9179ea1b93d517dd11f6255854b09cd11ee08081c687fb002c14f829b00f249aa171c00b07a209d4170921b05c607041c69553003e574caad421f8512087a1fdc38906f60c2a1fcc3f92016391c0b48fc687f3337471281671c69009600580251a110fde003930c8017002c31d42ed81460bb21f2c3cd24910bb6831905e8017002c4c64163874a53ea04fc3c91a8d00660d4819d0a49004e18282a30512364a005c0130b3e168400c800b0132179c17685cf013e17d41f68163075a176c14f82990cfa097c3624163813e17d42f386830d8623ca00ec4331d21004e0b1801305da06a41f6401391e60bb400e83f70032002c25080990b9a004c48d9483243d058e176801d0b9a0fdc1fd88a907fa06f448f401d87ca175c2df85a926820fdc176852b0bde179c00e80130bf211f42a786f70dbe22a4a198163121a0fe44cd88d1130225d448b86d520a10fe639581b7013e0fe439d897112f6165425491a9237a13e423d880e88fb4d041fb86af08fa0ff442d81f7110d11f604f83f921323d7423e90a08d5f4d0449343fd840207d442f43fb87f23584a82921e87ef17d42f383f707f6251433e43fb875e4eec43683f7013e0bb400983fb07fa006405b8dc50d5e26544af88e3118e1a3c69885cd12923e9424789528d5f006400980b71b8a1cf44758969125e1a34357473d8026006405b8dc511be1cf435780ab015222ca357c2ed013e0fec1fe8d310b9a1abc7d2473d8e7a2592436c3f7002600644958d7d016e3714436893091bf1a2c34488de90db1cf443689649263006400980b7013e257c47188c7282d24ae1d783f7132a4eec475809f002600644b480b70d1a02ac7d9486d813e0fe48dc86890d1e238a1fbc1bb10da487c2e082ed0b9a16fc1d7809f0bde0fe42fc83f70d8a0fb41f582630796)))) (q (q (q (ReplayFast.packedGroup 6 0x429420190bf083a18e4161825d211206bc86e8726835f42248328403217e3f5480b833d02d60c6438e89db218e20840d74627933642da201d07908063dac31390b123be030c77c462788063dac06890788807100c02a8e590a4f41e4071882b2161100e94490a485b703c408342a5843e41e211bc1971fa9087e2019097054a396485282db1ed64e24862821f2162210c85f803900b6087411b80bd17ee10bc85b42db843e0344858421f854a39648528403212e210c85f860326e252348628479055a1a9c1448651043e3dac95e87a10f4620c43dd86690e9e0b6a10fc2a51cb242949b88403212e523423c88430072016c10e8237062a099c05e807525e617b42f081a3033a149c208901709561d94731821f0f41100e20186492161100e3138f6b214a100c9c490c48807189c7b582a51cb218ac355869908063be49ba8c49217d1a6685282a51cb2016c2129289217d19263138f6b00620a9472c90a51e7e4dc485f90c50c9220743ca87970d3a20b43b29351202e10a48f190b68c930a04144828708f23be423493128c4f42941528e5900b6087411b805101863be40199371218a4a2485f80bd105e42da2fad37121890a961528cf7217d0a9669a90970c1a013c8528627085a17d4324883d01c611e415290c50d3242c269ac04f214a33dc85f8d3521ea4af486293891ed534d601387a10f2e4adc4418ef908da11e267bd0a501923cfc7b546498c4e10b467b869d0c9120ae8ef80d51df1192601386030f2a20ac95a82d70c91312642190a497ef016c10e8237108642fc03a8603107a099c0ce8053202d2d7638e90888e4f1c9c85b499b8e4e42224c7c0032501262603d845b21dd260e1ad86fa92ef1044209846388c6115c266858492db001c001815e92c33fb40b48e8891fb16d4ac0483f892620fa148c305052111ee2ca847a8c0b181447e490f884a3682198c381066123862d888e08a3b152c28e447d8b3a11f2480c61125dd23461c188d08cab118432a48fd860a35da47dd4e9244122ce95388b2864f0f4419348f98a6e498247bc5b52299043e1d9810e91eb0f04ad448ed86964eba474c5b3296523961d392b091c70f1c90448e183fe49e246dcdcf2b7d08ce307823291af0f2ca0148d1871e2342458c2752785223e166888e90c7218c0fb95a3116123566a0887f1175234e2dc897085db0bb482f8f67055a3d523b2c05321ea43143b290ba907f0b34055883e916b0e8468748af896e4e72452c4cd23dd0d061e88340912b1ae4161488f88d6029c3bf45798ae215e2446c355133521fe3a3874f132d219e6248ef510c32fdc77282891dcd215609784fa8f0b150cb13467f85620abc87d431b810a0712146c5f10bd2085c0048011042a01d432782688413144c2a94017a9e6005a060c73b121d005e06083cb0412005c48942098412005e39d80168413082406083cd11b60b344744209851a03041e583cf016717c42f485fb0df21b848ac821721fe004400d83210636409488f836502b1005e06083cf119203041e683cb079e085c0088215002e19fc48088db122623a43c2820906ca02cc05382cd1eda3dc47bb83191e960bc40cb8f428f0b03041e688db0796244c1e780110036056443f813311d2004400b80b32a2519fe06083cd11ca4f5c00d80c1079600441e78159079a005c05983b70be217ec37c867f11aa219c16680a703ee3d5a33fc217014e19fc16688d310c207dcad4467f9ee23e141908f4a88df1a3c05691fa88d716c40ff921888bb1e149d5428d8da603041e683cb079e0edc69c867f051a57a4235899711fa232448788e50e560b7c0dc95a50f8e1d144c088f908ba25da235c6d708dd11762d18387070a12ac23e85bf08b90a362fd83cb0be21be414688fb08d6198c42a446b8e86265a146c3cf07960f341db846b051a223447c87450dae2402446c5f70be2128434f86c291131b5c45a428d932e0a34250874511f111ae446867f0da617dc2f885e90bf6238c44488f908fa11ac4cb88fd1192243c4728977073e06e42de8273229a1a3c4b0488d8cfe168c2ce88f911132224235c5fb0be21be423548898e8a265a235c46b0cce215623c87d38dae240437688ec88d71b5c47a428d932e23f4464890f11ca1cac1cf81b90b7a0b7c37682730fa62154235873884371cec4c442058dda243a060c8950bd217ec060820507da223c10d83ab075e4f5c3708009042a005c146888910ca1cc410a88fd114a03fc100888c851b025c146421b8432086c4c78392911f223c46b489b84023f4a447c73b11b52226004801b0346048a146c889051a0a2c86b48899e060a2478c420581820fac1f683af075617a4004801b0bf608241ac92c30dc20854102888f1112226c83b828920b5226e10a88af113639a2457c2891d02226e0bd887990f21cec43f488f9fa63f9c06f8e2e840b004400d82151a72219439888fd114a1b6407f896d111a08140f9898311924e9c0af9622911b3f141448fc28cff2d7436b88f6840b21941028d7a88df1cec48040dba1be44741438f1e8183008491780c101b60ebc0048017012e17dc2f48217042a0994134888d1c8a1af433f4209842e085423740db81b60ebc0048017012e0eac2f485fb04123784370888f1dee1c54779488f81ba42a438a90ae84130ebc0048017012e0eac104888d2af6) (ReplayFast.packedGroup 6 0x48ac40b48758fe2020c22948179a5a16fc4cb83f107ea0fcc45988ef0e56205c4498919123a06dc24b808708a61fac40a85b91241205e47785bf1a5a22cc69d81b7040207d46a080870e560fc41fa83f310ea205c2ec87f10912114a43ac5b910ea244a6a0c8c11b7221ca69dc8ef1a731cec45348ef932e24ec45688ef03ea36e44674d358e7624d2698c1b7113d22ae45588a70b322552696c5bf189123be47788ac925b0fd44964cf78b3e356249ec93d12fd20a630e88289893167c2ea43db8b7e0f6a5fbc9790a72251a5aec88112ce24544a5946b07a625fc2d98b5c978b1f9c21c4b5d87ea0fcc29c84390fc21fdc4058481299a13ea5adc41925021784001841095b3104423e4aa980ca49fa489c5bd122529ee78985208d570ed480d808d23ca02443554a11881e1034001919c93e3393c847897d213520be054882e934b4d04467499b90ae4dea21cc3f100da10e24cbc7470e9e26624c9c5e3088d1f961f883f50fca201426280fd020605ec957843911e1263e37d81ae92fb00e47da495f800a10424aec98f081d25160db87cc898f1b64263493d922a24e637d828c92671db4a4e48759b7221d2496c857101a13ea444c59b07e20fd444449239002130a48fc59b07e20fd436a84c291131b5410088891b05244e2dc88c2920b233c34c88ac91df0804440482f87e616ec417450387ea1bac28148df8e86257246ad11508a522ee2db81b907ea0fcc298897b117523361fa86f10a0523260dc83f507e616dc29d87cd1177203443448b38b0e1752455c59b0b2e2272454c3f301521202448d395102d22269de8780910f21b42dd887490db164c436487f9126165408084c490f31b542c984c290db0fc41fa83f30e521b549de881890d30fd409a84fa90cb12242ec45598b864f72265c3ab22d5132626485590995218e43180ab014e2ca2431cbc501522baa3aac321047d035e06b875501ae1d343a28c7490bf09d41bc82e7053648b401e801e90b7415ca6d8b5a90af0fcc1fa87cc90970f44a21483d8ab2155c37584f8906310fc417d27703c520b61a4834b068e27ba415c0612105207eafe94ee903b00ecabe81248fe717040a681ec8fb71af4923446588ca579a3b0c08904e60b343b088e48fa709cc16695188f8f0b3413993d90fe623923ddc4f520511d961da81d48e4f1c9c3b289a5020a28423b2c0ff02062aa2393ca7b13e204045f6471d80660154966821b29c51b7e155805104250026004891e8d5700244af400b8012002a34cc00912790b8e00482e287fb00241fe45fd8012354a087c009021d0536004814c828300240a045fb8012237a2fbc009116517d600488868be3002443645e98012217a2c1c00910b50b6e00487da8437002445442198012207a10bc0090bf9007e004801e842b014c9944205887e23a2060c68f270502ce0b681831c65006e01682da802f1704a244009842a00242fa40118b4250e2004c5f10012006c2fd801707da0d941ac835f0df2568c9ef80c1002208140d7821b276604a49d385828023004400d81590bf617a42fb85f12b221b8410b8863043202cc36f88790d3204cc35546df9e9e0aac80e46ab8e76232234cc1f71199086610c886481830304489421983ee22244644215842a17d400b83ad2bee197c10c80830be217ec9e983ed06be081437c81af0d321f4c42546998e7622aa2c1c6ef0dda25f2146c6ef035d085643f8215002e160c34c836505191a6643f83ed042b264c34c945711aa21a4482892d0d56085c10a82650b8224cc44885e90bf636bc49186df0daa1c7469895fd15b20c4238ec00900360bbc1a3810502563fba355d457125a264c43488d5126622442f48009003617ec1b188ef0dc21b5c35582631b5e248c09595bd020a037c7f346ab842e0854134819d1ae51a9e2ce85508d333504a2b88bb125a0dd442b4219843208549a180168597022c1658db284371d3410d46698dda06ba329c2df0ead08164cb85f10bf61be410281ae8beb17d469d46498942175a2fac87f0e7624e2202c3d50b820684946440386b24a521edc4ab0a96148a18cc22b254908de0bc81751c9d087e36286530d8d06be18c90bf0cd20c6485f81af212e08dc2168e59214a016c21490b70352538c83c8ef904ba417410f90650c82030c18a8f6a854b0f6c0f64237a0f242940d79097063242fc15287dd0806431c11b8e591a5a12e40648f6b2b9e0c52201c31908050a9683c882d035e425c11b8e59063242fc9a880c9218a3dac9c490a4846f19248529079054a08dc7b542a5835e425c18c90bf0c02014441e85f4846f016c152905d20f200dc18c90bf035e425c3009389218a20f49a88053105a405c3ee91e3216e101411b80748c4f067c4a243198632312472c45278f8e2d6a18cccf720f106be2938e59035e42fc18c825b20c90c660d790bf0a4e396413083188a4f06bc29390be86330a9482e41af835e46ec863831920ba430c26e862686330c6415290648c4f1c6c85b41af835e41e2201c715217d06be20190bf0d32189c41090c7035e417412e8b5c8c4f100c34c81af20ba097431390be8d3339640d7905d01c6035485893851df119a63919088835f06bc7b5821f20ca429402f92748c9341949b690a4835f06bc82e821f20ca0c6698c90a4835f032472c82530192396405190650556)) (q (ReplayFast.packedGroup 6 0x164c23f89630b0e20242da848107e61284453934123e235f446588d911ce0f2405482cd0d1e09cc3b1447f91be202441785030b2616d424083f30fc220443af847f0d122642417c5030b2614b44a347e1907a2022240c5030902164c4a3849112c5120624088771295120624485d90a56140c24085d70b5217043f088cf037221b44cc47e1891212042eb85c10b52176429585030972058c3f085510ff620bc0db8858905f221440cc1b910b11fee21c850307e20fd498883af01fa4d842628801101613ec27c81b90de222e23f0c72b0a06058c1fa83f3118a06e440c880510f225e2240c1630fc21fec2cf84890bb214ac3f085a1090221623f0c59f0fc2122c4ac48158e521ba444847e18b3e125c4a74481836e22742458d308873140c0b1899707ea0fcc48c89290a5a10e4435893b0e5616d43f088bd0b820dd448386f109f220342408489002e175c4498587128912064cb8921132e24ec0b18929087221ac3f088bd06ea241c28189190a5a0fd42da86f109f21d74427952510221d7c1f984810d1e028c4ba88dc8fc320bc4cb892102c624a449d891907ea0fcc05488f889f70fd41f9872b0b6a205221cc50302c6265c49489190a5a13ec40887e7105e10e227dc163132e24a449d85b50a06246429683f510d213ec45e812f026e170443245038a06265c49d850310f6222445689990b3a1f842ec854f1102058c4bf87290b3623244d247e1933221fc4408489036e1ca42cd87e11b5e233a3f0c16312fe252c29b83f107ea0fcc2db8891102a1f84384843690ff21fc4a5820111dd21fe0b181650912173445087e10fee080449e831716ba259c43f88ce9143252c0b1897f0a72122421c489187ea266a444c50312e5221e07f8d5490f7140c43d89731b7a16840e188870baa17644828881129616a4244853910d22f1440848879b9e36f42d093110386058c1f884df09ba24144408903133204d436b90372722460243dc50310eb058c4bf45039012221c44888890a0621d443d873b12dd21ee39d8dbd02c6232c43d8bf70dd60f24434875d1afa213c4b188e70d1e1ce2448c5031a71222628188870d3234e2443c9971a6921d60b185b50b7a228c34c88c490cb1a5c4834503836e265c28188650b3624d2281c809038606dc43b853710b222ac281873b10e921de39d894690eb202437585b507ea251c4b788cb0a6e0f2427c88130e861e4c4c884a10bb2153c43d880f83e6351a281c8090b6a06dcb11812f101e140c2c3859b10221f9c43a852b10ee251c43d843909124d0243bc59b0a9e25ba43ac5871b8a028c1fa83f3136e12244a388f912c521960b18997123224a429b8858901f1cac1fa83f30b6a203c28148598e560fd41f985b50dd64d5a40bc72b0b6a24b2404c1630ff71cec4bc47e5879654ea2b3c5bf2891058e2b3854d0a9614ac0b187fb10121f944a8887308721f8c401887912a91f9640487fb0fca159c2a6854b0a560fc41f9881710ee10e43f187ed10b2228492b808308a6165c4b7485987e20fcc043859908a5205e3f285670a560fc41fa8591102e201c26280fd2766221c48f8864902f20243fd87e50ace153429583f107e61f9c3f8843908a6020c043925710b120263fd81630fca159c2a6854b0a560fc41f9893f10de250c2c88947111221e444b880710ea495a3fdc1630ff6205c49f47fb82c6125c248894e82c7159c2a581630c9225ac3a189728c93167c23dc5bf0c91058e2b3854d0a561fec0b188890e7622020b1c7fb10ca20243c388070fce159c2a6852b128e21ec21c8201093a07240b1847b132223fc46c8083298121962ca85670a9a14ac1f883f5098a040443d47fb8ff6159c2a6852b10b2225c43284390fc6200c443c8a710f30fc41fa887890cb1fec44b8491113d1fee2cf85bf0ff621943f2859f262203f434c85670a9a14ac1f883f5110e131426485571196251c43d81f70db210e447f87e123fa47d49548910910f20043fb87e50d32258c465887f8b7622a2432c7e50b3e4c4407e86990ace153429583f107ea164c26288070fce503c43f8865087206e4443487f8b26507c45f81b906e30dc44a047fb8912175a3f2c99712321fec3f2482f932e24643fdc49112411f964cb89210ace265c2df882f117a1f943fd946b120e24ec44886ed03da144c0d747fb932e1fea3f2c997105e22f42b3854d10d6152c492852b28d6241c3f287fb8b7224ea3f2c99707e20fd41f988912486028c24087f90ff61f94401887e8fcb265c2d089350b261f92448c3f3076e0f5449d88dd0dda1a3c9e2482f8ace15344cb886b03ee265c48e893a86e30fd41f9882f015216ec1b888908acf159c4cb8d35132e159c49d486590ba152421c4817891e25022b3c5bf245621942b388170b7e0fc41f988c31b8a36e405193a71166235404384530fea1dbc3c380e71a2a4b14696887a91ab0fc444b88a110b201b42a089f0918722cc69d872b1226235444283c9105e230a46ac3f107ea0fcc0db808711a934ee46788ad1a762662461c4491156227c4b188c31a770fc41f98087275a23aa2b3c5bf0baa167c4ac85bf0baa167c4aa87290b4222740db93a712a2161c40b83f507e6253c2dc88570ace1e2c3c38d8f1b06350241bc321106d34b603688970202250a48ec3c9105d23be1f881650a9201b44f848178b7e) (ReplayFast.packedGroup 6 0x2f3c66484a10dc635f42628ac7166a32b46c7878b0eda19645c583a5010a071407f8853181231040ae86fb06be04cc376885d869640b23fdc0ff07420c6a3bfc481198a1b8c16882cd18d22e2c26283ad27a62cd462083c5014e04cc64381dd069653b2240c6e305b20b5c1698c6917162f3c87183590901058e40a87f714661b8c0e3877f098a332459a8cad0152363c3c7876b02c51dfe3fb877e8dc7082c3718c6882c7058c643477f998a1d0c66441c78fee071c201cc690e8e33220e3c7f7193a28cc40a86e30efe100c59a87fb158e021c2cc81c7179e332442e8b8b28b21df48fe8853298e310242ec3c90dc6438c65694bf07420d7c60441c7878a029c1668b8b075a4f4c620813303ba1e2c3b681c720ae03f4604873d86be089c39e47fb902a1fdc51986e3075e0fac1e58480880720543fb8a330dc632742e08699079e588ca748ac707da0fac04383ab075a302404e80ff08063b6a3bfc7f7193a1fec59a885d179e33246be8ac7010e32b424780a90efd2176664841b0f1e1d7cab38cac8ff71fdc64e88150d322b1c04394fd013a3b9a240c48119911b8e10081f7158e1a6459a456381521b8c1b485628fef1d3c05d47598e5a4a6a355c5a10d550006000879482c701b4a5d400182c60002265c1630eb10ace3768c30817702ec39d8a34817702ec41e885f102a0acc26584a1098a21b4100865910ca1fdc97e80850f061dac39d8c89195e01b424890da8cb30eb433c90e304ea1b1c12f829a8567132c40a885f098a21b410083a9036e1ca432c88650fee21ec97e83c5014e09cc166877d0f9647f416e87fb07960d6415947f78e762e3232cc4a1098a08041d686790d861b1c31788650d3e217432c87f7053e24cc3c5487786b24f4c43ac3791afd21ce6118c888fef51ec5e890ed195d132e3fb881510da132c10094eb0efa1e0c8fe87f110e6219443b887923fa55dc43b4873840253ac3c187f1010e0f342e09623025e332c9dd83ed013a0eac1a1887301fe3b6c4c381270a564ea2439cbfb27b22d5a265c4cb0fef1cec64f44cb840253ac3be91fd0fee132c440887510fe21ca440d4eb0f061eac434887a90ff0804abb87fa90f71cec5e846e38b7625c2265c20129d61df43fb8087037a17041e78dc52c46332c04e8d0123fe001403e940b09961b8c76d80ff17f6302cab38b9a90f321e46c793d9171921e64298cae90ef21dca638d8f186121de6219333195d1fee3fd8c4317a20f049cb487595ce2cdcab38b2490e72d2c4988b8c90df164c36d959e90db1cec564428f84e60b34147486ba3ce039a434c2cd04e62392427d1e91a2902ee427883d1afa02e443491f110ca1cec0fb8bd101762e32434c86503ee1cec42e8bd1193e32bc1e288318b76123c41848658e762cda42fc74b0e76331a42ec0a701522f0242cd47b10af4e3c073477f8efe51ea42ad2f721d248c2427c8150d3220f639d8c6a89af359485784d70d0920be2cd9056810317ec040481981061b7240bcc3d0df6553c0d744818902310240ac81519861cec66048158e9a20463a28cc8901f04cc3144809854e3d2a3fdc931298e2e9a3f0c6ed160119a61ea897503da04f42fd45318bea217a153c78b0f1a1d5c3e482a68597199c1654503887e43b4056868f241513eea6492a8898b167c250934089031bec334447f8c3a1032228c68d078a50a221cc0ff069e48721fad3e72a0d0fce039956100e2007a1b8c08f0126007a19dc3d50bf607a20b1c33b02c60dc44c543f185b64a721b8c1630e76261219dc74502c626643a6898a82c7058c1b8897f07e20cec1b884810872140c1f988ad120a0ebc4b380a9251633f448a813526c222021f8c3710a060fc4296894a86770cec1f8c37110e90cee1b883f10b6e0fd4228833b026a220219dc43906e20fc41fa85b708a204e448a83cb025e140c2ca81b706b64d841bc8999102a0cea228c5030b2a06dc496872913310fd6297850287e3140c1fa88bf0a5e0fc21fac50306e214b446783f186e2120421c850307e63714b1180a3025e33f44b343718872140c1f883f50e5620242da8371036e165427d880108a211fc296881711221314261812f0de203f408286d32c4622e48b188b688ff16d43958857101a10e428188bf2c4604bc40b88cd0a6224241ba886e88a320242da872b0a060dc42ca81b710ae1e2c27d877d087207641e4880f08a2507c437932303922424a0a88f088a30dc440485030b2a06dc296885886e320242da850308fe0dc444b889f0a5a206444b843907e6221441e8dc51022028c3af88e886e311442cf847f101216d424084390a060fc41fa8699262203f41b888bf0a5a1fec262885d178a201a1b8c43908a2167c98880fd08fe2024240850307e20fd40dc84fb10021314295852d1bc60dc2228c47f101216d424084390a061f84228893f113a14b42d086990ff6230445d887288a311fc40485b50872140c1f883f5105e06e422887eb0fde202c402883d0b421a6498888bf01fa14b4262483d8872140c1fa8897110a14b442a962288a3120421c83f107e6114422986670106495c44594fd110920be23f8809090210e41f883f309f61fac22884530cbe199c041925711160eb49bf8cca8fc310e41f883f312aa229c92b86990106232c22981b909f61faa23fc5030b2616444aa84390a06))) (q (q (ReplayFast.packedGroup 6 0x1e0c3b687f1104a2e6c2c585610b5a11543338cb6978300a459e4403868a100a5b1c8c31782111a407c9a5041a228c2e2880f01ad2d5e34a9526901f1264014858b16ae235c3a2880f16b92d5e59e83ed06b21d145b14b3d8e8a2d5a56ecadd0cce2cf2135c24104d529760448a5c978309f41604bbf84824b246944025860a009230dc66114ad0d4e1a99538865309d4456838d0c360c141944bad8e8a2d2a5d5c74d0e8a2f625d3c66527812e6e2a385ca91c31d1401488e116ad2e2e099834b125d022e6d9808b29612dbe2d685ca96c716c45ae8b4b2a9a4aa25aec74d18992d5e3a68b96969b1d3460a4b4b8e9a2b4a5a1c9cf0a0626ca563c273158e36ca521c08914852c964b589e6932f1d3465b467f932e19fc7be82ad1ee52b7e330866515bd2c8e50c840114612c0655e90ed14b12bbe1a793fe94b7021c0448a5a95c728ac4f590ed138929ce55c8a730d1e2b4253dcae30d122bba4cbd143221a0aac7d2478983fe1e2238ec71d26251b9e4cb8a7a82c305843734439874210e2444c3d111111fce1e987f28fb7183c3ed423782e208da573c02902c52b8613a8d28911b0f444464ac986be1a12167c429059d223e0ff888e820f07d4a5f402d805a041a171c3b105c52b1e1d294c4901f0f042a3880e951f04045f2445d874a06dc16f845c94f729ec5d982d7168529ee16982cd16dd27c65a18089175926663458c5c888b57fc5db427f888a09fa4cbc2d905a20b545a6422f845e188c4c2c03904d125ce12e86229203099c13688b7806e01d2012c2750049229e010897307192286319851e8eab37048ea474992021492314c6f32b1118267ec8d9d0535176e3168754805322749ef8028893f168c20484e885e73dfc0658e78805322749eb889d0c520eb424f867900520bcc35f40298c52127c33c86a1114202e444e83ad27a6112445383ed29e6332c2ed8d131336567414d81af2b420974128825f276a119c4d289971c0e3d547b48f631eb601b4014862d0c12493224fc8a10172227445385c5094e127c3a442f387da097c1794629913a0eb41f583cb079e0fb44538365116e228c4c289a50a8e18a24cbc74512391d462a389968c5316c42e587510f1218a4411813323fa2662314c7891f5e18a24a7c94f0a4927b63268216936f1d3465349a58e9a1d1452048b78e8a22da4cdd23b0c6e4c6a4cccba51b1e2eaa4cbc7451455264612e85db0531262e1e58758930b16342c58745194d24861d682f28ea324843c487508a7b287c39d8a208a631d1429e42f38bb60a6a124c2f31fd500961248531004a0e4a472c275075a23924bfc05d24e125e60108cd312e7197ca55453185d2092c298496f8db22cba4b5c68913c1259e307955892c703247d349598bca49124aacf892236032474349518452346a4a7c4b10df1251e11383fb244925162558947128a01d24a5cca7116a30524a3c039006a13a24a2c05700b64f72477c26d11de09924a1c0c91eb525067b490770192395a49ed30f131a24f249fc3050b09239692988e5053524b6053892c923b24fc053891c927f2cb40558aee927b55f40ac493ba09e147a49ac1751c4124ce02f805504d91b9e3738e211c8e06147274931a6ca42d4260908e925b02a45e34929814224964c694e2924316342c58a1e923f1b1410f869e923302ac59147b9814e02ac4de47898b621e24235475193d61cfc4f447498d3642b43dc8f5f10c61d443a4891917b1186e14f861b053119d63ac8674923302ac0538918923b02a45e449198d162cb248ac43508523a4a481c91512062c2a48ac0a901562b82118c27507620a6c118958692270ec469049118956147c032931692130b445e449078c661492482c2d114e5240e0538bae91ff0e0c8ff48f1828a170c53d930091df185432748e785a22f2a24fc4930936127c63d48e5807a4b321cec39d07362b4a46fc03925452376845909d085a392a46cc1bf2a41235602e926e919f0ed48f248cd814e02a45df48cb85a20b644f348c38cae230603f8446905b230c41688c0918720b446148c9844e47ca462cbc701522bb2461c351069a27b2460c9f9069e2f6a45fd2f917d21b545f247ad876a06ec1c987ad04ea1a7a33dc56b239d19d633d8675042d01be37a86f300dd160e8d0890f22f10ef61de83c721f902360468582916f124c45b45838122160a199c275066522f698c9389249122ee25886d091730054259939c86670ed4199483d811a20f229ec53d0a8e28c245bc499192d22ce22385f30bd61be2456c275053122ae0a493e2915317d4a7f48a7914207fc451c7450e9a2d02450d4fd1139227e030801e913b171406b4897a7464c5a194c3290eb217c41604893848a09a2448cf431e9605a4705488b801e000c094488984820d74ac4434184960d0241ec091003d100e081819082c7100c9eb81628807100c0b193d71079221663586ed183522061e8941290ff331c3768c3e90f70b7c1a395ca8eff1dfc5c642a5827a04241524879931a4b1a436cd5903420fb2432c3ad2ae920f63a7883c90bf074ca27881586ee52b2229c40108a50fce32683f328ed044e1da81128fef0d94a9547e186e249623bfc6ed16c51b8e5478ac88cb34864995946689032f443768d48838f1f8459b4163902a1fdc0e38163199212043a38c68890328cc2408cc50efe) (ReplayFast.packedGroup 6 0x124c5b742a7837204cc15381dd05560aa4a0d47f183e620ba3f7c3c527c916e63c285b88f9b0de499a47ab86f203ea3c2c785122a279a3c2c423085e10c474b473d9f9e3ee40bb8e208b733a54755453d80861042281c06502b502ce7f080b31f7605dc71144fd826616f449744fb8006048a150d5e7054113261c1838906ba0cda1cfc3c90dd6249a08cc39f04e60462263c6eb11c51176476927e821b0b9c08693e885070e7c3df82830ead114e2de850286d70f1ca1d428d902e0dac37d828d188d0dae37d94f1035d0b1e95484fb2c421e2c38282c6863b04cc1a58784858f1efc21c428586d64fd213bc3d1177d07c61ab88c9044e244c085c2c704ee042a0f2c4fd199a07920e6c8f128c5046634788f68217042c08c801e818347f418e40bb895214bc263408b811607c44f7853d01821a64a7e809d01764e9ca3584530e761cac4db8a29135e28044eb8a2f0b320f0c4d093bb0756049c4fa8105039a117476e8783050a528a229c69929fa4e9c4ec8a0d145629043e383ab277627aa102c73d1481030629e80c10fe21cec43440c181764e9c2df92571afa48ac041852b283e030439d8a29145e16e44f440c1a76603f492b8083145628c459180c10fde201426486d5148102ee29e83d9040a02ec2298dc529fa028c39d8a2b13b2286421f88e925c64f62229c7ab0fe21cec102c7cd0b3a20242e08dc52c461754051812f02c628a450b852b040a114c520480990d21eae404873b0f551ee63dc89e1015226d23d5c8090d3235f44548ccb07961eaa454c8091afa26844eb48098f9a35f434c80b91b9e058c5e8891d145627ac4fb81b9078a290439487c70746276466583ed07960d0c0ae8a0302720b7c40481e48f9b1f3429e47cf9c1e033473947cd8f9a1cec45487f129fa1f3c4db83d90176267c0db88b51446278c3e389d0916b165c39484a9145610fc24785b322ea199c4ec48a987b202ec39d86991afa2f44515891d13d628c40dc85b7087e1f1c254897b13b21e2c66581e50796280a3e6c8a91482058c51789af10d2588c09781b70b2212a42da872b1696502440687cd087e28a2454cd7d0d32058c5208a2f145227a469f89c290d3270c0fa89ae90c3252c3d48a3e90631d0c51b47f1936207d44e247cfaa7a28323d8c72b0dd612a43e787388f5728a451989c313d211bc50047a98e7628f239ec74b147d16e606092e32acd114ea2e88fc87df1bb44fd43298b665132060c591087e122c229408b83e227bc04593df01810c9e4538275079a0eb4194898b10f2189419386951151030629e94fd018216e45e7873b07dd16e6a7e89c507de26c40ec88eb0efa47f457143ef945216ec4d789e924321e2c3b688b5258a27d407e873c81831a6466583b701822f3c15b85bd087e123c6c780a924ed030634c8bd1123a20c4515408b8a7a022c5e589d8811727bc0f883ef011635f44db809d01821ea45b08bcf1b8a028c39d83ed1b661e0c3f883a50b3228a42dc8971279a1a1c32f886104be1afa3d4c08b1afa0f245b083a5020e0ade39d8a28818327bc0f8808b1afa2bea045c08b139a277c13982cd0182269c51087a90f620adc50d47a98eda4bf450f40c18d32286c4dd80c11441022e04589a917961ea4aaf8b61036e36cc3c187ab139e1cac1e388691386535456347a98b7a07644e385bd0f52273e39d89e88f5348643c5876d0f5236cc43489ae9353022c34c89a9136626d43e989bc93531a6404585bd1352271e4e389cf091e2d0a4d4c73b134327a43e98a2881172f6c0ec808b24ae28ac48e808324be27644f5848f0b760edc16694f4933f267c4d089a9135d2f6e5e8808b93b227ac4d88a41074a199c0454bd18d322712045c273059a022a5e7c73b13852f2e39d89d696c31cec4d74ac7935e27d44f489d7158e28025a5c6eb146528364ec8a4113ee26c4a068a3093df27bc5064afd86f609eca404afb948226c45158db3274a4f6250ed5b52c3927764ee8418940b579c86486c693df1d3c4f749a98f8e26a24f7c747148110560d79229216a1c3c85e42a1882a0a824f3d187238210ac75649dd921a23b24b5c81112d627aa4d6cdcd1d21268e4d18a05020a27ba476c63926320b0a408c68d0d1628aa20dc2d3119627721f7c3ef102226b43e2841b0d0220443a589d50cce022447689c113ce16841d794791eca02a451349e7813a3bd44dbc089010e267a20dc41b102226b63a58a1c8837252c4d6869927be270451f89e708361e3c3af9567144d26b64a583ad135a4b6c4e049ad929620444d694eb0efa47f49ef89e721da289a4a5c74b102123b634c950e902329043a18a3c8f8b1f143a7874b1411194e1d186528f8b28f43a98a0a891b123482b474d826e04d457e45af8b1629f40818ab08b1703fc0808bf283f707ec24c4535810a2d8224cc745136d123607f951c88ab04dc09a8afa83f707ec2c584550b8a035c0b195a30b5614d410684990b96208c41287c50eda1d145a5894b23ea23b20fdc4550b5e228c3a68811179e14d40fd858b091a172c5e58822969b1d145a64bcf8e8a32da5e5d1fd2ae52f1609b8b0497830da4687430f87120dec18748ed9a1e53ac1b4836b11da31324a5d4eb12952e6e3778b06901f04dc09a86eb160d11563a289b70932269444e820d101e2f043a280292b4626542c58b4b1b66)) (q (ReplayFast.packedGroup 6 0x1d1c177868509e61bec6268cbf069a1bbc29786d923b6069c8bb449f83460ef4168810d06ea1a6c3a384f30df631344028914877b068c086869906ea26a41de8c750b6a317c055868f0e7221443d9875f12f651b45b891f118ad068e01494cb005204343fb8c6c821b131c3a7810d075e4d8405c8dbd098e0bbc27986850df6068c24f8b3112321b5c3758fb6834704346de8789098e127c46682ef0d0a02e49d983ed03461b5c7b488c527d5127e086878901724ecc1f681a3034e14bc6a543718e762472086c4c7021a1cec58a410d8f12215c26382ef114623f405c8903021a1f1c49941d3859a2da2086c54f0b42045c2508d790ae6127c97f863b021a1b844d485ed0cea10747cf410da89e074c08b810d06e2051c0d680590f9923f626388fd12671cec5db48fd90ae1e2426388a305de22fc34280a70f8e128405c8f691f4e507c24888f38e7631823e3c73b18b22dcc3e38c609147131c93688a30e76319a462c0df1c35228e26387890e7616de2c984a90b420ed48f280fd23e216dc0dc8c590a5e252c21f8c608f13035c0148dbd05de1a14ac584f32856228c37d828d10ea1e22451c4f30df621d48ac489d805202a40538bc28f13033406c80df1f6e3d043c48ec690eb00a4aa8485790ae131c44e873b17ad215e2638857113a4e7a42bc85710ea131a44ec74b098d21d66de874b10ea1cec65e4875814e0ebc0f2936112a5215e263883f8e961cec639478980aa4b72263c4c70f1220963a38bd88f13131c1cb834d0e8e2d041f1c2d1077207f41f193c88d1704e43788f508ceb23cc0d744c7a7ae131a27bc68b0d1e32ca263c67509ee47c45898bb516e2029c1668273098e317a27bc67516262ed462b84f724da2dc43e98c5e8e7f0b34371c27311c513de62b8c650b2213dc62f46898e862c4233acc75075e36f49b08b4117b232fc2e28c4c8b9731142e2c0a703c916c60148cb08b1f00a4503424b91fa163a012c27507a21d642f8827507a21d64924824b004a17d414d458f97661a245d74589820603fc5624547a1da32da299c0f50251126e16c82d513a9083622a816283ff09d41d69253071a19d20fdc8c50156029c5954029913a07ec4b8820d03fe00a41b0c36107d908365a681fb913a07ec10685ca86b7558c4998900855302a442b933283f7171406b81fb1afa0aa444e93df03f50aa62e280d709360d6c5d689a5131614cc3b688250b1e151c154435b975a058c6dc81fb167a228c4c5858f28b21df48fe85b101524ccc0ef8589025e4d841ad887489372eb42c78b3d28b21db4412849b286107ee0fd889c88d7253c37141fb88d607ec2e5d3d7134911ae2e5846b1755172e8f8878888d71e241d793d32b462cf44518589059a06e41e2846b05be1e2c6ab95a48b575804a7145338b1e51648b6873e893716ac24d85330b951e265d68bab0f12228c5d694fd167a20fc4c547898b1e11ac3c5876d28b22cf4573858f286214cc3c4491992322b924dbc0a901d24e3c0ef47ab80ae056a29ac5350f5526be1bc96108e7f276439f89d6935b268c4d38a8e93531bac3778c2083d34a049c8806103d105060a081ea934f03fc0818a9a92971ca436d91d89007252c4018aea91d723f447543bd877a2edc1df8c2085c70d5c171473d82e61cf2150d2f70541106e350841a925716ec495444596a211124d0c5b5287d1e162958784933f07dcab945318a62320209fc3bb027d07ee0b281fa89af358c26b48b9837e22e24ccc34705be566c9994803929629ea3d5ca5d1511169e2d3951b05163c022d3d0f11bb6452a2b2c6170dc113b60548c5e86771fb4401856484d702a464b402f86ba09aa000c02f0422000420f413f87920f145db410d827e0432152d2ef292a13b209ec6d923a102062d382a5027a02040a042a587aa0cec0f68109054a15cc3d5499786ba512a4a7c6eb0dde2a5249ac6eb173524be468865c91c31b54546488f8daa2a6a411ca432bb62b6a40dc05d2a5914d6043853487df0fbc51a481987920f0450147519b5256b2339d605135a37346d845f784ea232433985f685e757441798fa08e8b00dcaf1465982d624d22e4c22d29a109f613e82c48b8f0d54ab1458d8dd622a2014c2ef005254f444e4499a6322402249c94f0a4100a601489a4822b52d471d4029913a0eac3f280291756206c45184f302ba04d405c80a71e9100a60b180291756206c47088a2805325c40ff849312e22eac24c8029022a16c45d686591679124e24989708b131d145ae449383fe2eac24980290b1a208c2c785c70b122cf22c6c0290b922cf43a8883f0b13223c40c8bac892700a429888230b1a16244978b89092632fa411c5b1243247f441182a913171d144cb497b859a4bd24b8c81b1145252e4a5868f0d1a2cfa4a5c94b1659124e1e3868f0925252e3458b288f13126c3c4492f8b1a162465449278bda555a48ac6ef22ad244ea3f8e4491ef021c0428b52903723dc5a647b58daa29fa3b1d63304d916b6787961c89270b3413985ad0156124c97a87630f6a156c40d82a88d8349cc36048fd8d1e2662442c6eb110923dea6a889c916b09cc16688b491e31bbc61b48eb8d1a3182474c6ef189922d637888e289031bec0d78d490dde1202454c77f0dde2d9a40bcc9f0dde30b2404c62f0d3d201665b868d19a10aae01992f08553) (q (ReplayFast.packedGroup 6 0x1d1ca22414d804a0a741149585052617c41748ae1048219dc12f814c8cef009414e82292b0a0a4c2f882e915c2090433b814d829a4b9a33bc025053a08a41e8838d04ea561414985f10eb20eb46b5885105d21eb49128ae1048200a41ae808b04ba035c36393891fb205343e686c90d9a1bcc3f98da902461a9c27785510ced1a9e2e7859d0cef19cc393873c829b053491342938cee5652012cae100f20a4c0dd83b50d4e23f418c80248d4f0a4c46b849e87fb1a9c2eb429385260ff4443c3ad093d0a4e014958507fa0a4c1d883ad06f22b8403c8241259a4de443c803f007609a469186bb01164e24499891512961cec5f5888718a1252e5f48887189d245648a8aa092672464014808b0e8e0a1407f8d55288924663a3874f15a5245639d8aa287fb2b8403c827507fa57e447ec65f0cee008401243fdab0a2b84120827500f22634abf92cd26f20ff411493690c1e09a247cc2752b2648b2468d0110ea23d82462c1f703ea282c08b8aa0914717c446882c49113150c5c5485f8052005c636400b8b82490c8b7800a90af103c97b80391bf12146396872f042d042e11383b1244a042c9ae483f86ee4dfa41cc05b24c520a69eb80d68e3f00a459d81f515991816302871e904b4b749da48159192517c91240db81b60a241458efc8fef168495747d180c24d323e3c7531729046634288390e0e507c9d191b50f8e033408c47c7a29e10a489647b3917e07f43c4c78915e61b5457b47898dae25ba38fce811f06031c4a047078e0e1c7a3aac5a1021a4f6c0b1471f8eaa37048b8871323c11c1e36987071b82475c38f91728f0b01ec04d473988ce4bda2dcc5b90f0a1ce44f3842723211ce621991848cdf255406880e31c1919a68a790b501ca471a31dd0af1cae038c83b460581be033470d45cba7ae045a067cf772236033c83345b7a6ee085a08bc10d02c6035c2a685bf2455043608b810d2a6e045ca1e80d6822f04346be81168a5f30443a18c14822f045c14281170a5d0a163a782848a5f0d845f444e998ae319462784e9080245ea276c5c10cd113a6627852d18c9045e0868117075e50ba202c71523ad0f1e4a9834d8e96313208cc685117e3e74851913b234e036406f84a11e5e1c747534117878e168408b83c709e60d3437d810d0d0a0464040840510aa13a439d86eb0e8e22fc8b28c1e89d313cc37d81e50e9e1b5c4d491651841079663a8cbf1926329c200907a8233046439d874709d904660f2874f189a04645a041e5962a30846338c610152079224fc5cb0e9e20fa1a6c3c7021a127c1a6873b0e961b5c3a7810d078e0dd43428c67162a31cc2db8375162a318405484f313ba314424890a32276469c7ce80d9094256d437f8f2e869b0f1c2d0834d022f045c2a7944f0bb217542b984e910524bfa1a6c10d078e16840dd8685069a1d1c45f83751626317c0548c650a5e12a437584f32ac20d744ee8c4f092223e48df91b1234e181421e94270b9a16121a6c37518ea0d345a045cb8b961d0c3a38c708b9731d43a98cd0869b0d3434281fd0e8e32fc36c835d210d171636786950ded13b660f8b13068e0b7c27693f6893f168408b854f0baa15cc27492ff0c3a4bb444486e087c71d1c59f43c7821a0ee66be80d6872f0904ab2421b8052333a08cc1fd259504360868119287a086c5cf873b1739086e08c810d04360ee46de8699287a50ac39d83968773043408c821b285636f434c943d15ee2f842e28c04872f2be460385c517c5086e10d874f04360464086943d06c31cec5f5421b823250f4086821b050b1d1c60a421ba87a2fa208cc119034700a45e9413d8052557208cc029021a04640d184f32a0621d406b83cf246a00a460785b517fa02ac09e41a38052519490780a30ad216a490a8c0f17fa1bac1e3813d8d1e1ce442887b30ebe25ecab38bf516b104660868285023236f41b080290436300a08cc11903461d3c09e4119805204642e58b38850b50ac06b41a380520e5c08cc029023236f465c41198346044c0148bdf15ea2f9c08c86ef050a0f8a1cbc66f00524f2a10dc02917be171457a41a3805231b209ec029161e171460e41198052571a089c0290cdd043608981190346043434c83bd022e2f343a38bb08227044c09e86db097204640d185a1021a1a641ba85c105de13cc3428481077a4a3400b819b034e4c0c0f6837728f21284373839707be447a089c4b90346043434c83750b8204f41778113043505065c386630cc22df208cc3b909e604340d183750d32050417786fb1352127c1de81170d0a22fc6338c1916da316c6f48118893f04340d183750d3213cc09e89a90df605042d085c105de12e436d8685077a456424f86e6898f4c0c0f6837728f1127e946819b260607b41bb8017094251e21dec5a10b8248c440a91e48283043409e81a30d320dd42e082ef043649b4089c113001a0504030874f09e61bec34288bf135246fa1dcc74f0279068e08687f701ad04f608681a30d3204f44128bb4872f2edc3a18bb2827b04340d183750b820ef424f8397094235e42a7874705de1a1427986fb189a32dc6498cbf0dde124409e4397877a1d1c08681a3077a131c1dc839706ea13cc37d85c1172e313465386ef04e60b7c65b85b3087e217c1778685197e12a436c85911bd237ac3e844c78b420dd41da926d23ca) (ReplayFast.packedGroup 6 0x1adc4aa81b70b361b5c06b8439117623d66dc828c820f041c394c31b0d6d041e083836186360d82083c1070993255418dc73b036d041e4df89c30226163c0db872907521cec09e80d705be1b5c2d893f9020e1e2c18d876d0f7e1d5c97e941104e20a9410e84c8913b04bc4c3486f839248f443747598b4248c48f294e300aa07ba374cacd0451149e2a681ac87fb1ba443a81450b860684292438d913a262c05583fc836f035c0db93d70fe50a0e41f82be8437170c6d541b781ae23d41c694fd15d2044c4b7821b078629943ac88f9068a0b7cad1897b01fe06dc1e78165051a1bb42e181ed146a04bc141852695d30594ad18a668873494421c48f5843625bc0fb811311ea23e23e5c3c103721f2c138952e95cf01fc8754a3581fe02147e293731dcd243e1c495168b631cec2d848ed91da1072407c80f25a523ae4758a35121e3a82474c6eb11d1219e13793fd04c91dfe2c6877e81b7169c433818b01b52b9693e927e8e9b04d409b8afe8e7b1cf43a68c2a95c71d0c3a58b4095bf1b645614add82de38b256dc12721d64ea256cc5e51e212b3636b86d919752b2e3808fd2958f1cec45d4ac58e762cc206dc0db219526561408994954b0a04534808515492ad655a8ad8957f18ac9ad4ab78a8632124d6cc570e7631624d3c9ad134e29e255ac47d0086480a516c22901fe28b2559cf29235a113c8bd4aa786be0c2a548cfc501c63f32547c67727d92a2616982d917612a06a71938694ff082c45f49ed8c9627b253dd3670ba929be1a5853494d70274093808b105a0d9c7ed8f0914d216ba07bc54b0a3a03dc9ee491982022462534c0870112286a533c97b04021fca532c72b0e52086a4b8c9710402234a531c6b7040222ea52ecc55010e2a6a52dc3551b3d28d6475890f085e3a8a487c433086246aa475ce9f233e10d48d0424b91d6092c63947bba51e104a2c1c7bb22cd007651a8583121e0072521d0131486394a529cdd513c1290e0b48fd0947b142caeb473d8e9a04cc58d417382e61cf251dc18d20211cf639e8a3b02d2060c8084a3b9c9e05b47184a398e862a8a51ac58322fa109c75143e38ea60f8a475c24b11d62eda20ac32f0829248e2b6932e86530ca44914a33869e5722518c0ff03e65852517cca5194528b61148103158128a625584b3025122ce8fa8228910b22144d48c6a85671bac15945198a3222cc2c24a258e96329a511c74b196d28863a58743196d080e1cd82032c4d287e39d8bc683c316f41e4921703c1286e533873b14d1284e5068b930e762e52506c7430e962e5a4a6c1411711061652d808514dd06064a68e531dea02fc7b2417f87f206040bf8e308303060466e8fb8822b283408a818d030a387a506ce352056060c7de4995932a021455b4a0794c6198c55a49fd95be2b6c3318b1e93f72b7458e49f394ca2e9c55949e7826a04dc58149e389421b1a4f0ccdb1a6e337c0b48d4293bf0e2c182830a908f0d1416f86db108d275e7f1907302f639f20e7c0350066073a4eac1af1d0605bc81344c9875a52e21f9c70d035d050e16993f0815f0f4412081431a46558c26482e9015e504c1f985f093a7184c30c86c693a30de4a7249cf8dae24ca34cc699022d00a60148abe939b00a4a85408b8052022a146c0290519271e014958a938700a452949bf8052569a4ddc0292a0126ae01489be934b00a44e9498b80522ba24bdc029159525c60148a9092df00a462249558052311a4a7c0291459252e0148b58926700a44f949198052300a47cc029181923760148c0e91a700a44fe48bb805228ea443c02913551fce0148a388f5b00a4509477580522d923acc029171d1bce0148b828d6f00a456646a780522a02314c029186513a60148a2487fb00a4593438d80522ce21b0c02916750c6e0148ca0854b00a45c8429580523232149c3a5063508a6609873b182107960fa9458829b1d2c4a9412d94d6559c54441199542021c62b4025804a561408c888711f10466012838d04ea4894ac28ae104820f446b582930be2214417487590f5a0eb408c86b9052a1adc133835d029a0794096946b0bb217041fe41e584ce0d741348d8d03ca246448a420f841e2a942488aae841f125c2478aa683cb00a404583950d0e028c10781e5050a0d82107c0ff00ea00d476d8fc501ba3f320f2cbff182a234c5fc414d87a200941c682752b0a0a4c2f8875902320a5435b8ae10482099c1ae82691b1a56d403a411980522b840a680af2b0a0f446b58025052621442f882e90f5a0e3413a8759075a04641ae9225002a0a7411481230116097400687f3118609049c48fd903ca19cc46e820f054a1b2436686f324261542152c2e90f9a0a940ad868511750796ac283d11ad60a4c42885f105d21eb41c682750eb20d74912829d0452048c12e824103ca13a434285510de622ea274c4ad054a1b2437984ef0aa6173c72242a585d21f3491c938102b50796570958527120d741d6824101ae1b1c0f2832f02b612c43ba41e58f9a1cf435386c90d9a13bc393411995c256140128275244a0a4c2f883d105d20e343ac83ad053a05340068015015e1fcc12095890c524b9c13684211ba2056c0cf8fd9054a24cc24484a302c6046439d874709d104660f2874f117e0462499d585004a0a743f986c691fb29641038b148fe71aec1308e448cef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131410d80b107aa00640839289263222f44ee83150102568c6dc953d0bc2249c01482690b4612ac11a8045008213ba040c10713ba0f54040945b0639041e06b8019036e02041ea953d020e0ff447a8db9130644f406f8ea8820f568c01485a304121bec0834209ab4600a42e183c503da0b7410482aa832b415c07f81948033020410d80b107aa100400c86fb12b2170cadb807509e20c7401c95a306be00a497783a0880302c41ea89dd062a2b942e1838906f656dc12e84f112fa0c74ad18aa7124e00a41d0c4ab28450c760898366803306dc04083d501ae568c00c82ab05bb1adc53186ed12e10aae0d7873b14c5041e0b18875074100660d483fd00324ee40b1408184360f5418e82dd0102516c26280d7020e23d437d8875227a037c06c8ea905563cc21a3c0e1035d0b7616e84c501ae568ca9c86b712e20d1c1a58932878b12ac2e185590a3e56ac27540298a6215543428127138e00a4801431d843602c41ea89dd28b60f1216ec40105ba0c744ee8db901ad0c7618e911922ba039483e42dd85ba0c7410d80b129c60f1488c915d01ba3c721e2d28909310b7618e821b016210041e282dd27124a2436243c5878a438c06b4401863a170491143c59c8a2f54ad180d6863b12841f680d684370f5492180d70436277418e8dc511ea21d437d8f9f019a44f218ec21b063a37140b189dd10ea1bec1d0c55327710c761ea924301ad0be64b692b285bb4574a2a915a852b23ac07b40af86ba02ba00ec01d01ed0a4e33980f68523100407b41ff8a02157c27f41c980fe227a0c8c54901ef2a3c457887327ae03dc0c880f7115e21cc10080f7283e4f5c045897b142d064610087ac81ef322c07b8191098a0a520c8c0f7079e06449eb88af10e6022c0e48c770b32415c8fb8bee839303dc0c888af10e63454a7e88a2838b03fc51940f788820c74a008191191622bc43985e7074220bc82b81c901fe0d3c2ae85991906071463b808305262ddc1d683c517720f3413a925319a60a6410e829105ba0be43de87c30f961dec32b894f03fe16fc93e80f6878b11040c888af10e6179c41790570b3231dc0e48c830aae156c1a780ff2802322c1e280a7243257243c78c870ebe152c2df928f1af21224647956918f9179e18e8bef0e762fc2220d3d714324f5ca10431d863a5004220873b27ae28644578873032211046c18c84888306449eb88af10e6285c64194fb02020da48fa8657111216ec63e431da3ea19dc22041918e4206444958c8a8323064444e85e7115e21cc3908b1919262fc464283a923ea0c7432b4721832222742f3877d23fa1cec5f78b1723ea1c8214ac9551231064664585e7113a1e043bc898b03224e9c14a844123ea1cec5f741918a56322cb11812f27ae22bc439855128d6144c32b81af06961bb40c881011909262e645877d0bce588c09785c1101617542ce898b052a11040b189a123ea2fb24c5cc8b0b8217542ce8dc5131629ec79f83151373573c202498b991651ac2e085d50b3a3124a9194fd115e228c04e8ef10e2e3bda44ecc8b27ae022c50b889d12f713143a58a14913b4f5c3be91fd1139253e64593d7115e21cc50b8c870a762bbc09781352c462c5a44ec9b9113a286233bd3a71915179e6458677274e179a44ecd8f141d179e4a785e68cef322c17793d7115e049c33b85e70d0a1b5c7e945e799160bbc9eb88af113a19dc09386850bce3f4a44ecc8b0b3a22bc43987810ef21df48fe93d7142e03fc1a7889d0b82588c69e85d4913b324c58b93d7142e322c04f889c92df021cab64955a85a4efa457c8af11ae2a3a4a7c73b052924ae9d38294915f2a3cad19401115e2a3c64595a3283e11042df8c490a9615342958657276603f41e0892b1926286464286d50b260d2c0998b8b0322157c9cd87769257195c1e088af151e322cad1941f088216fc624854d0a564ecc07e85bd17165082457c8af283e568c54748af951e568ca00894f075e322c1f583cb0cae0edc9d980fd0b4222bc14a8c7f27b64e9c2dd808b156e2e2a457c8af0e7631da457c8af087e11bc347892b281e058a4a7c3af27762eec39d8bb891bb19e44f14721a98e195a202c7210e2e1c0420247218e42478438591d48e431c2439091da915f1cec63e489da74e321a393c5070aa119de07e93b30e4d0a56457867710e6322446e8a190a76253c4aa8bf101fe0d3c14a8b19026a261c649429591ba28644aa8bf1069e19dc43980ff191214ec4a782952c4622746494955929e47d4220494f91ba286433b820110e52376457894f283e23724a7c2952b460f3c4398c931232332c2628b791b5e48d463c8c85281a2fc248cd42519212376a198440915f324c3a78c508cef32240868a19115e19dc22048afa83e082cad18c508cef19dc46b8c50910f29a453e4659883217b42f586588d4f29a4558808516f91966940800d001e22ba1fcc173011505c61fc817f02e21962082c5750ba900a60148887126604144a740298052246435348a3954a2982439caab0e762ab232bcc250e76309a13ec4470cae09f238fc4112c52103a220c6fb035e21cc37586ef184d08663db861d0432134c2208410872f0f441cb431b96ae228a070c31b01be03848a3431b9d06039475a41078b960eb49b094fd020e0c6c38f4107a9fa0eb49b081068d6f044c083831b11ba) (ReplayFast.packedGroup 6 0x39dc79f8e0b00a2193c30887171d01014613182591cd61aec73f87170e1601447408e830f421f7411c844901160d74ab7404f99ca338c319934b009e084438b870b1d0202947414211809e18cc108404fa696477c79f92fb0d7a37c47058e7f1cfa08843cf8050804f0964131842b08621c3c01386330e2e1c2c3de804f224644b48978d8b1b123cfc30886c90fb6587c9238f7922521aec303912b017e014478587a10f2e088c95a82ef05021b949e7927f0a92550a027c6332696184c2fe804f228e45146c880a504230c5406240a58d9211b401f86c30432146c9e8404fa6961a84027870f004e08448ef8f3f25f61af41818f151e323c6c7668f170ca246ec21080510c560ac476e8ee30f421e8c07888350996029434843039e7e184c2fe8633017e3e1468f8f832c3e0c0c10c47bda1ee43ec8ef8f3f1e0a02fc7b8470f8f7a434c3878e5b086a10c421590d50546433c86691df1e7e3bec05f8f6c8fdf09640bc470f8e1e433a3f3c5bf1a651c3e20e87bd21a618cc31e90d50e1e43623e5c5e108391ef63de90d50fce1f2c15184330fdd1f2e3fd90cd0f961f9c3de90d508ce3bec82980d30fdd1fee3f387bd21aa10b43f7ce5b219e06a43f747cb8fce1f2c72d81a90f7a435486787efa6d64d523e5c7bd21aa10b486790cd08e2435c3de90d50e061f2a3f3d0cf0ff620043de90d51cb610cc151842d219a1f9c23387ee8fcf1ef486a88011cb610b4866808b1d8a1f9a400d0cf26d643643de870921a91fee86e90188f7b1ef486747ef9df6034c82947e782d23f5a3f1c00308251ef64218e5b1e7e1ef47b647cb9b8e43623dec0c720a51ec63a38b80838b07cc0e245838b06457a3d7c91124fd0fbe96983ee8f5b391c840817720150dae13987ef28320daa1b8c37103f516ce56987fb172d13e650f8bc889872b14597448b8c72581a147c29101ee0a3c3f1443795360a44550888f0b2614ac25484c31002201c3f3880b09520a442958a99091616cc21b870909f11ea60fa848e8f4f1d1c59844bf897e24c22a2c09d0a891dfe84e909b0852422a39fd3db0cf715ac33d93a310e1123e04380a9091e039c3b3876923fa1db4390cbc127f110ee0fa843a8de3081c2af468b8abe07f45264677953607f452846738072198c207466f83ea07f444788c48cc7167449b46578cf64f6a082c56d0209191e5858207149d10ee1038b0c81ef10ec07b4437886e03da215c42b01ed10b621680f6885310a407b4497892e03da245c48b01ed14fe29f80f6893b127407b4427884e03da212c42501ed10c621880f68a7314e407b45378a6e03da296c52d01ed10d621a80f6886710cc07b442f885e03da321c5bb136d154e3258552863f49f418f400b823e002a085c3630215190613a8afc8437086c4d144f789ee201230cc3ab154d179ead1885e8b870594a52405180a22afa1dfc37f13bd0a9e1df82a681830efc06045b58b6a1ec22dcc07f16c5168e3a3874f194d16263a3874f17b115863a384fb8e9e32da243c00f09f5108e21180f68907121c2b084828aaf47c40454541a62e12ac49d40e990c603a4a7a87690b761db455c8d15196512362a080f6858f07cc07f83c1026612342ab82c6891b0d3c21c848d0e0a216a2b3ca9f03ea2c422afcb0903ea2a5a2aed1bf236240fc29284f502c51566045854f21910e4e13a83ad079a0e4a2a9c2450c5e0f9424f4491a07a46ac27a91b688f7241454f433b8b7e29ea036c06d01ed0a3e2c8833a8273022c147813909421ea43a1828e82730a3c3a18491051e154c18b95a308f627042b3816302ba1bc409c86fb209111ee248828f0aa60c5c04591f12b4616846be847b01721ee40b1815d1e9a1bc409c89bd13661cfc4da4491ab460ebc24893bb0f7112461478553011647c4ad185a1092227044de89b31afa11ec4da88b502c512461478553062e022cad185a101ee12445138d7d08f602e40b1815d0df61a2a147c28f1456114624880f6851f022c8f889d924ae568c4e28a410ab228fc331828f08d228ac0548d7d13d602e434d88111f650a3e04591f113b229042ac8a3f0cc6495c16b83a72b460a3ca9e914113ee1b5c9339144851f0b5c4e2808313d60a3c3d387af08a228aa2acc08b23e22764ad18d7d094202e43dc855913d5154e2a988d71405154e3a18553056f0adc5154553875e154c04591f12b4616846be847b0f72058c46b8a031392276c13982cd25a6238a2adc96901ed15661668f7c8aa74f4c4ff454988b634ca2a2c68110463bd44fe89fa89ff29a427f4185830a29a45a245318c82019c2df92628a03126c50440cf8cde033a27fc995170113ae9c486c487f323dc44341b585aa57c20bfc05729b24a1c0ad4179836a05840454115822a05e40bf41ad835a0fe224cc64701ed1106a34927e82db11045514115822a25840b681771c4911362dc80f688830404633417982d605e40ba8e2a880341d473f817b1fc90ff62c48a84878b113407b43a18c324ae218fc4e326a60afa15ac321063e0ad218ec3c1026628c216ec3d11a550aae29d8aee8517044c47c811302790a1e1ea927d15ca277418a94f6843705944d3420981fe04045aa41078daa1b5c60340b189e627748514081910a0b543bf4019803203da022c6950c96190a014c54500523bfc1448f2c80530a1c14590e68033)) (q (ReplayFast.packedGroup 6 0x272a2e2cfff01ca3f4a2b3c3d104ea53e22afc06d1d4115264798c5e85e30bc47ff447b98ca2a6c52e83a910d6343a234c06d1c990f7654d8291152d0e5e4e9954a861f29a468142e38522392216ccf3f0d760b0a14bc0cd01ca384a06ac0d501920b6421582971e7e3b3a16cc0d51daa3cfc794429781aa10ac790428d88523922141c8ad06ee4992119c233019208cc06a8ed084bf225413a8282846737dc0618e1083e33e647c584291f3506ae0d5842b086a3e2c9448f9083573e3c2168fab25123e62086cf2b02173ca42148f208177573c3834081821a058a00cd3d70032000406b854f0a9a045c04080df01ca02ec08581f103563abc05286a51d621f4474f40a58ace07f405241ab9c8a01e42368233003a138c03081ab052e09a2119c82b1d3d07c600c800101ae153c08b80810a9a02ec08580d901be07c41f085670d621aa43598d691c0249ec6fe41f18176006408b84a501be11a44868ea50d62181a085c43b01ca036406680df1bda384c39c8e0f05220f842af856708d21ac470b40bb8032045c21d80e501b2033406f80bb1bda384c39c84a11c1e0a4433b40bb822e243474f8df7094221e2040c10b0176035c08b854d0a9e00040f8823309421af435d831f010208c4342854904430964110404f80f6013a119c163276a20ac34c86fb035e15844d4422184be245a0f8c10b0176035c2a6854f000207c44ee831e842342a4216908c83e3066c86182691c9603540648eed1eba1ce423686c08217035c2a6854f00020d74085826d04de138c861819b8442392a0a3c0e312c5042e06b80010176042c2a786850032051c325835d017252244a08691117d051e326835d0a9a153c1cb82412ac2051c13290c3033608d400f958515c201fc01286bb00f2496a0cdc03d00e1042e325835d0a9a045c00c810b03e20e5c446824103364d24132830f110234a435d891283e307c4250809d017256ea0f8ce452a124ed2085c64d0c962144a4f82e3021607c412386bd104902ee00080bb06c60f7414686e7044e4aac11988668177000406b854f022e15340b180bb04220a361ae824128ee23bc318862f109502ee05d82d9051902ee114847b0176239c631428d85a62a245cc80bb05190f7606b854d04210cfe01f84672599026639d8b1280ef4a4c00e4071ab6a56ea029c033006e2742000c0d700e601c40d4819f034a153c2a681170b8a1b0c2e785cd0c8e1a2c1ee89790002030c7ae936b08865712000c33f04b6110c13090611f96403483e8eed20aa014c078809900ee000219fc33f2a8e3ba219fc0992afe01ec19f81af0c56138caeb893f017918ae386907c867f0cfca138d610b090f762e286c30c8e15340d4819f00322a74250907d1eba0f7431589028d1701c42e286c30c8e17342e781170a9e01cc3458a9d21163d7423380c31dd91a2e4bc867d1aba3d6c0618eeb013255fc03d8585147a422a323c1170a9e06a40d28019153a191a33bc6f10d1510ee21d86768c8f03640668f451f0e0f843238ed10e723e2a323c6e508760a4426086f11f3a1c3439186468dcb2a6c14884c10e1a1c8c2af8f9d0c8f3e7c7cd84a10c624832306c64703fa1832361c5c50a9a01c494086c3019a03947cb46c38b8a15340389281213203447ae469988a24262348c3dd20f918aeab182108c1b07d454c45c58b8a127a303c3e10acd171600c819f035201c4039854f0a9a045c05c9281016a4b1c13d83970b8a020440a86850a91171637d80d904323cc22a4c6fb035e221438083dd210d0e5e1cb89970b8a35fa00cc01910521a641ba80af099615242a686270df64c0cb1180a300aa0c7c10c80d901ca537479a84a1250218322a4d3d70a92132c979860701b203342658549105217040578d7906ea1a6437d82190c1b3cc4adc8f9e8c0f1524414837500320c7a2a4c8290996051439f451b8a360b541688b488a372db41668bb08997152428d80af10520dd42e08699003215340d083cf0995152641485c1015e35e41ba8699003235642b581cd02c6132ca7e809d0a91146e41480af07da146c1ba86990032132a2a4c5370605146e2a6924e89971bec18f80df019a036410c8e05068e387403c84a11e1e026218fc6fb090206bc168888486070ac472780d51de10ac606f80d91bf507262ce84ab27ba07242c2428d953e0b4c53640afa7ae127a00cc0af0b1e006443280af093d08fe37482d9117d08460b186fb035e221416c80b18dde1bac6254019a7ae00641ea945b06ea0202057c0af07aa516c1ba821127ae058c04083d528b60dd437d81af037a17dc6d786850e0202c2040c6fb010206ba057cd81042202bc1464221a13a10b484542119052360406c80df07aa1a641ba84ed003209d4a7e831f0df6084410cc885040e11aa108c21100663aa200cc3750432006424f82190b3e17041ea886c84331a6404e85c107aa07b46c087d906ea036406f8163043208840ce83ed010108869408df684331a6404e84f306ea036406f86fb042338149798f30814b081c52a404f88b6111a014c0290862108c73940299cee10ac8914027804e098c12c804f00a239d43ed86310e1e10ac87c91372242181c8ef92fb005244e4315823f0e2e0c5cab7913a80a344c42188e74809f1c2c89e40278c6614fc0c8870f04c609640138e6b009e39cc21180310c1a) (ReplayFast.packedGroup 6 0x3a60d3808b09b215543e485a1024e0d7c358873118e232ec51782910f8100a6131849d0c2a184c308864d0e1e03a48919145005244fc73b91312612408400d8fdf034e21840b7906c803713040b4801a81d303a430a80270c261f6c79f904f0c9a1844307858f2296453c39896130b7e449411f90231efe41bc98185d503b6167c58f40e98c9a03a42f0927f06ca4cec001800f1b8e584c9848f3f04c6163ca44879107b64c0c1af87d90256078c44889d508021cdc48e43659e7e096495082c281d320043fe864d04c61f443f2849d0c1e4cec24f85cd06fa0e141c383b701060d941af83cf10c217342e78585094a03a456d90eb01ea222c3f040e9a76610044eb88030d4607dc074437d893e0d941af83eb10c20df41bf83af15b610044eb86a3045229cc07f94ad146e3f12400c2590c9a200424f8de72775200632692a08ffb193413187d10b9e1f94309860f294d1f962f1804f1cea41ac0698f0c8fb7009c89947918c9a127a2e9d331279d11f6759842b238d0a5e03693b5052e39da11fc44904b2098c24e86150c1e193425282a308fa0a04a7f88a71a4a1e5434e823f0fb6174c95087908ba7178c2f0961324fe16fc00684470a16174a3edc6130bc61784014913f22620ec6b09927f26be142a11fc64d093a098c23e8967089212942f085a10b3a263493f91310c9a112425286110c26098c2f08967131a49fc3528615093a0a8c1408d250f2a1a7412c860f0f224cec18c83b10c8e239411f47919d3e1e44a3e910488fb185422484a50546184c30786110bc21f6c2278449094a0a443f28f27013a11f4144913088fb1124252894d08fa020404587fb80da3a7a3f2c31524fe550c06247dba2823abc8d1831501923e8a3ecc36511164eca359c6b31d491f46326858e8f934114855816f1d5d1ec63d88b68893b1274326858f0c1e12243098497145e167c98e47c1a11a0f8489144d58a7a1354204c5e10812003493f47bd9c92109472847b9884e42423d1d043084e40ca3c8c42723491dc63a18c608e532b64202470ba79e4a4c9c892328d4b1a948d34707a392109c75f4701884a10b475746898d122c52373ca1b0cce2a5a372cadf15051b0e3608eb91d3210a475f46c18d82464c21a91988d8310b421591d28d6710ac8d646a985464b540188e928d4b46042138ea68cf7086c09388bf1fdd02c6058887e8813178c20484468ccb27cc50d8665140d05ee521867b02f6059c71f467b95ba3f02108c2111c9917260808103148d13de56180ff09c330140808a828413082450d4469a386468c270904486a7125c2d741518226167c1ab808b02ae082c2ce83530b9e10541aa84690cfa0f94130815106224d1c20d446986aa143c288805b09e201d43b8803706ee4d7220ac5a3092e11a21a9c1130b3e0d5c0458157041616741a990c9081a43a433e95ed0c3a10540b943538226167c1ab808b02ae082c2ce83530efe01b41468fb5083a0d54ae785c8851b39441468e4e86a7044c2cf83570116055c10584f700da0644727415786ae0d4c0ab946b23ea26720abd1f502ae044c2cf83570116167433d90c90322423c2e7908d092e26b233dc67b23ea055c089859f0b3a127c50286c5211a0f94834938901a23d6a33dc1570226167c1ab808b0b3a173c0c8908f20de4bdc33e830282af47d4089859f135a044c2ce83530b3e0f741ab808b052201b424b847b0146055c261848f18b5147e3a7851e8c4b1cec0b6460586aa54d20a8c357022616741a985690ad6096ca88835504c205442949347103d147e3a38cbe89ef0d5c089859d06a615a42b5867b1086054428f82fb2a224d1ca9a441ba6ba0ddc12d929886af044c2a6814b06ae19ec0d942fb8ad215ac17d43e5a1324274212908a86db4a244dc927e86a716841d987e501ad0bee968851e85571de415542b78a7207fa14dc9cd2abe1ca213cc605128109460458861043a131409c80c1056e09440b186eb04f221a43c88d8f13d21e343e4953d10a627d44c08a0084f31cec06042518182022c430821d098a2f3a10ecac70fe5081634780ab2a4a1ff42ad41e5879a09d41d683e50c4a094414c41e3818202e43dc88310d3603047b38b250e7613da0efc41b11962822060c9ef015b2904056955f140502b645d81391362166c0ef89eb145608144e280ad043a276413983a503ca07d416680c10ef9077e10e89d91456077c51f82050d6627120efc8bb027226c410e89d91456022c2cf84a12682271452085bb0b3607940fa80a90efa47f40f181df103204bc43b421d843a08144e2421d84f21a941d68275053608749298083117604e44d88a41075228ac2dd81f5015234543be878121c647f43e0834303c60db440c83530d520bec4fb4279945608144e285bb13d61a9404588bb14820eb409c89b103ea48643c5876d1a2a020c14f82790d821284b12880913c51b0634d8a3f13d628ac05681d912d602e41698f808d4b022c33c8a3f040a22ec09c89b1138a07d43508a2b0d6602a44ec93df0d491ace45d8139136207d424a80a9010a0b5c4278a40840b22ec04584c504091aa652083530dae27da352c0b90d3625ac7b34691811647c44ce468ba26a448421491328c8f0ddc99c45b78bea16da16ec35904820b72303c13d036d14064148a630e76299a1b0d5a306c1126e280849b05ae))) (q (q (ReplayFast.packedGroup 6 0x7ee0c782710942077404e93d7011604b405181f72b75077613884a127ae022c0c7812d030a4f7c053c0a9014e07dc0ec891d14e22ef45d294c7010e1e2c3b68d1503f5061609680a9014e13e40ee827109424f5c0c2808a83bb09c409680a9031e12840ec826b123a2af41798087054904b60c7827109424f5c045806d03ee0764244812d03ba2164073876723fa09cc14d82b505e70c9c87142b584e212849eb808b03ee01b40c7848903ba2164073876723fa09cc14d812d054b340c16e427387824e320eec12d031e09c425093d7011601b40fb808304e613fca3d878d0ef206141948534830b07dc429412d831e09c425093d7011601b40fb81d9091204b442c80e70ece1da48fe876d030a34542a38bd8830b2c0453a412d84e2077409691f50796063c25093d70116122466581f709fe29a40c283f90b7a51ec17982cd0f16286c5bf876d0fe1077613884a127ae022c03681f7078204cc0ee878d0ef20ca2096c18f04e212849eb808b00da07dc244829b10b204b45458087185104b60fb947b0f1e1d7c09681f728f61e3c3af806d091e2e8c347848285372a54616848f186d063e13884a127ae022c03681f703b212241d79257276635f41f683eb010603f405c8343076e0f2c14d8e0710b2063ca718133026a0d7c44593a718850a6e0fb81d9123a029c05495af174909ce1d681d9258248b435c81e484e320a4aaf82730226128c5328d1d037206dc4df836506e61e2c3b6829b056a09c4303865309910a6e68e8273137e0d941b9878b0eda01b40db8113094612241b586f312961dd415287f105520d14ad7829b010603f41d7949086e74fe4954862886d706dc1d389bf022629940dc836b0eae06dc09e82df09910dae1b281b70f7e044c1b5813d069e1b5c1b9436b80da26fc0db82731a3a12246a680a90b610d960db873b01590ad633c83ad27860a7ca4e829a84e7128c0ec81f703ea0a6c8f88829134a235c1b28273059a2792139c1f7094620a43f981f5053647c44d283a7015a0f2427480a914ca06e40ec88d306ca2794347827306d60ad4371436583ea35f414d42a785be0d1415341db80ae076a194c133032256c2180c67d12e50bde254852d06510bce03681f727e107ce2dd81f30266485c954428b999a07fa141c2c304a60a0a140c3ad13220fb211fc165050228d211bc2371d11075ea7181d6847350cc06b4225a24a2d6c89941d38b42170426341b5836a074a0f1c07309d9076e2ce807512da152c4a241a784b60b020b4c0130c9d04ae1a78a7881e30ddc9e340e99c96025e215908a8037006c8d840138c9a004c1f6849e8097067c018c3f726f900b60188238805307ec3a7890280373a9c21591808027183c1318029005a004c06480cd1ca5004e014802d019a00b4025801b0052096413186150026025c7208e431b4a1e7c2f085e51bba1b7c3168317250a06ba009c2630c2a184404b80131cca1c5c734401380521ac4016804b04b2098c30885ff1b4a0a243ca87990d3a20cc00985dd0cd6177c6ee87311cdd00b600d8f3f0052098c30a860f0c22193407480df1c2e382414486b129ae00b2074c01b1e7e098c703809780da012c215801b1e7e00a4131864d1a960064430404b8052098c30a86130c1e1844326809700363cfc014861301be250a00dc01b00521854309860f0c221934870918122fe0a2435887311726012c84540979cbe3a6c74c82890d621cc45c98e49009724841f08c708037012c00d80290c9a006403688608037012c21580290c2a439430782630d6636943cc88330512184400d91b08097098c30a8e610052183c75282890c223a9c3268e4b0d621cc4016c3e117262484638401b80261ac45d44013802619343cd40138c9a184c24e82630096004c00d86110d4a45e47fa84c101d2163a00dc04b0026185424e82a30052096413186130c1e18442ff9309003646247499103231a3fcc818828901e2176c0b4802d231e006425c850f0aa1006e02580130a56185424e82a30c1e18442f0809702564734234801b1ff904ae24e804b012e004c30a82630c261aa415180290c22220c3ce87df0bc217fc00c806d0192022c2248239062a3d1c2608146812f012c0098615093a098c15180290c1e18447578eb31c520a2417b84c1044a08fc145404b8c2a127413186130d520a8c01482590c1e184432685ff012e11f40258eaf1d56220c25d879d0fbe08e411f858e8097025c025842b2212470c44187950d3a51f48e2938905e5025e02591891d26440c44187950d3a51f48c5938901923e32025d1791d3e10ac8cf4013834e004c025809681d3185424e82a30052098c30986a90c1e468c441879d0fbe17fc11f8238812f022c131849d0ff5012e0098615093a098c30986a9054600a4307804b089217fc25c91a322f24954441404b8026098c24e87fb0c26183c23a81a70aaa4cf403d803b0052183c326804b012a049c1af83010632077a025c04b012d004e0d3802904c61274309860f0c22193498480130ada1364074933d0aa9004e98481a7093a098c30980290c1e19342f0801308ea0c54b09927f1b8e003c2c783db052e5514868804b8272126a009c1a726121934307849d0026022c025812a802753fc0098a1280971274131804b19dd03a60d3808b01d23acc823816f215d04ae2f185e10761) (ReplayFast.packedGroup 6 0xe2c00781a3077e0c340d284df2a21068e02883870aee53a40058305071e06a41f5849f094226340fd899d053229a4680411180a2002c182838f070e4d141df81a929c60fac14c849f094207ec5348d0a80170144005943d01f601440058dcf287a15bc0ea83910aee0e1c08881ed0e72025c24f84a100da07ec0ba8d5d19c20a44191871d098617dc4668d1882eb082c0fb818a82270fac24f411180a2002c6e7943d0ade07548f2803b0aa24df42888174812f0e1c1f5400b80a215bc8f283870afa1d5404b800b0222152c07d81130f56140c028875501f605d60368cec81f703ec028411380a2025c2a58163070e15bc8f2857d00161d540ea803b0226025425081752a520c8c03a806700b20e1c04a8ccb29fe1ae40c5858904160bb20c5c099162905d6028809700da0e1c2b791e50afa002c0ea8ce1041605d4aa18067199602e44818cd882eb014404b854b025301b49408cec822704d40fb8d44812f01442b781d523ca00ec3aa92cf11164d14028809701f704e44f740978d0a15dc1c381ed02261e2403681f719c102462c290eb0a65023e43e805080cf014403385cb0b420ccc1208243034622c404785bf012218fc2f9872d012e03ec2a588b9025103ee02880670486090435585cb0346023c048863f012e49bc258931910e1025e028872d0be616fc45883b50b42585c45c883c8123014404780670486090419985cb076a1aac2d0809123ca01442df926f04390246028808f0346019c12183330b960ed42a580fb0d0a518441e81292c2d023e028901b00a2019c0d1808f0d5609042e5815d1162022c121833327be0ed441e809102ea0d9c04b4175848601d2048c09101f709142fa92a504aa0c642f44091896a0bac368939901f5023e12086fa80cf172c2ab85cb00ce4f7c1b38175105a02440c5805104da0ed42d0855311de22c40db948500da1af41618e89245a0024047421d9452148a048c0510b9647c4045817500ce4f7c355882d06ce02440b1815d028f01b47238e3504161152048c0510b96019c9ef8367105a0ed42d081d5012247c404591e502ea1aac2a5888b0d0a01b40a387b31d1906de028940713ba07ec24b915c83474f7c24f417580a20ccc0ba85cb076a09d42d0961d00ea0b0c15f91e500a20e04007833300ce4f7c2e581290a96134426f83670df61b440d180130be24a820d1c267045617c424f418983ee04c20bac05103121aac1da85a103aa54a416181a323e2019c9ef85cb036e4a9412e8174836f0144acb88950bb1068e02d934c82eb20b40ba418980a2019c0c485cb0b7e062c01a8a290a424e8c291418b80a20ed49f7418980a2172c1da86ab0b422594a73417582c6057437d858282630f8c3444097811e05d404b408f82ea04c40c5808e827b406c02841318f5a05d464c41139aa235b206bc0d7224103a6074909a81af44cc2158e748127420c001931480a3035caaf809300a21ada049c50100a3044c06b95a307720e3405c8027034626ec0c481b71a3a04f434284b91b7a169410e8051262207dc04980fd09be13947ab8f5904ba098c12b95151ec23d6c7a98f631eaa04c416741b783120d8406b413d877220a410e80d7034606240db95a3071a02e453281f71eae3da409e8733054e13220c4c8d701ad061e137826906ce090412392de828f01b44ab4109886a44d2079c2410ec60d6a029c0530725025e11b8e3a812b2b8c9d0409383ee5382047ce3119fe1eb2033d1f10049009e0c38027010201b410e4051836e0d3c09e4027830e044c0288027030e568c04b8dbd00da26ac3f989330dae019c036808b0b4a01ac0dd808f018a025404989a528a213a422880a91a4e0a8c7be82891f463e5c230850a812f01440c3806b138e1a1413c408f828e3e0c065914480cf09c42534051875e4eecad180b8804f235c0c3802710520142031d3df01710146036808a804f061c03583af2b4647c492c934f0e6a023c084802711aa49bc031806529e603cc0338d4b00a251442728269012e037c3ed4067875e009c8f88109269e568ca79926f00c61cd40359440804f0fb41af8109075e1cd49a79259030e568c07e808f23e201ac02886d30d0a514416d81891a960a6c033806d04d21fcc49989ab11a613a401383a301be266214dd5ab0a49062602f80610e9209a2028ca2900d6062413c8da9016a0184094961908ce19a431d80df00a1062603689cf0fe504269a7810911561f820c3c06d0eaa04e20bac1750312061a0bac06b0f5a05d451d40f3a4b24d3c39a808f01e64b3c00f8149010109ae03681f71a9908e694f850c83f7168c4d6414b82964e9c11c414b829607ec11c854d0eaa4f6c32b852703660bec1ab86f52b9a49fa0fdc14b014e08e20eec32d296d072e0099246831f55542b286c6830b2124203412da83a588a085d5452689029e2a6873e8003027425180a303b202a430680a71a06000454c874715790006051800116d61d1c5c240018912028c035812d0b32128c0e5877d0f0647f43b580ed05aa23b4161945318c2305c12d953f298e4c8c097808b02c601cc00085bf27ba316c207829102163c8a096cc970e8e314a053ca6916f6021455740a384e212849eb808b031e04b405180a9030a029c0ee81fb2a7a09ac68184ff14d214d41fc85bd192a0c74557426ba76e0b0c1bd82572581)) (q (ReplayFast.packedGroup 6 0x12ac1124469854208740028003088e3424112428d851a11a42168435211d133e2bf857d099e2132112c585046e002e1bf800a80cb09d41128d9b1b32019489a422584ea0ffc1128ce519c639d4032d27f16b601941529331262d089613a84351b2a365c1129133054a4cc43d7454f85223f222a6c2b311e1152e37d8547026e1bbc8204547960a1cec583453f862e14fc39d8359160d14fe1ac8b048a6b274c208453394a6022a257c4af0aa114c600294468a5b080448a40738102086416780728a4f469c8c0842523690fc615a8ae707e1147671c8e37084a38f2281c8b9000a2102280d2eb03d913b60de82bf03da018448683d526c6142a25ec3f7256511a6234828c8347068c8939149085639ea25ac3f7035912a6100820b14d911a6859842b2121115672584352135108e2d3829d0f61107e152827512890c46211846885e3082c10086eb1545029e1f7820b110901ce37581fc80a30a9413c811700a201cc13c8411081e1f2c05341fd91fa07f40fa8aa2817713b48b040a59eb63d842148f6280a3014405293a30175045e0ea8236817709e405d819d08f902ee13c8117017508ee33b843b052212f208bc279054a12ac22a8197112d029613c80a5095611540cb8482814b029412e823b028a045a11dc279054a1402052c279014a067424e40a584f208ec292814527ae029211dc05102964b640f1811787da029602882790efe0a9408b84a9087645ec8d58499052219dc18380a480a3128c13c801304c2098c11d86a127ae1af435d81171086044419d805124ba065c0a28311083e0bc425e441fa11642848359055213e428c32887311b9108ee131801304f2193c0e586330476460c8ad871322f508ee009864f0c66072c199862f04f212d40a2819704b6098c130823b083e4f5c254c1170951107e0d7871320f908ee899910722be43947fb91af2366107c3cf823a897b1a1425487b323290bc621d87b31ff612f48d84217842e17c4497424984920bc2280c47509f315ac11b44eda2b610a48af44e59f56210c7cc4423884610bc2724423a342108c8be44e9918a2c4a272c469085245e21c5c61307151366a3a827e89a325bc3f587f523fa1e1c39044c9854a05a40e588a0898f185c92e44c589561152260ca6903f512ee35386d907f112d60b481cb120d0f7621d83dd05221bc2254c53f0875129e15284d2817710749d180ba88d345ec8cf84252355029e24184ab032e11a2028c0a700a1128e9f98050825b04b402841d383a601420f1c1e300a1076e0ed80508943149c028449d8e7e0142241d61b00a111f632b805088eb21c402844698cc60142230c67300a1115699f8050886f1f9c02841c983920142203ccf700a11006298805087d315640284139827201421f1c64900a105fe0bf805087b7496c02843c1a67a0142082c10500a10efe2bc805086770cec02843bd91ba01421dcc71f00a10046008805087632ad402843a795b601421c8c75900a10e36a03805087171eec028437d924601421bad3db00a10dce3fb805086d70ef4028436590aa01421b0d22b00a10d6e2628050802f005c02843578e3a0142199c51d00a10ca64ba8050864f4a34028431d9a06014218cd3b300a10c4eb118050861f58b4028430d9b8a0142183cd7900a10c166d7805085f74d0402842f5a9120142179d39300a10bb692b805085d7490c02842cf86ea014215fd30300a10ad69188050854f4a3c02841ef83de0142152c5bf00a10a862e680508537152c02842858a9e014213cc54d00a109d62ce805084e31704028424789420142122c5d700a108de2ea805084571744028421d8b9e01420f4c5a100a107562cf8050836f176402841a3834644942168e78834710d42148e728227044c0d18eb5084a3b020d1c42d084e472a094c5e10825044e8cd8e9d0866463a088d3a700a102f6028856f0aee002c2ea409784021992005c0970016044c094400b80a202f4005849f094207ec0f483050e5e0e3c396892513da0a645348d0d0e46341a05ec0510016044424f84a103f607a44f783050e5e0e3c396856f0afa27b40948257124a068c14c80bd09e206dc53480390aca340468884ef14fd04a624f81d519ea04a468241e980a2075400581110aee0e1c2b793db0a9e1a140f4849f094207ec0b1821d0352068467087b319f50876028854f0d0a08746708cfb19ce0f7c45f421d80a2153c3428577070e06940cf82f503da0a1445f8af1086e07d46b641e9870e48da0eac38703aa07a491b849e83d301440ea854f0ade4f6c089800b02220e3c1c384a107d600640f482a11b1610b46cd41e980a207ec2a786850aee0e1c04e8a691a02344445f87b307be06840f48da283ab0144036808b09422182089c387043a044a088c051060a0e2c088822b03aa12840949117046e022a0eac22b03aa04441c3849f07d248d41838861046f01b46828cf484570e1c10e91f7093d0876397872d13d90756182838707160c4c0ea861107d62144325849e83ab0e2c1828313022204a430c849e825301440058305071e1cb425081d505322634a7f85f52b9e153c2a581290115075602884a103aa06de02884a100160e1c1f586bf061e07ea088c051060a0e3c1c3838b036e4d1418983bf0352098ca7183eb0532127c25081d502224dc435f41d58e5e54ca0dbc00b060a) (ReplayFast.packedGroup 6 0x54a41ca83e10d8a54d4130930708350f76af683dc87bf09c46c381ed07020ddca54830b0bda098448f43dda13245748bc83df07b90fce26a845108650e5613c81630df60fcc4ad8395035d0fce13c86fb02c626a400c9146868f1c6438691d08227085438c8526802309e4123801102c613ec08980730dd61bbc1ad9433160e07d454a4113848e0fcc27d827900220a1408983470df650cc16781fd0c1a10ec2288747234e19bc36a8b12868f091c1a3411384f2167c08944fb84f2084427d81af0df650cc28ec6990ac113ee108827902c60e54a1984fa842309e42cf9613042113ee13c816308331bac27d43f3850a1a141b1824707da09e414295cf269210640ea816307e601cc2ab87b705f656d433a43f384f20a14ae7934908320fcc83e44fb8d3213ec63043958d3215320d0c27106260f3c1f681b7025e0fac1a181a10a560e5404582012c4d145e13a82fa89ef1cec5954433892e1cec64a43b18e762aea1d4c1e9071900460088080856b392c219909c842308441d887bc83830ea4a5041bf919e026c15a401f838206ec0df85332a8a007a077c25101dd13d66b38d5b085a357c9798cde8313091c0c480ee89e7096c50e82c289c3222c9a244dd93ce30fc0998b3289b709c434b44d3a072134c81744d588a2125c64b4249849245a201fc03f00860ad2221c05b0886138c480446783d2119a269c4252079129e0fb8201146e186c526446786320ebc44581d688bf1384177810309ed10d60368e4a8857117c21a8dd7085636da21ac435085a36d222fccf319e210a467444418e9623a2171c06d05c60a443e74437901e23a439890148863017c05a442f9ff2389c2198ff4882715f47fa44098a3a1e8c216843320610ee617084e3222253ba089d613279e044a1d8c21108661ee2190cdc703350c5613a81bb253a233c2c2803f0f0908f610582010dce2a8210ac21522b905be0b791308447422c2138e4a842b456c2129160830307a4122417b83aa09120b7d121084e39d209dc6850dd238ba07ac1f70402293a026c00b043a0a84762804309ba119c22b8977044a179402680f504f212da06fc24704f20a1439c85548047031c011909f01be44da094c275046d03be04582470f89034e10e82a10b0a066445285e50819032e2238224818f008c752404d808603d442095fa8047008c1ff804d0d86032c0638ebf1b8e1c2423c40c7a1ba10b485c8ddf043a0a8406380d31f623ce403084ed258d032e02680230e021c1a026d613054a18cc18a9289047a0604088804d046e0dd42828245019305a40268003001a089412384470cb64a7c4c688cf1192222a026c1e903aa2632015c49703f5008e064802b01de0134094816f2632444c11e813b0b3e43746e3904d08f20c8410a87a10f4a1e5c98280cb09e60a94282829b266e117c86190051e7243cc99380230bfe1784111927f05de222a065c13b047a16248e4890d01963ec209dd3192226075411e91d30862472422b813b08f205ec9c8816309ea41320bdc23d09e60a942c28517209a0c8410a87a5260a4cdc3829005237647720b7c129019200ac077823d2c264a240019325086e115c15341298056466431980c90ada00ac8cc8633062a3e4c02680cb2311032601580ef009a08f405f91990c660c547c980c9225102fe5ad82a5017e0ee4002800324fe1abc2f0840d09a60ec2077cddf1b76184c2fe404d80563a6475f86130c66013466b8410809b07543098cf9047a584c94482a50006104c14d843708ae08aa015c23d009a3a6467c802b1d7210bc75780ef1d8646ec716816f03aa115c09d931908f239b409484f3054a161428b88371c7d05be30e847f082200140018b5b0d5e129a09dc1d508ae174a094c163272213d471f40ef80561c6c75c402b81de14440158ec502f6163a015c0ef0536430c73386030a2238fc28784790a0a0a9467c823d08be37fc98c802b1cda08543d0879704460bbc3818ec326421102077c59d09b61684761404d82de01b402640bf89aa43a2026c433086a01348e180ef16b624342338fad017e3cda077c435086601348e18dd9047a0a9407782750956161422b84090822001400186ae81df284498c910f0e723cdc15284f31bb208f40ea84570b0a4cc428b847920960c8410a87a5260a4cdc05f90011f5a010c0948314809b10cc11e858f0b12167c2d184f30536143c28890c308f2411415192d526320134301910b064208543d087a50f2e4c14111933702760bbc7fe80ef0d59168e11e858f0b12167426d91cd0b43371c485459da502167420c459f84f20a1417a92810b3b17843f1458f81160a1413c895c8b1308741508457033208942828583a502106400795d482df10cc32286c1231205bc2c1808b048e21822c1c6450d82424c13c890d018e3e4a0b7d0dd206a424c0b78e988afb3fe42128ff08ac315842a445798af205940d7913d019a3e7cb0e803301b23cc2298c531291d15e60368ea88aef3aa421a91b68adb091c0b44559832246ca2abd1a91d52109c8c143e1aac63b24ab1861f067904260849132833309d415084cd044902ce06b904f016503e60cf850901f205fa0c6d319083a09a20c1c0d707c203a20bbc18d030605dc21a91611ff2066481e4109821239d2157ce15055e3aea2aac40d081e17942f18007096e11a22a9c2a504ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3c20cbc011048e022c0368197033a37b49b88ed0833b091c0ce4197848e065c0cecb21010e29620cbced91d9a0ab476593191da1061650d8a450fa6293208dc247023600441f6835f2abe022c1008547030a1cec5958aed14ae081423381111669061600883ed06be557c123808b14b2073c18c84671f6a17bc088854b02c504ae0088247011606440dd806d0172385466c82a11c0e07dc08d83ed05da0c64762853f02562c845a082e30297130c87584df0caa535a095c5470e761bb45958aed1c3a1a3c4cd8e18823700440ba808a81e302e4008824701160dc470380d58402296439d8a56817704d409b8546810302044d740298d0a080410580288103522ca4b86f680e70d44481402fa7c25282014c12b0cf500662cd81848023004400c8163023600bc1238029262a00148648305000602d48ef931f0a6e534a014d3d70a6e006408d802f2c261af4040824700e602ec1308029013a2acc2114029805e4f5c03980bb04c214dc08d86bd0c8a091c14e80f106ae0bac01484e4817714dc00c811b005e584c040824701ae132c05c8233005226340d58e1480e74f5c29b8019023600bcb0986bb0d7a0204123807301ae02ec110958522be1bec38691b28177027406a8ea080e714dcb09808103c6098412d82c32a62245c1ab83d10b4e108c37d858d14d23cc2017c0bb0032046c01793cf048e2d6c979828d27ae01cc29b91d7232e10b475e40bb8032058a017c01902c600bc00c877f27ae01cc29b814523561bec1ae8723017500be08d8247003200bc01c84110c3a1ca20a4c0cd0efd05168d99183085246da017c01902c6046c14985372356091c00c802f0e1215dc8d9402f9fb22b6437d853d005e0d7412781b0823700440db40df8be2085c31a82c2819711442b04019854a09e4183801880a30a9429087730a45006600c8111081a11fc864814b04f22564202401b92b2257c28c401980a2006c13c82930032032c0a4842106d9032e13c85cb08fa12840d9863d019649fa00dc4a3048e122400c82790b96006c24e8145032e06741f6884306764d1c0359535047612fc0fd8561098602a4247847b0e9e2b0a00dc2790946037c35e80230b9600641ba818301d20cec2b59347039a006c39893d70cde2c4a06fc2790b960064944904f094206cc065c3632b99006613c82750956139c0a582a50032150436494de803309e400c8077898a120c2f78292803309e4262811b04ea12ac273892702960a9420e927f0856113400681491222091c31092ef13264cc2008c0110196067c13c80df003201dc362401984f20a14150821d001600644bc86590789032e9eb827902c6032c039961302ca0fa4040828503721bec167835d03f906e600c913c834b0ad484c40cb833e0a1413c81a505ea167c94096130b0608442f5800d09ea0a8410e8247019500460cf801081bf067c14280df002228120d4c2232131069600c906a833f09e412492f3050a091c33e82a103520fb40b1819f010206940f681b903fb07f433b843b0c1a1cac21f85910522456c6d6871905ed06e6174827904924bcc14282470cfa06a41f681b90d7a41f4151870d098e06ba0dcc2471dda422c84f844f03f5069613c81a50df60f4416780b925e60d1a0d2c27904924bcc0d481a504a606e435e837707020a14a548565054506e6129837703720ba413c824925e60a14123821d054206a41f6819f05320f5491682fe85330e141f686bf05320afc1eb825b06790a6602a958f016e27b425b84d884a706e4174827904924bcc12381a907da067c040825305321afc41f825b067a0b2c2608f308597058c04080730dd6205c442846b11d216341658480853317cc2f28249048e1a0c12485ed16ea0ba413c92f30352069414282a3128e1a12129c5f30bda0e141c1837705d209e412492f3048e08741508309245a0a645ba82530546225446092ac86130f54174827904924bcc12381a907da0bfe0b1808105fe3cc4039862a85ff13fc37581af14d219da0dcc27904924bcc12381a907da058c0d28081050a1a1ca4286b905fe0c7427f83c107020ddc1db83dd05461a14a54959d07aa0e540dc830887bb1bec31b86f707a256721e0c249048e09e404082ff063a13fc35c8687054206a41f68163033e0a140f6839503720f2418486fb0c6e1bdc3678d7f2b390c2637581af08f219dc21d844b0b2216d217fc2490d72091ca4282e904f24bcc0d481a5050a0a74151868505fe0c24a5490072b390cde37d86370dee1b3c19b4395848e208c18e42e984f209249798285048e08741508081013a55fc9bc807b114e089425b86cb05d2521415142e985d209241238279033e0d5c15f92f30d7e096c161834780320dc47bd42e984920a8410e824704f2020404e88a726f201ec112957f050a12dc36585ed25e62dd4151c01922761c5489a424984f24bcc12481a907da0ba41518271048a075401542a384f20204151827902c610640d742e9849209e40d483ed01021bec167851d05471144306424984f206a41f681a5050a4bcc1ca86850782044c13082a304920d1c12d863104f21bec167819f03521bdc17485f31afe1a7c05c867f17322e743a08b9e868f0d1c8ae43c193a64ae21cac1a503520a141ca88212bdd0e561428279010206a41f692f3033e06941ef83dd06fa0f040ea84730ce2) (ReplayFast.packedGroup 6 0x10c150821d002a2674044803f13c20894028800d21de10d498c80610585014602182a1011208740008011048e022c01f89e1044a4a0c0b88051002a2674add403f8112004400a899d00860874150803f000e0004026824721ba066ca4286bd1036577c1129283261656ea044c04d0af6010c005857f002200040038015133a02242a8830f0a0e12c40cd807d8d7a011403e40898af6087400584ad00ca066c35e864b00fb004c10b406f896612ba032c57f0af6142c4ee4051802200544ce803f000e00040268247259a027422e819b290a1af4110401580860874150800b007e00040268011048e022c0dd88cf037e07443208373001a005403d86ff0b0a01440b88d2906cd0146284815a808f26741464043809a00040038043008e0044123881b00a202d46d4950d00fa0f44160832b02f10146021804d0002001c023881b048e0b0c22e87ef0525011e35d869515520a4a021c001048e06b201fc001048e00fc0d68011007e56d4001800700020134123808b02c235c422e82c30d760a4a01fd5b500060014026824700220a8410e8043007e4c3c28483d104fa08940dd8d09114e027201fc03f2b6a00040268011048e022c0b882772b6a000c0038001009a091c008836706e608b4023845d133a02740cd86bd2575010e01f95b5000e00040268011048e022c2a883f702e22d5c13b83671b9e08b41728047013a17d495d403fab6a0014000804d0022091c045803f0542087402183f715b21bec4f083d1063609f43668224808708741508011048e022c283851302e22784112844721de17cc2f5865b0df20f4419682c8807f56d40038001009a0044123808b007e010c08a930f066a108414994850585010eada8003000e0004026801100860cbc9874043848e01442bd851509620a4ca4286bd01be0b0c0ee8958807f000400882470969008629c855e800f001c010803f054a0d8201fc00700420d84000800702c6010c0088247011614e4010803f262a10442f083650aea0c0c03240438022091c0458539009a236c0338021007e1bfc6a54021848e0d9400582a11d8a133418a40078002091c037865f254611940108005000e511c0cc40078086000c0038011048e022c0d6816107ee056419782a5077e0cec11b856f017d01be008899d048e000403791df00e24c52037c04d000200444ce82471fb2022c449826f04d2063412082432bbe02242388ec506ce1afcaf282bd00dd022622a90b302ee3942037c04d00222674000824706ce17dc04e95ba8003022435c807300de0874008804d048e0294000898d064619044648066800302240268011143a0294121864711da091c12f82f30001029604486b900e601bc10e804d00222874476824700ea13c4a718a8103a200064ce839500023d72044c07300de08740268011143a23b4123808b0586514c12b805909e2538c0e88283133a41f45378eec80e700440268247290a13ca037c04d002228744768247011601bc01c81ab082201d40b1861d15b2015c2ae85790e061242037c04d002228744768247011607c4345806f02c614e4044807500ae02942b3832300e5029637d8145101e40ea044c011009a2874476868b03e200cc039406f809a004450e88ed0d1607c403794e300e7030c086406f8022067c15288ed16ae091c1218057112a0b0c24985250d260f842e3806f0d0a0c02026c08900e60134168874f15d9013600882470116064407880a503d2022403980ed15aa0ed40eb805b06e202e47cc80ed011201cc56a8b13048e2c24008808b032203c405281e9076a075c02c805b0006003c1b8806d037602e424488cf0eca03f4026808302362c342708291051e1b5411386451f2a209c133411b8242137c57886d71f3903c6044807301da2b541b88011048e022c03680a503d206ec05c8cd90322385415088cf0eca381c026820b1c1e2c245898291029503b605283af05da0c641f6837103d206ec05c812b06be0fac1c180bd0076091c008832304c609747da8609124207c432a82a1012102261b880730022091c045806d0172382c08d8f5680e70044123808b00da122405181f7027e01cc48e8089088a19b464b8bc9170a1d8465b4089814604fc0088247011607dc0368489011219b42b04089814a0ed4039891d014604fc0088247011607dc036848901124fe43c7876b01da039a044c90918c101ce0518011048e022c0fb806d014a122403983b501122164076c08305e502264818741125901ce05280f10b7a028c09f8011048e022c0fb806d091204f49f8826b12062d1c5de808901da1dac03987d7073104f609e8b6b05a22d1a09ec2d5059a2eba078c0a3027e0044123808b03ee01b40f48489015219b442c808301e20b4416a87650e822d3a078c0a3027e0044123808b03ee01b424480a910b2020c336813d13e2114c0da40a586e202e400882470116067403680f11a32345c70380bf1f6a4bcc02d8843000a0294357830e81e302e40088247011608040fb899d148a293452780f1032e1a3c0c2956719961fe452b883f0fda165c32f86b9279a03647c041ab8cfa067e14d841e833b02e47ae819d01720044123808b03ee03c4768419d810602e40088247011606747ae81f7133a0a04411419d8022091c045806d017237b470380d91c1503c60088247124a0044123808b00da)) (q (ReplayFast.packedGroup 6 0x1be4367802103ce00a42fd80372b72098413184f11502069ca388024806f060c29680e88053022c78785ad259a035c074819105610086138823704ea432404581ef0042249403a803704c613c45408745004b036c416802904123f1a010c0d701d20334708401f8002413c79f82be801b0044123808b000e058c29c9613000a0004138823704ea521435e9133001a00842d695b904c2108c6c382632c3a01740f384f11502069c1fd8a6900523bc2006c08b05d60ca41e986fb0ab2029c18f4005800e000413881bd048e002c10e8005044a00340f582eb01f24374069850d07a6007c37d8011048e022c0cd82190af1003610e8001037a001400580070022091c012800d0d7200fc2d68f0f259a523c021850b0081010e0068007000a009435c803f1e1e523c12392cd002216b44868040807f0004008821d04e206f4112806f0016091c04594871b0e0194286815f02c60904ac180f3065e02742bc82f109823bb2006c21d000209c40de8005044a0094008800d00de002c35f803f1b0e17a42fd82bd0a1a133c117403f800a009435f9389002208740008271037a089412385ad1e1e4b3401f84cd008100fe2078040804b08740008271037a08940058247003f521435e8011001a09c43258013003e27b432e827f11fd0036258800c803f09c40de80111b0e085c286800d895a1542002c001048e0044002807f1182230ca23865b0d7e00342d683d5034d00361238005118601fca2386bf118217cc000857b000e09c4008808b0046003401291ff107e007a012c07f288e022c1ea85b904aa0a7400fc23d098237ba006c21d0022091c045833f131a027496680b7004a0884118803b2aaa20b427780291c8d00162bd8007000209c40088247011607ac175832903de0e041c183d3000a1af40068023003e027403d95f8803f0a7c11e95ba801b04bc295800104e20044123808b124a098c9be85ef04c225440ed8469061629ac8aa851b105a297c101867a800b000413881eb21ba091c00686bf0caa14c4a238041000a4df2006c00105d60e0c13881eb21ba07bc194857b043a06f412380110d7251d44c490ef0d3e11a414f800d0bc201d4208801f0639001e00083cf07d60dfc1bd91f704e253a412394fd013a0c3418983ed0022022c0039485209e0964a1a80b70b5a563c787807f02464c5401f80b31bee0364074403f80020f3c1898271037a004410e850d2abe23ea003c001079e0fac1bf837b23ee091ca7e809d061a0c4c1f681bd0022001c10e90dd007e01042d6955f04ae189c2dc850c8083007c6fb403f80020f3c1f5837f061a0c4c0de824701a614c446186be803f066c06c83c4800f027413881bd011608dc082856b04ea0e9c00f80070d4e12341818e78803f16b42308287002b1a2c08680d90efd001e6fe8dfb19aa10a46fb80bf1be90006003804d00020f340518d7d0022091c04593df2a7a4eec04e8823072a0dec35f806d058a525c2b28a1d1c061c546fe40078002028c0268d7d0022091c04594850d7a01cc036800724a6208c06a8dee800f21e496b809c8003000400a81048003005400f803f000e000400881e9133a03a201fc001002a007c1238011011600840b182a5046d007e00f8015000e00040268011007e10ac02381e90082161415289dc80834c641c3838f0e220b0200fc015003d00fe98c82d8803f15cc27c4015802a002c150801f00860104875924b007d010602180110082267410e82a10016005400082470aa2207446c80710249010e0088041133a007c00a8001048e4a0c01f881d2b7500fe0088041133a007c00a800700020134123811109be01140b192e50336521435e945300461bec01f4041803e0874150800b002a00040268011048e022c0dd86410082044409082db21d6058c972807f1a520d9c41681468083007c10e8015009a010401d8043253e01ec0878066808701340008007003e00442a88043008206ec10e82a1048e08942588507258e022c03e819b03f607dc17184c28083007c0088551009a091c10e864103760a840058015000e0bcc1bb83b32b321a1405a804f044a0244258804100a21ae41624051858a1aec31185f0809f007c00a801105e60eccacc80b506ee0134123827c808706ec10e82a10016091c008927f061e17ac357804f0a05007e10e800b002a000402682470022003c00180432632018444a80450aa2222c0928841003e0c3c282841713120142022c11113b9010e00a8001009a091c0088043008a26744c695ba808b003410e8247008a15ec8778447288e17cc2f185eb00a2019ca408377063501460dd8003001e087415080110242210406486be808b06ec001800f001a0874150800b048e004411290eb01221544420850d09624e2c03492a7049a17c42db40438006003410e82a10016005400380010022091c045843100861aec461819b0b86014404894730dfd010e001800f043a0a840058015009a091c0088043011206ec11290eb01221544420850709621bfc95380450b6d0226150800b002a091c008954512f243aa028c003001e022c4ce85c321d62102021c00d0862087415080150002013412394470046010c1e885b88087111c2f585f30af610c491380110df214a40b1855109be16e41bb803f133a52040908066807f10dc0d740158002013400882470116) (ReplayFast.packedGroup 6 0xce18880410a2e1542003c3110082154413a82fb000d00b602086fb101e15e2003c02d003a001c020837d07b6058ca71805709a604d404a402d8082007443080078022018c019800f003601440088001062215446e78011000e018ca718055002a015c02c80490892006c00083110aa212e40388317019645e48d08f97220a180405583710426558c3d0825d0fba00b48f540718002004441683670429018e000806280a30004008899d07c9006e00880010622154413a816304a2014417d821f0062134c03983bd00ea16ac0388a1d003604d409b8ad7010a292203ac13511ae152a039c01104a2058c00083110aa209d417d803109a604d403983232aee152a039c135026e0004176804500e2208cabb8087149101c67938f2b084a3c82037c451002901a6000824480cf1d3c5e28b3480cb1bac48e406386fa0f6a030ca2d0dd23f9a02fc2c307a20b041c4827b244e0d02028c0010d89013e028805f27ae27d4602812708be013c6048685159630540d7839f0df604b457b404f80be0004027405fa7ae27d402882011505014600095a3075e0ea46be8c1515ee0fac00a8163173a0f2c2378be0809f4f5c4fa845f024e30141f18bf9140a153a026c6d70db21d0c65f4047840200d2022c045001b07ec9eb808b008e00341d482a7140a013402780552c3a13c46f080512b6a53542d740518d8a4e24209404f809a011c0fd800d07524f5c494404d83f64f5c0458047001a0ea4153805106be16bc09393d7011601b47148e2301ca3882006c1fb008e013402786c500be00747ec826904de00341ac927280bf07ec023804f0d8e01349eb808b11be0c442a8827505f600c4269873d2aee0d6404093d2809f011c0fd93d7009e01762a881b6809f013c131805187da07ea027c1fb008e09d417d800d1c8a01e4ada80630135003602693d7011603141cb816f001a034414b404d809a584c27193d701161b1431c848b10720c4c136840906b21cf2026c4e31fb214d40498984808f0004022ca2f0e862892021c2711b0d01069eb803f8022127a01ec46b03ea00de49a81c6806b1b9436b87b4805300545118cb4802b00542b0802929e63002014c011002a030401a8561004a00042a883a9157a00a46e390dd26320c4c59682c7186e1f349e94029805200d400882ef000200942a883a9024e005465580c102061b641a780371fd2098c34286a4805300040128011006a15441d4801501820ffc502835b01ea00a201bc0010d8e104c1d0842e806b00442b08001054e094413a82fb004a00542958b2d195e01b40fb8135006a30041a792cb032630dc3bb88d72aee1db455e882f0b6500d6008856100020a9c128801504ea0bec5968caf026a47d4a9e86fb0a9a057405c891d1ea100562b08001006e0a9c01a8015004a0d6ca7e8313079e51ac219851323ee00f43768a8b034230ba01bc035002a000401b835b29fa0bec1e7843302c609d48fb86eb007a04b437d403d8d0a02748e884bb1e6900de3a38548806b00040088035011607541c68011006a09442b0403589ee0f2401a801501ea0094295803702c6158409a81c500da1cec5ff81e123ea0d2c61a40378ac200940368001054e0f242de8035002a03d4295873b195204042ca8889007a47d401b834f032900f639d8c34806f1cec5ff40358762005600a801101f500560008017002215841d483af07d60f2c00a815d0df60acc0b1874d209203948134029957a32ac65b86d507ea360a012c001036d006e1ac83e0802b0acc4c7400d9c223e5c2138f8a8013000424f4005894a00060088247011601b40008005064e00340088001000a001cad181e904e2091c045800906d6233c0e883731b0e190437f803d030e521435e80c7110225b41b3882d0a2639747388e8b1c8e3a3c144820b0e6e2dca004c0110002001400395a30012047408f803b0aa251ac1b3882d1ce237cc06c8e46801300340088001000a001c01095a303d209c40de8247001213b46c381ed03a6563c1c183d30eca20f402f801b0002004400388c90d7a51ca004c1e900ba00241f88844801b00440008005000e568c0f4827106520afc48d82eb06d60f4c01d800d21ba00542a8812100370d9c4168e84802b00840f481bd011a08e2006c3270001001e1c880350bde587415f4005800a001c00882470116003400d81630a72005498c92f316b6277448680251eea12a414640158022091c00d8163001a0014000827102520052007c2712c3a01d40f5800f02fd00560458539002a0a4c0848e4f25ee0ac200ac9250cfa005200dc005000206f4123801b007e0554210802924fe07bc2f58036807f00840008271037a091c00882bf1b0e1d6c78985ad1e1e072429195fb035900a600d8001037a091c0028155084249fc2f58029006f23042a9836c8053006c000815528d6044400082eb07020ca493f8025037a091c01080bf2632003400280070022022cae780291f6a24043a283668053068c1468191055e12a2012c00104e24e24b01936e80430dfc05e401b800251ac0068005048e008400d840d0bca178437c833a80370004a358271037a091c13a855306664f742c0801a8043004412382930d161dfc492801f81b20432006c005000209c40038011048e022ca4286bd046e15ac13a90c9001a51ac00f8475067605540a78631268e))) (q (q (ReplayFast.packedGroup 6 0xa94003802300ae0b5c5c688a9008600745af40578386010424a82a5000e008c02c801d00ae010c11f8b8c80b312541528007004622a404281530c8604d46214057854a001c0118b5f1816021409a86428087267c09a82ab0f1901063508271012900fe1e58359007b0f9c003401da3ea001a005c2d7010a0e941b74009801e3ba2003c0410012002c00a80a9001200f4003400b80160024054801c8017015c003c00b000e003c7ac400b84e202e402c82bd000e002c01f800704e202e402c82bd001656d46d482b90576231c15284e3008600242b4899d03ee21041f786dd105a459a02cc009007a010c00382a504e21d4419e803f807e0a9402c87471109016602181ae80af00fc138874325d1010e15282710ea202e400386fb001609c405c82a50df60f4415e8336807f030400481f7000e00fc0078042807f00fc00a80c100120a940b1899f0f1e1d7c0548057000e002c343855a80af002406081f7054a058c09a800704e2016201fc009018207dc1528163026a001c1388057007e01660ae86fb00b20d448054059984226a442e4057801203040fb800704e202e434d891d00ae092c7b3405786a2010a01fc00f001203040fb82a502c6015c01f92412b0a016463080a900da007a02cc3bb03f247f43ea83990f8d015e06082a50a76058a01fc3d1000e0a9413882412896223437e833907ee1d4416482e715c248fc3d5823504c9002600382a502c609c40048b15018200fc1a8804300ae04c41e882a504e20004005824100b20cdc3a884bd019d016612083d1054a09c4a2583390ea20cc202bc0c104e20a940ae86fb160e04dc996404384e202e448e8f5880170a94138945311021d44487400984e21d1c04c400780120a9402e8009036e002c152827105424bcc1318a1d093e001c363846d0141002e0058057054209c402180cb13de05d484c404385420a94200890d0e1609c406589ef02ea0dc47af400b8086015c15082a502c609c41b3800b1b9e267406580bb201d015e00481b68087002415282710ea2010c04581b705420fcc14b404384e20a943a88043054227bc06582968087010c13882a502ba0cbc1958751054a058c13881b700024a841618861031214e40d780651ec1010e15280432722015a021c2710542437402181a480af002414a405580821542028c051004602ec0b14051a7ae057437d9027004606bc2bc890d1131012e0008011133a06941c581a8809307a40344043807a062c3a3803f8416030201ec1f713dd00ce05484511ebd00c6255829b02ca01b40c88499033e132475b402d88ae0874150804108c61c9c1124023a7ae094200fd5c11495007669787530ee1003e00783430046004400f80c107da007200fc34307da1cec00780230022007c00e8a0a8047008c016849f27ae21841a58952805b008c3a1874b093e4f5c056834b1899008e24f802d0e864f5c056834f004500b624f93d710c20d3c459401f87b20d443a3803f0181003e007849f001e4f5c128834b069e007c459874300471d2c8fa8c14803f254c3a1834c801f1c8c38c8725003e004438683430df6008c4f7800f06a20d3c39d8c6917d200c401683d300da0ee475191ab000620848da403185c231a4008930700da00b41e993fb07723a9c2788604805b13a458981350516027a00fc01f00470d0c1f6401f802227bc1a7834b06a21c9438687230686003c5d0873b17d201b400f864b0af24bcc760401f803e0cf494c960707a646cc0258ea8803f138c2bc401d801e1cec1a58351183e127c007873b069e0d445f48001054a0d440ab8244801f0d3c1a5835118422fac00782a5093e006e00081510489003e1a8834b18420d3c5f58c6b0036127c0078c7480370d441a587250e1a31ac610801b003a04d426d8b14803b07fc635401b98d604bc0ff400f80022034409876d0f26003c5518017162a267c00a400f840231bc97e80fd14b62dca005c04113dd000e0078007003a002c15080410aa2000400181bb06320bb4875845b0949000e00e800700060fb41ac804104a2002c150821d0002007c18983cf0c4e0fac47d83ad00361bec01185790d6202c200fc3ed06b21bec1f683590082057412881630af2203c01e900c803b058c3bf801d0006001c000801f005a094424d808b080e1a42016c003059e033406c802d03e201e4086402d8526033490081f0803f000c149800700020074057825109360be40ef80430d21007600e82930006059429c8ff702ce40ec02b94e3003d00761498003008213c402a814903e1006e00084590d01003e00480068007001c000868b078a01042a8906b00360fb400194e309e24a744308201041628e454f4003800e006c1f6816300820f14000800300ae003c80f803101dd006e0038041000221841e2801b003a015c80f401d80361a2c83583c5203e01042a894e309e24a743138359065e058c178857880371a2c83581670082154489a8fdd09be1c5489d40078622010400e8007011600cc02584d3005a058c00d813500de468402480670419012639187090e2a08542bc852706aa1b240c7402d803a0c44019804b09a60104003808b005a058c018c135026100b6016800700660c44020808b0aa20074018835909a608540b5841309be044a016c00700660c44020808b003a189c26984dd0e8600b459b81331885) (ReplayFast.packedGroup 6 0x2164154806880830124020873b008501263a1874b15a500a6045874b0091005651080150e7600a2046d5a3010100660f290e28003000400c4031800200c2015c0010055022e000852e8113000409d408580024a82040c001012901f6000816880f7000404b4007800e076a03cc00110c101de00080b080eb00042a2407380021ba2038c007074d01be0008a2c80d7001c231406980020f1a033c001093d0196003897680c700042fc4061800e53a202ec00711f5016e00391fe80b300049204057800228da027c0011895012e000868080930004114404380022b3a020c00115a100fe0008a2e8077001c1224033800e08da012c0070065000e0128002806b00040e54033921a4e440f5402f800e045a015c68500c1009614d8076804707d42684015802a32ca00ec29b0989006e0108d64802f4f5c09c40118042023a006c27509dd00260ea84768003001c00081810022008c4f78033004624540038001005605ec00480230066319400d800118ae046400e40098066008c0158625000e000400b80330036008c5d08011005600941aa802f048a0754006881d010e0022017c01b002e00cc0118ba1002200941aa800f1f8d0096093821b0d0a22fc7e94023800e005c000801107da557c1a1835f048a023c0db837d0ae2161c0f481d50a560e9c0458023152600bc5f04023800e0044000824503aa022c03683ed04ea2b240db852b03d2161c1af83432abe006c00b8023032a00d410790ae804729dc0e08bdc8037000401e80070002004400d955f28d606044ce401b800e000400d818100020a9c34280170022049c1f1808b04022a4c54688e1004a29da00dc033002e004400d802329e627e41008a868037001c00d40338e8e1d3c0038033000206045694033800e00ec10381c30002004401f82a7006608ac18381510116049c0c88fcf06a6429a019c03b007e51ac00082a7040e0e6c0e183d9002214ac021808b06a201b4a5087a700660104024805b116d01260218001007e0a9c02080110386249408583d9040e00eca35808b06a20e6c295806d29421e9c01985110a1e012483f8fc7135e4d741a940498002098c27580a08083000410380110086105404540338002005402080328087001c000817a8083004450e95b5009500fe000803d800e09140db827500a900ee00b87470e9e3132015c007000200aa011c0070091005e00380110002005c12281d501160fb413a8ac9011e15c40f4835f06fa0e9c0db852b0b0e0d0c0118201005e013c01d858b020253ac3be878123fa1de401e803f15e6135c83b80d104e500fe00380170022000412281d50116008c13a83ed06be0d0c2c381b70a56023c2b881e906fa0e9c017804f0e76041a01ec0070022000412281d5011606dc29581e907da0d0c18994fd025e02740c9806b1c8900ee4c38fd3025e04cc1898788805f080407f8a910329008e0038001002e091413a83ed06be00440ea808b03d2023c2b8837d074e2b2401a802308be1cec1fe40258206008e2e28fe6803b01b4148849710ae423200bc317002e007410580231272058a011c007000206040008017003a082c1a48023004a01b429582a7073a1d3c28f94a115a5008e3a38016803b00444f74017802227bc0038023002e000400e802b84ea0912011c007062e00043768885054e319c2a1806d0e1209140f481d502da576462c802b051d0076633873b18c9005e2a184b9062e005c0d79523003a1b5485a8ceb2145007625c83170002005c0d795230a860d2c63a83c3003a2a84080887b17d2008c589803d025e00ec036802e8077001c0f6838306ee0e0415f80010022089c40a8de512a2391401d8500807b04041924023878613f200ec0070301005e000820103ee005c55085e709d1005e39d80011546005c58a401980320074567874315a5007600e82ef0032117c34293d7024e1b6444d401d85de006422f868527ae049c64d8cbb15860d3c2cc8201009a10e47f783591875006600e80230402166c00c81410dae011433084392aee30e200cc20107461b5c00c4023803a1d2c560401d803a1d2c39d8ad0803b0074100886f008a199cabb8a12803b00740a685930db6040c1d193d7108e0d1416f84a7008a47b417e86610f8629543bd81330a86100a00ec5930db6040c1d182ef0d0a4f5c09383cf1fa605344238ccb012d001e01e801d054a001c01182712abe01440fb8934803b0a940b1801d054a001c138803f000e0fb41ac8006807f1bac028401d803a0a8401e800727ae0a94138955f02ba0144407900f2012034407180dd1e9238c4a948ee0803b0a940b181b7003a00a41528007004609c40008b3f026a02a429d800727ae0a9413888d08053005465a401d8052010400e82a5000e008c0b1899f026a1e343ae82b6803b0a940038023008200f44cf878f0ed6001c152802300da007201ec2a502c5007601f801d008202a424a82a50b52050c073808302c6001c1d680a9054a008c4cf878b0eda015c4748c6f105e03f4021803d128e0f345cf4043854a001c021802280af0a940038023079600f4021c3432b8500fe003801d075a01040548495054a008c0b1899f0f1e1dac01f82ed004e252201fc007054a00fc235401d80820a940038023003a058c4cf878f0ed6010c16b806d2935010e00382a51436235c454401d8082)) (q (ReplayFast.packedGroup 5 0x6400380671c4a0d7c044400b80ce000414d806d00320c6400387430e962b4c65f82012a91002603380190632059400a80090002007c00c800700ce01b4710800f1c8e0d7c00e80170536130a000c06700320c6400f81650002001c0b9802f127a25e472280210016006cadd94cf12fe0e4a00dc00900ce006418c80d48017002403380190632007c0b28001000e05cc017893d003601d2000c40700ce006418c8023000200a41d583ad013a002a014d2db00cd009613a8067079e007c0b2857b09560172011c2750065007eaaf8066803b002403380190632172200dc04b000e01ec6b4401980ce059400d801d024e121c13a8019037a0c3418983cf002201c4019811100fe353c02d91f900b20b7200ec009011a019a00dc01b00ce0eac970801880370d7c033401980120202003c009000e020200bc051001200da00ac60b00ad001e03381652b460c4c1e78061002a0bbc2f794e3002e001c342806f00e600ac7e980d91dbd005e00a80672b46005c000800782ca019c189800706b20c34b0e80390bde00741e793d308860de4001803504b60ce200bc49902ca019c186961d0022005417795a3037a005c34285ad1bc2014c00c804d217900663428201008e286c16b9150802f019c189830d02ca001cb0e819f081600942d68003006a47e200ac067079e47dc014400b80ce1a14ad1804b00c60fe477a80471e7900260048027002e005403687a9007e075401d802702ca076400a800b143a002400b806d0f5200fc0ea845103ea006c0198cdf0032394438481af005a0c8200cc02702ca076400a800b143a003c00b81f500da391c00480b9032207cc042803500fa096402f8e55035e1cdc027400b804e01b400a801703ea02a4703800f0012005c00a802700da1ea401f81d503ea02a401980410e1206bc9b58f5c8013008c00a81d90e861d2c02281d5003e002c50680090d0e1a3400c8bd880130024011804503aa007c0058a0d075a003c0138017002a064403681f305a61d2c3a18bd92ae23132004c023008a005424a8027015216ec018808300861ffc41d87e9090a10f424c819100da1ad407b865f07fe0022021c027002e07d400a80a90ede01b40754031802a125400b81f5015216eca7a8d6f06d2530a005c015092a005c0fa80a90b76002a00fc743001e005c0fa80270ea605940e1801501520764019852b093201b400f8163006201046d495b5143a04940b68e208083009c036801703ea00540548f591ec6098c7034027804e019a011c01703ea005404380230d461ac42b14027a7ae01e200bc0150152019c02081e9004e0bb400b925f0076020c0fb83cb0912) (q (ReplayFast.packedGroup 2 0x6f40358004800f002c0b1801f000e110403b400780fa17b4000800b002600d400780090022015401280670626007c0b2896d00da06f400c8007035e05f4747835f0dc20384032800c801f019c004800b0032001c186890d00da389a005c00b00ce0004004829b079e006418c800f23ee01ba007c00f00da) (ReplayFast.packedGroup 0 0x9c0338009061a00040058055121a001c001803d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29769 : (runProg 6 (evenMask 217) (s29769,get4 s29769 0) p29769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29769 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7273,(R u1 Z18 1)⟩,⟨(R u8 Z788 8),(R Z5000 u126 126),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1723,(R (R Z5631 u103 103) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6727,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,(R Z4119 u127 127),(R Z7437 u80 80),Z244⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨(R Z1999 u35 35),(R Z5769 u100 100),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z2784 u126 126),(R Z6826 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z472,(R Z4466 u127 127),(R Z7579 u35 35),Z472⟩,⟨Z1345,Z5252,Z1345,Z1345⟩,⟨(R Z2214 u35 35),(R Z6044 u80 80),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6952,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z579,(R Z4692 u127 127),(R Z7738 u35 35),Z579⟩,⟨(R u93 Z1489 93),(R Z5480 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R Z7114 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7335 u88 88),Z35⟩,⟨(R Z906 u20 20),(R Z5028 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5662 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6749 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4163,(R (R Z7457 u35 35) u80 80),(R Z299 u72 72)⟩,⟨Z1146,(R Z5146 u126 126),Z1146,Z1146⟩,⟨Z2070,(R Z5810 u127 127),Z2070,Z2070⟩,⟨Z2840,(R Z6849 u35 35),Z2840,Z2840⟩⟩,⟨⟨Z504,(R Z4523 u103 103),(R (R Z7643 u35 35) u88 88),Z504⟩,⟨Z1380,(R Z5284 u127 127),Z1380,Z1380⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6992 u35 35),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z601,Z4907,(R Z7770 u35 35),Z601⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R Z6488 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7368 u35 35),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5056 u126 126) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1905 109),(R Z5696 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z6779 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4219,(R Z7480 u80 80),(R u8 Z355 8)⟩,⟨(R Z1196 u88 88),Z5174,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R Z5855 u126 126),Z2156,Z2156⟩,⟨(R Z2889 u88 88),Z6872,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z543,(R (R Z4559 u100 100) u103 103),(R Z7662 u88 88),Z543⟩,⟨Z1412,(R (R Z5312 u126 126) u127 127),Z1412,Z1412⟩,⟨Z2257,Z6224,Z2257,Z2257⟩,⟨(R u64 Z3268 64),Z7034,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4933,Z7797,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5560 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R Z6578 u35 35),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,Z7183,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R (R Z7414 u35 35) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),(R Z5092 u100 100),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1960,(R (R Z5731 u103 103) u127 127),Z1960,Z1960⟩,⟨Z2748,(R Z6797 u35 35),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z371 8),Z4402,(R Z7522 u35 35),(R u8 Z371 8)⟩,⟨(R u93 Z1281 93),Z5224,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R Z5972 u80 80),Z2179,Z2179⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6917 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z563,(R (R Z4642 u103 103) u126 126),(R Z7699 u35 35),Z563⟩,⟨Z1451,Z5445,Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z6316 u35 35) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,(R Z7075 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z747,(R Z4971 u103 103),Z7840,Z747⟩,⟨(R u64 Z1626 64),(R Z5596 u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3652,(R Z7231 u88 88),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R (R Z7295 u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R u8 Z792 8),Z5008,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1755,(R Z5641 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6734,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4130,(R Z7442 u80 80),(R u8 Z263 8)⟩,⟨Z1108,Z5129,Z1108,Z1108⟩,⟨Z2030,(R (R Z5778 u100 100) u127 127),Z2030,Z2030⟩,⟨Z2795,Z6832,Z2795,Z2795⟩⟩,⟨⟨Z486,(R Z4475 u100 100),Z7605,Z486⟩,⟨Z1351,Z5259,Z1351,Z1351⟩,⟨Z2219,(R Z6066 u35 35),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6971 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z583,(R Z4706 u127 127),Z7743,Z583⟩,⟨(R u93 Z1493 93),(R Z5492 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6454 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7344 u35 35),(R u1 Z39 1)⟩,⟨(R u84 Z921 84),(R (R Z5034 u103 103) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1832,(R Z5672 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6756,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4184 u126 126),(R Z7462 u80 80),(R u8 Z309 8)⟩,⟨Z1151,(R Z5150 u100 100),Z1151,Z1151⟩,⟨(R u45 Z2084 45),(R (R Z5821 u103 103) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),(R Z6854 u35 35),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z509,Z4531,(R Z7647 u88 88),Z509⟩,⟨Z1391,(R Z5288 u103 103),Z1391,Z1391⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7002 u35 35),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z611,(R Z4913 u103 103),(R Z7774 u35 35),Z611⟩,⟨(R u29 Z1510 29),(R Z5530 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7375,Z88⟩,⟨Z979,Z5061,Z979,Z979⟩,⟨Z1924,(R Z5703 u126 126),Z1924,Z1924⟩,⟨(R Z2651 u20 20),(R Z6783 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4246 u126 126),Z7493,(R u8 Z359 8)⟩,⟨Z1200,(R Z5182 u127 127),Z1200,Z1200⟩,⟨Z2160,(R (R Z5862 u126 126) u127 127),Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z6886 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,(R (R Z4584 u100 100) u126 126),(R Z7667 u88 88),Z547⟩,⟨(R u60 Z1420 60),Z5424,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),Z6252,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 Z3272 64),(R Z7053 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z694,Z4954,Z7803,Z694⟩,⟨(R u29 Z1569 29),(R (R Z5565 u103 103) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2452 64),(R Z6588 u35 35),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3575,(R Z7192 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z4078,(R (R Z7424 u80 80) u88 88),Z139⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5101 u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1966,(R Z5741 u126 126),Z1966,Z1966⟩,⟨Z2756,Z6803,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z377 8),(R Z4418 u127 127),Z7539,(R u8 Z377 8)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,Z5990,Z2184,Z2184⟩,⟨Z2999,(R Z6935 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z567,(R (R Z4648 u103 103) u127 127),Z7709,Z567⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6328 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R Z7079 u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z771 u80 80),(R Z4977 u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5606 u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z6701,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3660,(R Z7239 u35 35),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R Z7300 u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5014 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u100 100),(R Z5648 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2550 113),(R Z6739 u35 35),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z4146,(R Z7447 u80 80),Z290⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨(R u8 Z2037 8),(R (R Z5785 u100 100) u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2810,(R Z6839 u35 35),Z2810,Z2810⟩⟩,⟨⟨Z492,(R Z4507 u126 126),Z7614,Z492⟩,⟨Z1357,Z5264,Z1357,Z1357⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R Z6975 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z588,(R Z4715 u126 126),Z7748,Z588⟩,⟨(R u93 Z1498 93),(R Z5502 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z6462 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7354,(R u1 Z45 1)⟩,⟨Z926,(R Z5041 u127 127),Z926,Z926⟩,⟨Z1836,(R Z5681 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R Z6764 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z4198,(R Z7466 u80 80),Z343⟩,⟨Z1167,Z5158,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2855 64),Z6859,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z517,Z4540,(R (R Z7652 u35 35) u88 88),Z517⟩,⟨Z1400,(R Z5297 u127 127),Z1400,Z1400⟩,⟨Z2246,Z6154,Z2246,Z2246⟩,⟨(R u64 Z3169 64),(R Z7007 u35 35),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z615,(R Z4920 u127 127),(R Z7779 u35 35),Z615⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R Z6536 u35 35),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3538,Z7158,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,Z7395,(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z5066,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1945,(R (R Z5716 u100 100) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z6787 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4252 u127 127),(R Z7504 u88 88),(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),(R Z5189 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2166,(R (R Z5871 u126 126) u127 127),Z2166,Z2166⟩,⟨Z2942,(R Z6892 u35 35),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4595,(R Z7675 u88 88),Z554⟩,⟨(R u60 Z1432 60),(R Z5430 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6284,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 Z3278 64),Z7066,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4959,Z7815,(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5576 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u128 128),Z6610,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3595,(R Z7197 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4084 u100 100),(R (R Z7428 u80 80) u88 88),(R u84 Z175 84)⟩,⟨Z1042,(R Z5107 u103 103),Z1042,Z1042⟩,⟨Z1971,(R Z5748 u126 126),Z1971,Z1971⟩,⟨Z2763,(R Z6818 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),(R Z4431 u100 100),Z7547,(R u1 Z408 1)⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨Z3018,(R Z6939 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z571,(R Z4668 u126 126),Z7720,Z571⟩,⟨(R u29 Z1476 29),(R Z5462 u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7095 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z776,(R Z4981 u100 100),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5616 u100 100) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6719 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,(R Z7248 u35 35),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7308 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5020 u100 100) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5656,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6744,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4152 u100 100),(R (R Z7453 u35 35) u80 80),(R Z295 u72 72)⟩,⟨(R Z1142 u88 88),(R Z5140 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2045 8),Z5798,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2836 u103 103),Z6843,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z499,(R Z4515 u100 100),(R (R Z7634 u35 35) u88 88),Z499⟩,⟨Z1368,(R (R Z5276 u100 100) u127 127),Z1368,Z1368⟩,⟨Z2231,(R Z6112 u80 80),Z2231,Z2231⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6979 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z594,(R (R Z4731 u126 126) u127 127),Z7754,Z594⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R Z6470 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R Z7138 u35 35),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7362 u35 35),(R u65 Z65 65)⟩,⟨(R Z957 u20 20),(R Z5049 u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1840 u35 35),Z5689,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2613 113),Z6771,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4207,(R Z7474 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1186,(R Z5168 u103 103),Z1186,Z1186⟩,⟨Z2136,(R Z5845 u126 126),Z2136,Z2136⟩,⟨Z2869,Z6864,Z2869,Z2869⟩⟩,⟨⟨Z531,(R Z4550 u127 127),(R (R Z7656 u35 35) u88 88),Z531⟩,⟨Z1408,(R Z5305 u126 126),Z1408,Z1408⟩,⟨Z2251,Z6180,Z2251,Z2251⟩,⟨Z3237,Z7022,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4927 u100 100),(R Z7787 u35 35),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5549 u100 100) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z6550,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3546,(R Z7173 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R Z7406 u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),(R Z5072 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1953,(R Z5724 u127 127),Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6791 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z367 8),(R Z4363 u126 126),(R Z7510 u88 88),(R u8 Z367 8)⟩,⟨(R u8 Z1221 8),Z5211,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨(R u60 Z2962 60),Z6897,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z559,(R Z4619 u127 127),(R Z7685 u88 88),Z559⟩,⟨(R u84 Z1444 84),Z5438,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),(R Z6308 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z7071 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z724,(R Z4965 u127 127),Z7825,Z724⟩,⟨Z1606,(R (R Z5586 u126 126) u127 127),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u128 128),Z6636,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3620,Z7207,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4114 u126 126),(R (R Z7432 u80 80) u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5116,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R Z5760 u100 100) u127 127),Z1976,Z1976⟩,⟨Z2776,(R Z6822 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R (R Z7569 u35 35) u88 88),(R u65 Z447 65)⟩,⟨Z1328,(R Z5246 u127 127),Z1328,Z1328⟩,⟨(R Z2210 u35 35),Z6012,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6944 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4687 u126 126),(R Z7733 u35 35),Z575⟩,⟨(R u93 Z1485 93),(R (R Z5472 u100 100) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z7108 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z783,Z4991,Z783,Z783⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5623 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6723,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3682,(R Z7259 u35 35),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7275,(R u65 Z19 65)⟩,⟨Z789,(R Z5001 u127 127),Z789,Z789⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6728,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,(R Z4120 u127 127),(R Z7438 u80 80),Z247⟩,⟨Z1096,(R Z5125 u126 126),Z1096,Z1096⟩,⟨(R Z2000 u35 35),(R (R Z5772 u100 100) u126 126),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R Z2785 u126 126),(R Z6827 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z475,(R Z4467 u127 127),Z7589,Z475⟩,⟨Z1347,Z5254,Z1347,Z1347⟩,⟨(R Z2215 u35 35),(R Z6054 u88 88),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3054 60),Z6956,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z580,(R Z4702 u126 126),(R Z7739 u35 35),Z580⟩,⟨(R u93 Z1490 93),(R Z5483 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7115 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7336 u88 88),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R Z5029 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1829,(R Z5666 u100 100),Z1829,Z1829⟩,⟨Z2574,(R Z6752 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z300,Z4167,(R (R Z7458 u35 35) u80 80),Z300⟩,⟨(R Z1147 u88 88),(R Z5147 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5812 u126 126),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2842 64),(R Z6850 u35 35),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z506,Z4526,(R Z7644 u88 88),Z506⟩,⟨Z1381,(R Z5285 u103 103),Z1381,Z1381⟩,⟨Z2238,(R Z6134 u35 35),Z2238,Z2238⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6995,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z605,Z4910,(R Z7771 u35 35),Z605⟩,⟨(R u29 Z1507 29),Z5523,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R Z6500 u35 35),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7371,(R u65 Z70 65)⟩,⟨(R u84 Z968 84),Z5058,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1906 109),(R Z5697 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,(R Z6780 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z356 8),(R Z4223 u103 103),(R Z7481 u80 80),(R u8 Z356 8)⟩,⟨(R Z1197 u88 88),(R Z5176 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R Z5856 u127 127),Z2157,Z2157⟩,⟨(R (R Z2890 u88 88) u128 128),Z6875,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z544,(R Z4563 u100 100),(R Z7663 u88 88),Z544⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R u60 Z2258 60),(R Z6234 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7041 u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z671,(R Z4935 u126 126),Z7798,Z671⟩,⟨(R u29 Z1566 29),(R Z5561 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R Z6580 u35 35),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3569,(R Z7188 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R Z7419 u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z5093,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1961,Z5734,Z1961,Z1961⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z372 8),Z4408,(R Z7531 u35 35),(R u8 Z372 8)⟩,⟨(R u93 Z1286 93),(R Z5227 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z5982 u88 88),Z2180,Z2180⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6920 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z564,(R (R Z4643 u103 103) u126 126),(R Z7700 u35 35),Z564⟩,⟨(R u84 Z1453 84),Z5448,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2304 45),(R Z6318 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3339,(R Z7076 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z748,Z4972,Z7844,Z748⟩,⟨Z1627,(R Z5597 u127 127),Z1627,Z1627⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,(R Z7233 u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R Z7296 u80 80),(R u65 Z23 65)⟩,⟨(R u8 Z794 8),(R Z5010 u126 126),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1756,(R Z5642 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6736 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z4131,(R (R Z7444 u35 35) u80 80),Z267⟩,⟨Z1111,(R Z5130 u103 103),Z1111,Z1111⟩,⟨Z2031,(R (R Z5781 u100 100) u126 126),Z2031,Z2031⟩,⟨Z2796,Z6835,Z2796,Z2796⟩⟩,⟨⟨Z488,(R Z4476 u100 100),Z7607,Z488⟩,⟨Z1354,(R Z5260 u103 103),Z1354,Z1354⟩,⟨Z2220,(R Z6068 u35 35),Z2220,Z2220⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6972 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z584,(R Z4707 u127 127),Z7744,Z584⟩,⟨(R u93 Z1495 93),(R Z5497 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6456 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z7128 u35 35),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7346,(R u1 Z41 1)⟩,⟨(R u84 Z922 84),(R (R Z5035 u103 103) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6757,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4186 u127 127),(R Z7463 u80 80),(R u8 Z310 8)⟩,⟨Z1154,(R (R Z5155 u100 100) u126 126),Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,Z6856,Z2850,Z2850⟩⟩,⟨⟨Z510,Z4532,(R Z7648 u88 88),Z510⟩,⟨Z1394,(R (R Z5290 u103 103) u126 126),Z1394,Z1394⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7003 u35 35),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4916,(R Z7776 u35 35),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5531 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6528,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7378,(R u1 Z89 1)⟩,⟨Z980,Z5062,Z980,Z980⟩,⟨Z1934,(R Z5704 u127 127),Z1934,Z1934⟩,⟨(R u84 Z2661 84),(R (R Z6784 u35 35) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4247 u126 126),(R Z7501 u88 88),(R u8 Z360 8)⟩,⟨Z1203,(R Z5185 u126 126),Z1203,Z1203⟩,⟨Z2162,(R Z5864 u126 126),Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z6888,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,(R (R Z4587 u100 100) u127 127),(R Z7668 u88 88),Z548⟩,⟨(R u60 Z1423 60),Z5425,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2269,(R Z6260 u35 35),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7056 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z695,Z4955,Z7806,Z695⟩,⟨(R u93 Z1580 93),Z5568,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2457,(R Z6592 u35 35),Z2457,Z2457⟩,⟨Z3589,(R (R Z7193 u35 35) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z4079,(R (R (R Z7425 u35 35) u80 80) u88 88),Z141⟩,⟨(R u84 Z1039 84),Z5103,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1967,(R Z5742 u127 127),Z1967,Z1967⟩,⟨Z2757,(R Z6806 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z378 8),(R Z4420 u127 127),Z7540,(R u8 Z378 8)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R Z5994 u35 35),Z2185,Z2185⟩,⟨(R u60 Z3005 60),(R Z6936 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z568,Z4659,Z7712,Z568⟩,⟨(R u29 Z1469 29),(R Z5456 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z6330 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7080 u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z772 u80 80),(R Z4978 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5607 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6703,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,Z7240,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7302 u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5016 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u100 100),(R Z5649 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2551 113),Z6740,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z4147,(R Z7448 u80 80),Z291⟩,⟨Z1138,(R Z5136 u126 126),Z1138,Z1138⟩,⟨(R u8 Z2039 8),(R (R (R Z5788 u100 100) u126 126) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2817,Z6840,Z2817,Z2817⟩⟩,⟨⟨Z496,(R Z4510 u127 127),Z7618,Z496⟩,⟨Z1358,(R Z5266 u126 126),Z1358,Z1358⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨(R u60 Z3062 60),(R Z6976 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z590,(R Z4716 u126 126),Z7749,Z590⟩,⟨(R u93 Z1499 93),(R Z5504 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z6464 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,Z7132,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z7356,(R u65 Z62 65)⟩,⟨Z927,(R Z5045 u126 126),Z927,Z927⟩,⟨Z1837,(R Z5682 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6767 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4200,(R Z7468 u80 80),(R Z347 u72 72)⟩,⟨Z1169,Z5161,Z1169,Z1169⟩,⟨(R u109 Z2122 109),(R (R Z5833 u103 103) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2858 64),Z6860,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z518,(R Z4546 u126 126),(R (R Z7653 u35 35) u88 88),Z518⟩,⟨Z1402,Z5299,Z1402,Z1402⟩,⟨Z2247,Z6156,Z2247,Z2247⟩,⟨(R u64 Z3171 64),Z7011,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4922,(R Z7780 u35 35),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),Z5538,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z6538,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3540,Z7163,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R (R Z7399 u80 80) u88 88),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),Z5068,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1946,(R Z5717 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R Z6788 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4318,(R Z7505 u88 88),(R u8 Z364 8)⟩,⟨(R u8 Z1211 8),(R (R Z5192 u126 126) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨Z2946,Z6893,Z2946,Z2946⟩⟩,⟨⟨Z555,Z4608,(R Z7679 u88 88),Z555⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R (R Z2293 u100 100) u124 124),Z6288,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7068 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4961,Z7818,(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5579 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),Z6612,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3596,(R Z7199 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4087,(R (R Z7429 u80 80) u88 88),(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),Z5111,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R Z5749 u127 127),Z1972,Z1972⟩,⟨Z2764,(R Z6819 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R Z4432 u100 100),Z7552,(R u65 Z434 65)⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3041,(R Z6940 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z572,(R Z4671 u127 127),Z7721,Z572⟩,⟨(R u29 Z1477 29),(R Z5463 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6360,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,Z7099,Z3427,Z3427⟩⟩,⟨⟨Z778,Z4986,Z778,Z778⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6720,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,Z7249,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3738,Z7312,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5021 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5657,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6745,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4154,(R (R Z7454 u35 35) u80 80),(R Z296 u72 72)⟩,⟨(R Z1143 u88 88),Z5141,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5800 u126 126),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6845,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z501,(R Z4516 u100 100),(R Z7635 u88 88),Z501⟩,⟨Z1369,Z5279,Z1369,Z1369⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,⟨(R u60 Z3066 60),(R Z6980 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z595,(R (R Z4732 u126 126) u127 127),Z7757,Z595⟩,⟨(R u29 Z1503 29),Z5515,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R Z6472 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3493,(R Z7139 u35 35),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7363 u35 35),(R u65 Z66 65)⟩,⟨(R Z958 u20 20),(R Z5050 u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1844,(R Z5691 u126 126),Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z6772,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4210,(R Z7475 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1191,(R (R Z5170 u103 103) u126 126),Z1191,Z1191⟩,⟨Z2150,(R Z5848 u126 126),Z2150,Z2150⟩,⟨Z2872,Z6865,Z2872,Z2872⟩⟩,⟨⟨Z536,(R Z4551 u127 127),(R (R Z7657 u35 35) u88 88),Z536⟩,⟨Z1409,(R Z5306 u127 127),Z1409,Z1409⟩,⟨(R u60 Z2252 60),Z6192,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7027,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4928,(R Z7789 u35 35),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5550 u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6552,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3547,(R Z7176 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R Z7408 u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z5088,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1954,(R Z5725 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2726 113),(R Z6794 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z368 8),(R Z4366 u127 127),(R Z7513 u35 35),(R u8 Z368 8)⟩,⟨(R Z1223 u20 20),Z5213,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨Z2965,(R Z6902 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z560,(R Z4620 u127 127),(R Z7688 u35 35),Z560⟩,⟨Z1445,Z5439,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6310 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R Z7072 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z729,Z4967,Z7830,Z729⟩,⟨Z1623,Z5587,Z1623,Z1623⟩,⟨(R (R Z2487 u80 80) u128 128),Z6648,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3632,(R Z7227 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4115 u126 126),(R Z7434 u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R Z5117 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1980,(R (R Z5764 u100 100) u103 103),Z1980,Z1980⟩,⟨Z2779,(R Z6823 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z455,Z4454,(R Z7570 u88 88),Z455⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨(R Z2211 u35 35),Z6020,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6947 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z576,(R Z4688 u126 126),(R Z7734 u35 35),Z576⟩,⟨(R u93 Z1486 93),(R Z5473 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R (R Z7109 u35 35) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z784,Z4996,Z784,Z784⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5626 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6724,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3683,(R Z7262 u35 35),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7278,(R u65 Z20 65)⟩,⟨Z790,Z5005,Z790,Z790⟩,⟨Z1736,(R Z5636 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4123,(R Z7439 u80 80),(R u8 Z261 8)⟩,⟨Z1099,(R Z5126 u127 127),Z1099,Z1099⟩,⟨Z2001,(R (R Z5773 u100 100) u127 127),Z2001,Z2001⟩,⟨(R Z2786 u126 126),(R Z6830 u35 35),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z478,Z4470,(R Z7597 u35 35),Z478⟩,⟨Z1348,(R Z5256 u126 126),Z1348,Z1348⟩,⟨Z2217,(R Z6056 u88 88),Z2217,Z2217⟩,⟨(R u60 Z3055 60),(R Z6959 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z581,(R Z4703 u126 126),Z7741,Z581⟩,⟨(R u93 Z1491 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R Z7116 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7340 u88 88),(R u1 Z37 1)⟩,⟨Z908,(R Z5031 u103 103),Z908,Z908⟩,⟨Z1830,(R (R Z5670 u100 100) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6753,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4182 u126 126),(R (R Z7459 u35 35) u80 80),(R u8 Z304 8)⟩,⟨Z1148,(R Z5148 u100 100),Z1148,Z1148⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5813 u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2844,(R Z6851 u35 35),Z2844,Z2844⟩⟩,⟨⟨Z507,Z4527,(R Z7645 u88 88),Z507⟩,⟨Z1383,(R Z5286 u103 103),Z1383,Z1383⟩,⟨Z2239,Z6138,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6999,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z606,(R Z4911 u100 100),(R Z7772 u35 35),Z606⟩,⟨(R u29 Z1508 29),(R Z5524 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6508,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3503,Z7148,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7372,(R u65 Z71 65)⟩,⟨(R u84 Z969 84),Z5059,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1917 109),(R Z5700 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R (R Z6781 u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z357 8),Z4231,(R Z7484 u80 80),(R u8 Z357 8)⟩,⟨(R Z1198 u88 88),(R Z5177 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R Z5858 u126 126),Z2158,Z2158⟩,⟨(R (R Z2891 u88 88) u128 128),Z6876,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z545,(R Z4564 u100 100),(R Z7664 u88 88),Z545⟩,⟨Z1416,Z5422,Z1416,Z1416⟩,⟨(R u60 Z2259 60),(R Z6236 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7044 u35 35),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z692,(R Z4936 u127 127),Z7799,Z692⟩,⟨(R u29 Z1567 29),(R Z5562 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z6582 u35 35),Z2435,Z2435⟩,⟨Z3572,(R (R Z7190 u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R Z7421 u80 80),(R u65 Z129 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5098,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1962,(R Z5736 u126 126),Z1962,Z1962⟩,⟨Z2750,Z6799,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z373 8),(R Z4414 u126 126),(R Z7532 u35 35),(R u8 Z373 8)⟩,⟨(R u93 Z1287 93),Z5228,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z5984 u88 88),Z2182,Z2182⟩,⟨(R Z2996 u124 124),(R Z6932 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4644 u103 103) u126 126),(R Z7701 u35 35),Z565⟩,⟨(R u84 Z1456 84),Z5449,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2306 45),(R Z6320 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R Z7077 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z750,Z4974,Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),Z5601,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3654,(R Z7234 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R (R Z7298 u35 35) u80 80),(R u65 Z24 65)⟩,⟨(R u8 Z795 8),(R Z5011 u127 127),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1759 u100 100),(R Z5645 u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2532 49),Z6737,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z4134,(R Z7445 u80 80),Z281⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨Z2032,(R (R Z5782 u100 100) u127 127),Z2032,Z2032⟩,⟨Z2797,Z6836,Z2797,Z2797⟩⟩,⟨⟨Z489,Z4492,Z7608,Z489⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z6973 u35 35) u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z585,(R Z4708 u127 127),Z7745,Z585⟩,⟨(R u93 Z1496 93),(R Z5498 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R Z6458 u35 35) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,Z7129,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7351,(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5037,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1834,(R Z5679 u127 127),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6759,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,(R Z4187 u127 127),(R Z7464 u80 80),Z320⟩,⟨Z1155,(R (R Z5156 u100 100) u127 127),Z1155,Z1155⟩,⟨(R u109 Z2115 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,Z6857,Z2853,Z2853⟩⟩,⟨⟨Z511,Z4534,(R Z7649 u88 88),Z511⟩,⟨Z1395,(R (R Z5291 u103 103) u127 127),Z1395,Z1395⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7004 u35 35),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4917,(R Z7777 u35 35),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z6533 u35 35),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3533,Z7153,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7383,(R u1 Z90 1)⟩,⟨Z981,Z5064,Z981,Z981⟩,⟨Z1937,(R (R Z5707 u126 126) u127 127),Z1937,Z1937⟩,⟨(R u84 Z2667 84),(R Z6785 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z361 8),(R Z4250 u127 127),(R Z7502 u88 88),(R u8 Z361 8)⟩,⟨(R u8 Z1204 8),(R Z5186 u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2164,(R Z5865 u127 127),Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R Z6889 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R (R Z4588 u100 100) u127 127),(R Z7669 u88 88),Z550⟩,⟨(R u60 Z1426 60),Z5427,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2275,Z6262,Z2275,Z2275⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7060,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z696,Z4957,Z7809,Z696⟩,⟨(R u93 Z1581 93),(R Z5571 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,(R Z6596 u35 35),Z2466,Z2466⟩,⟨Z3591,(R Z7194 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4080,(R (R Z7426 u80 80) u88 88),(R u8 Z159 8)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5104,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1968,(R Z5745 u126 126),Z1968,Z1968⟩,⟨Z2758,Z6813,Z2758,Z2758⟩⟩,⟨⟨(R u8 Z379 8),Z4422,Z7543,(R u8 Z379 8)⟩,⟨Z1304,(R Z5233 u126 126),Z1304,Z1304⟩,⟨Z2186,(R Z5996 u35 35),Z2186,Z2186⟩,⟨(R u60 Z3006 60),(R (R Z6937 u35 35) u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z569,(R Z4666 u126 126),Z7715,Z569⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6340 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z7083 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z773 u80 80),Z4979,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5610 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2512 113),Z6713,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,Z7241,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7304 u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5017 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R (R Z5652 u126 126) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6741,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z4148,(R Z7450 u80 80),Z293⟩,⟨Z1139,(R Z5137 u127 127),Z1139,Z1139⟩,⟨(R u8 Z2040 8),(R (R Z5794 u103 103) u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2820,Z6841,Z2820,Z2820⟩⟩,⟨⟨Z497,(R Z4511 u127 127),Z7625,Z497⟩,⟨Z1359,(R Z5267 u127 127),Z1359,Z1359⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6977 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z591,(R Z4720 u127 127),Z7751,Z591⟩,⟨Z1500,(R Z5505 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z6466 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z7134,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7357,(R u65 Z63 65)⟩,⟨Z934,(R Z5046 u127 127),Z934,Z934⟩,⟨Z1838,(R (R Z5685 u103 103) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6768,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4202,(R Z7471 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1170,(R Z5163 u126 126),Z1170,Z1170⟩,⟨(R u109 Z2128 109),(R (R Z5834 u103 103) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2863,Z6861,Z2863,Z2863⟩⟩,⟨⟨Z519,(R Z4547 u126 126),(R (R Z7654 u35 35) u88 88),Z519⟩,⟨Z1406,(R Z5301 u126 126),Z1406,Z1406⟩,⟨Z2249,Z6170,Z2249,Z2249⟩,⟨Z3183,Z7014,Z3183,Z3183⟩⟩,⟨⟨(R Z617 u80 80),Z4923,(R Z7784 u35 35),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5540 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6542,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3542,Z7165,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7402 u35 35) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),Z5069,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1948,Z5718,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6789 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4322,(R Z7506 u88 88),(R u8 Z365 8)⟩,⟨(R u8 Z1215 8),Z5208,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u60 Z2958 60),Z6894,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,(R Z4615 u126 126),(R Z7680 u88 88),Z556⟩,⟨(R u84 Z1441 84),Z5436,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6302 u80 80) u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7069 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4962,Z7820,(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5580 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6614,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3614,(R Z7200 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4091 u103 103),(R (R Z7430 u80 80) u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1070 93),(R Z5114 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,(R (R Z5752 u126 126) u127 127),Z1973,Z1973⟩,⟨Z2770,(R (R Z6820 u35 35) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4434,Z7559,(R u65 Z441 65)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2199,Z6008,Z2199,Z2199⟩,⟨Z3045,(R Z6941 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z573,(R Z4672 u127 127),Z7725,Z573⟩,⟨(R u29 Z1483 29),(R Z5464 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,Z7100,Z3432,Z3432⟩⟩,⟨⟨(R u8 Z779 8),(R Z4989 u126 126),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6721,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3679,(R Z7257 u35 35),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3739,Z7329,(R u65 Z32 65)⟩,⟨Z883,Z5025,Z883,Z883⟩,⟨(R (R Z1814 u100 100) u103 103),Z5658,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2556 113),Z6746,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4155,(R (R Z7455 u35 35) u80 80),(R Z297 u72 72)⟩,⟨(R Z1144 u88 88),Z5143,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2049 8),(R Z5805 u126 126),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6846,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z502,Z4519,(R Z7638 u88 88),Z502⟩,⟨Z1374,Z5281,Z1374,Z1374⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨(R u60 Z3067 60),(R Z6983 u35 35),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,Z4904,Z7761,Z599⟩,⟨(R u29 Z1504 29),(R Z5519 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z6474 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R Z7142 u35 35),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7364 u35 35),(R u65 Z67 65)⟩,⟨(R Z959 u20 20),(R Z5052 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6773,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4211,(R Z7476 u80 80),(R Z352 u103 103)⟩,⟨Z1193,(R (R Z5171 u103 103) u127 127),Z1193,Z1193⟩,⟨Z2151,(R Z5849 u127 127),Z2151,Z2151⟩,⟨Z2878,Z6867,Z2878,Z2878⟩⟩,⟨⟨Z539,(R Z4552 u127 127),(R (R Z7658 u35 35) u88 88),Z539⟩,⟨Z1410,(R Z5308 u126 126),Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6194,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 Z3266 64),Z7028,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4929 u103 103),(R Z7792 u35 35),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5551 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z6570 u35 35),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3563,Z7177,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R Z7409 u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z5090,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1956,(R Z5728 u103 103),Z1956,Z1956⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z369 8),Z4379,Z7514,(R u8 Z369 8)⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨Z2982,(R Z6905 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z561,(R Z4635 u103 103),(R Z7697 u35 35),Z561⟩,⟨(R u84 Z1447 84),(R Z5441 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2300 45),(R Z6312 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3333,(R (R Z7073 u35 35) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z745,Z4968,Z7834,Z745⟩,⟨(R u64 Z1624 64),Z5591,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),Z6654,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3633,(R (R Z7229 u35 35) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4116 u126 126),(R (R Z7435 u35 35) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,(R (R (R Z5766 u100 100) u103 103) u126 126),Z1987,Z1987⟩,⟨(R Z2781 u126 126),(R Z6824 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,(R Z4462 u126 126),(R Z7571 u88 88),Z459⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z6948,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z577,(R Z4690 u127 127),(R Z7735 u35 35),Z577⟩,⟨(R u93 Z1487 93),Z5474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6416 u35 35),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7110 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u8 Z785 8),Z4997,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6725,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3684,Z7267,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7285,(R u65 Z21 65)⟩,⟨(R u8 Z791 8),Z5007,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1737,(R Z5637 u127 127),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z6733 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4124,(R Z7441 u80 80),(R u8 Z262 8)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨(R Z2002 u35 35),(R (R Z5777 u100 100) u126 126),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2787,Z6831,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4471,(R Z7598 u35 35),Z483⟩,⟨Z1349,(R Z5257 u127 127),Z1349,Z1349⟩,⟨Z2218,Z6060,Z2218,Z2218⟩,⟨(R u60 Z3056 60),Z6966,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z582,(R Z4704 u126 126),Z7742,Z582⟩,⟨(R u93 Z1492 93),Z5490,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6452 u88 88),Z2329,Z2329⟩,⟨Z3458,(R Z7119 u35 35),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7341 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z920 84),(R Z5032 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1831,(R (R Z5671 u100 100) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z6755 u35 35),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4183 u126 126),(R Z7461 u80 80),(R u8 Z308 8)⟩,⟨Z1149,(R (R Z5149 u100 100) u103 103),Z1149,Z1149⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5816 u126 126) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2847,(R Z6853 u35 35),Z2847,Z2847⟩⟩,⟨⟨Z508,Z4528,(R Z7646 u88 88),Z508⟩,⟨Z1388,(R Z5287 u103 103),Z1388,Z1388⟩,⟨Z2240,Z6140,Z2240,Z2240⟩,⟨(R u60 Z3072 60),(R Z7001 u35 35),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z607,Z4912,(R Z7773 u35 35),Z607⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z6512,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,Z7149,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z7374,Z87⟩,⟨(R u84 Z970 84),Z5060,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1920 u103 103),(R Z5701 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2645 60),(R Z6782 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z358 8),Z4240,(R Z7486 u80 80),(R u8 Z358 8)⟩,⟨(R Z1199 u88 88),(R Z5181 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R Z5859 u127 127),Z2159,Z2159⟩,⟨(R (R Z2892 u88 88) u128 128),Z6881,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4583 u100 100) u126 126),(R Z7665 u88 88),Z546⟩,⟨(R u60 Z1417 60),(R Z5423 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6238,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7045,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z693,Z4952,Z7800,Z693⟩,⟨(R u29 Z1568 29),(R (R Z5564 u103 103) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2449 64),(R Z6586 u35 35),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3574,(R Z7191 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R (R Z7423 u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5100 u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1963,(R Z5737 u127 127),Z1963,Z1963⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z375 8),(R Z4415 u126 126),(R Z7534 u35 35),(R u8 Z375 8)⟩,⟨(R u93 Z1292 93),Z5229,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,Z5988,Z2183,Z2183⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6934 u80 80) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z566,(R (R Z4647 u103 103) u127 127),(R Z7703 u35 35),Z566⟩,⟨(R Z1462 u124 124),(R Z5453 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R Z6326 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R Z7078 u80 80),Z3392,Z3392⟩⟩,⟨⟨Z767,Z4975,Z767,Z767⟩,⟨(R (R Z1654 u88 88) u128 128),Z5603,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,(R Z7235 u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7299 u80 80),(R u65 Z25 65)⟩,⟨(R u8 Z797 8),(R (R Z5013 u100 100) u103 103),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1760 u100 100),(R Z5646 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2549 113),Z6738,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,Z4138,(R Z7446 u80 80),Z282⟩,⟨Z1119,Z5132,Z1119,Z1119⟩,⟨(R u8 Z2034 8),(R (R Z5784 u100 100) u126 126),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2807,Z6837,Z2807,Z2807⟩⟩,⟨⟨Z491,(R Z4506 u126 126),Z7613,Z491⟩,⟨Z1356,Z5263,Z1356,Z1356⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R u60 Z3060 60),(R Z6974 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z586,(R Z4714 u126 126),Z7746,Z586⟩,⟨(R u93 Z1497 93),(R Z5501 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),(R (R Z6460 u35 35) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z7130,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7353 u35 35),(R u1 Z44 1)⟩,⟨(R u84 Z925 84),(R Z5040 u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1835,(R Z5680 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,(R Z4188 u127 127),(R Z7465 u80 80),Z340⟩,⟨Z1158,(R Z5157 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2116 109),(R (R Z5827 u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2854 64),Z6858,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z512,Z4536,(R Z7650 u88 88),Z512⟩,⟨Z1396,(R Z5296 u126 126),Z1396,Z1396⟩,⟨(R u60 Z2245 60),Z6150,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7006 u35 35),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4919 u126 126),(R Z7778 u35 35),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5534 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R Z6534 u35 35),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3536,Z7154,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,Z7390,(R u1 Z91 1)⟩,⟨Z988,(R Z5065 u103 103),Z988,Z988⟩,⟨Z1943,(R (R Z5715 u100 100) u126 126),Z1943,Z1943⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6786 u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4251 u127 127),(R (R Z7503 u35 35) u88 88),(R u8 Z362 8)⟩,⟨Z1205,(R Z5188 u126 126),Z1205,Z1205⟩,⟨Z2165,(R (R Z5868 u126 126) u127 127),Z2165,Z2165⟩,⟨(R u113 Z2934 113),Z6891,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,(R Z4591 u103 103),(R Z7670 u88 88),Z551⟩,⟨(R u60 Z1429 60),(R Z5429 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2281,Z6272,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7065,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4958 u103 103),Z7810,(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5575 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,Z6606,Z2472,Z2472⟩,⟨Z3594,(R Z7195 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4083 u100 100),(R (R Z7427 u80 80) u88 88),(R Z165 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5106,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1969,(R Z5746 u127 127),Z1969,Z1969⟩,⟨Z2760,Z6815,Z2760,Z2760⟩⟩,⟨⟨Z406,Z4426,Z7544,Z406⟩,⟨Z1307,(R Z5234 u127 127),Z1307,Z1307⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨(R u60 Z3009 60),(R Z6938 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z570,(R Z4667 u126 126),Z7716,Z570⟩,⟨(R u29 Z1474 29),Z5460,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z6354 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,Z7087,Z3399,Z3399⟩⟩,⟨⟨(R Z774 u80 80),Z4980,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5615 u100 100) u126 126),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6716 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3674,Z7245,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7305 u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5019 u100 100) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,(R Z5655 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6743,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4151 u100 100),(R Z7451 u80 80),(R Z294 u72 72)⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨(R u8 Z2043 8),(R (R Z5795 u103 103) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6842,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z498,(R Z4512 u127 127),(R Z7633 u88 88),Z498⟩,⟨Z1360,(R (R Z5275 u100 100) u126 126),Z1360,Z1360⟩,⟨Z2230,(R Z6110 u80 80),Z2230,Z2230⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6978 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z593,(R (R Z4730 u126 126) u127 127),Z7752,Z593⟩,⟨(R u29 Z1501 29),(R (R Z5508 u126 126) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z6468 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R Z7137 u35 35),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7359,(R u65 Z64 65)⟩,⟨Z936,Z5047,Z936,Z936⟩,⟨(R Z1839 u35 35),(R (R Z5686 u103 103) u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2612 113),Z6769,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4203,(R Z7472 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1172,(R Z5164 u127 127),Z1172,Z1172⟩,⟨Z2133,(R (R (R Z5837 u103 103) u126 126) u127 127),Z2133,Z2133⟩,⟨Z2867,Z6863,Z2867,Z2867⟩⟩,⟨⟨Z522,(R Z4548 u126 126),(R (R Z7655 u35 35) u88 88),Z522⟩,⟨Z1407,(R Z5302 u127 127),Z1407,Z1407⟩,⟨(R u60 Z2250 60),(R Z6174 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 Z3216 64),Z7017,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4926,(R Z7785 u35 35),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5541 u127 127),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6546,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3543,Z7170,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R Z7403 u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),(R Z5071 u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1951,(R Z5723 u126 126),Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R Z6790 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4362 u126 126),(R Z7509 u88 88),(R u8 Z366 8)⟩,⟨(R u8 Z1217 8),Z5210,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2174,Z5958,Z2174,Z2174⟩,⟨(R u60 Z2959 60),Z6896,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,(R Z4616 u126 126),(R Z7683 u88 88),Z557⟩,⟨Z1442,Z5437,Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z6303 u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R (R Z7070 u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z722,(R Z4964 u126 126),Z7821,Z722⟩,⟨(R Z1604 u127 127),(R Z5583 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6630,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3617,(R Z7203 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z4095,(R (R Z7431 u80 80) u88 88),Z194⟩,⟨(R u93 Z1076 93),Z5115,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R (R Z5759 u100 100) u126 126),Z1975,Z1975⟩,⟨Z2773,(R Z6821 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z4442,(R Z7568 u88 88),(R u65 Z446 65)⟩,⟨Z1327,(R Z5245 u126 126),Z1327,Z1327⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6943 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,(R Z4686 u126 126),Z7730,Z574⟩,⟨(R u93 Z1484 93),(R (R Z5471 u100 100) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z6368 u35 35),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R Z7107 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u8 Z782 8),(R Z4990 u127 127),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5621,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6722 u35 35),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,(R Z7258 u35 35),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7334 u35 35) u88 88),(R u65 Z34 65)⟩,⟨(R Z905 u20 20),(R Z5027 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1815 u100 100),(R Z5661 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,(R Z4159 u103 103),(R (R Z7456 u35 35) u80 80),Z298⟩,⟨(R Z1145 u88 88),Z5144,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2050 8),(R Z5806 u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6848 u35 35),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z503,Z4520,(R Z7640 u88 88),Z503⟩,⟨Z1376,(R Z5283 u126 126),Z1376,Z1376⟩,⟨Z2236,(R Z6122 u88 88),Z2236,Z2236⟩,⟨(R u60 Z3068 60),Z6987,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z600,Z4906,(R Z7769 u35 35),Z600⟩,⟨(R u29 Z1505 29),(R Z5520 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6484 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R Z7143 u35 35),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7367 u35 35),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),(R Z5053 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1873 45),Z5694,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4215 u100 100),(R Z7477 u80 80),(R u8 Z354 8)⟩,⟨(R Z1195 u88 88),Z5173,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R (R Z5852 u126 126) u127 127),Z2152,Z2152⟩,⟨(R (R Z2888 u88 88) u128 128),Z6869,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z541,(R Z4555 u100 100),(R Z7660 u88 88),Z541⟩,⟨Z1411,(R Z5309 u127 127),Z1411,Z1411⟩,⟨(R u60 Z2256 60),(R Z6200 u35 35),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 Z3267 64),Z7029,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4932,(R Z7794 u35 35),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5559 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6576 u35 35),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z7181,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R (R Z7411 u80 80) u88 88),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z5091,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1957,(R (R Z5730 u103 103) u126 126),Z1957,Z1957⟩,⟨Z2734,Z6796,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z370 8),(R Z4392 u103 103),Z7517,(R u8 Z370 8)⟩,⟨(R u29 Z1255 29),(R Z5220 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R Z5970 u80 80),Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),Z6914,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z562,(R Z4636 u103 103),(R Z7698 u35 35),Z562⟩,⟨(R u84 Z1450 84),(R Z5442 u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),(R (R Z6314 u35 35) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R Z7074 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z746,Z4970,Z7835,Z746⟩,⟨(R u64 Z1625 64),Z5593,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2495 49),Z6656,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3639,(R Z7230 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4118 u127 127),(R Z7436 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z5120,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1998 u35 35),(R (R (R Z5767 u100 100) u103 103) u127 127),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2782 u126 126),(R Z6825 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z471,(R Z4463 u126 126),(R Z7575 u88 88),Z471⟩,⟨Z1342,(R Z5250 u103 103),Z1342,Z1342⟩,⟨(R Z2213 u35 35),(R Z6042 u80 80),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6950 u35 35),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z578,(R Z4691 u127 127),(R Z7736 u35 35),Z578⟩,⟨(R u93 Z1488 93),(R Z5479 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7111 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u8 Z786 8),Z4998,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1712,(R (R Z5630 u103 103) u126 126),Z1712,Z1712⟩,⟨Z2522,Z6726,Z2522,Z2522⟩,⟨Z3688,Z7269,Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29769 ok29769)
