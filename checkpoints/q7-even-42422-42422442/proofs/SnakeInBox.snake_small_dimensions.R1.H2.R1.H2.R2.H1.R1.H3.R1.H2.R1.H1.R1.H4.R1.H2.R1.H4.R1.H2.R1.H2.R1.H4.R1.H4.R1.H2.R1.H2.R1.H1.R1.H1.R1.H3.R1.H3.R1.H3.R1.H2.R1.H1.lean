import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798700558169410289718) (lf 129753513033766) (lf 57349)) (node (lf 29140078370853) (lf 1008913530189774888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548467) (lf 123155906297886) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 10403102742) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 2751537159) (lf 3408153) (lf 8560118002699601379364) (lf 2751537159)) (node (lf 128105521160357) (lf 109962102161480) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 1008900880974069804) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 129751499767816) (lf 14832804045) (lf 14832804045))) (node (node (lf 18253725708) (lf 3342661) (lf 1044949476047650886) (lf 18253725708)) (node (lf 131403384938639) (lf 6346391613663047041048) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 98963563331636) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 108861046964236) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026202252887867526) (lf 3195253) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 138548666662936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 13690847308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016824868412175078228012) (lf 8560027921910960783380) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1335443) (lf 139104597410012) (lf 13960249412) (lf 1335443)) (node (lf 8412526037914533249156) (lf 11543085091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499765) (lf 7527091329569755938856) (lf 499765) (lf 499765)) (node (lf 119311441764505) (lf 1048699) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 900812293645844612) (lf 3227941) (lf 936856485773213734) (lf 900812293645844612)) (node (lf 15772016811) (lf 112157702848579) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 8264952088618760306734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297))) (node (node (lf 5704458261) (lf 3440975) (lf 129756331769964) (lf 5704458261)) (node (lf 16308936883) (lf 7822194189957278826520) (lf 16308936883) (lf 16308936883)) (node (lf 59929625468997) (lf 918834384776822838) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927719) (lf 114358605578252) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573028832560988180) (lf 3383707) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 14362001486) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503521126143666995246) (lf 8707908119275567382548) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 15570960488) (lf 11074084997)) (node (lf 127005338427527) (lf 864790095440904244) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309023) (lf 9298167911833444024360) (lf 4228309023) (lf 4228309023)) (node (lf 1007709) (lf 1044942876092203076) (lf 1007709) (lf 1007709))) (node (node (lf 368653) (lf 3359023) (lf 7305793459875714990136) (lf 368653)) (node (lf 11611185293) (lf 1335374) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877))) (node (node (lf 7822230218758660702340) (lf 3293529) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 7379517368183718068248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960662733) (lf 12214730806) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282160193960349040712) (lf 130851414065166) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7969822186296669536392) (lf 1134990677303123992) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542185) (lf 7527091324072197799966) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834291348) (lf 138552827412566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 8560036930209727168534) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 135255768875116) (lf 2617434119)) (node (lf 57728185999369) (lf 12214362166) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806492703664705601592) (lf 100067101294636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1663131) (lf 6051207670890045292552) (lf 1663131) (lf 1663131))) (node (node (lf 5301723143) (lf 3391803) (lf 8560181070686570725444) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 123152819290147) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283))) (node (node (lf 87421443301511) (lf 3162467) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 8265060162915189489688) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322920488879339913230) (lf 117660629778496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040960235) (lf 8707908115977032499214) (lf 16040960235) (lf 16040960235))) (node (node (lf 105014031999119) (lf 1008913529518686238) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288604825) (lf 7896125284738862252062) (lf 106115288604825) (lf 106115288604825)) (node (lf 122610110881943) (lf 1098963530357309448) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576213) (lf 91270471270436) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1106053) (lf 16577781943) (lf 11141120038) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 864785697394393132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 138549069316126) (lf 1564843) (lf 1564843)) (node (lf 53332287348761) (lf 12349038648) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 2751668233) (lf 3440925) (lf 8560262117887677497380) (lf 2751668233)) (node (lf 15637749897) (lf 13423108168) (lf 15637749897) (lf 15637749897)) (node (lf 97926681115941660810297348) (lf 954857686519414828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 6125057697579801018376) (lf 6510338135) (lf 6510338135))) (node (node (lf 1543675923) (lf 3342663) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 12953444521) (lf 7895918115857467949080) (lf 12953444521) (lf 12953444521)) (node (lf 8560226109437932765320) (lf 9298113875234985246772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 756691604051656734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 954875278705459276) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 7969822183543728963604) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 872488965) (lf 1139544861982818492) (lf 134153572876356) (lf 872488965)) (node (lf 30239724199943) (lf 1135001675037114412) (lf 30239724199943) (lf 30239724199943)) (node (lf 1024061) (lf 109962437656616) (lf 1024061) (lf 1024061)) (node (lf 123709622493385) (lf 891802896575283236) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1138699) (lf 3162407) (lf 7969885243834116915238) (lf 1138699)) (node (lf 59926403964965) (lf 13690830915) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834057990151) (lf 7822239238048180518958) (lf 47834057990151) (lf 47834057990151)) (node (lf 12987084341976450695256) (lf 747672313524437000) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 5704687637) (lf 3391829) (lf 8781695132953935151192) (lf 5704687637)) (node (lf 1482805) (lf 94568200896536) (lf 1482805) (lf 1482805)) (node (lf 12249052438445024641036) (lf 112162400469046) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040927463) (lf 9003074034455920082956) (lf 16040927463) (lf 16040927463))) (node (node (lf 101715094462613) (lf 864780748853870616) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 917582) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 107762206408726) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 16510484598) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 954870335466537012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 7822203208151649861676) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 1044953871208480856) (lf 680011) (lf 680011))) (node (node (lf 112711552835723) (lf 3522863) (lf 8560181064089500958776) (lf 112711552835723)) (node (lf 15906218125) (lf 963886874261880899) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745223) (lf 11677581358) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 7969885227341442498568) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025331) (lf 100065759117336) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886822541) (lf 918839884616663104) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960348811304) (lf 6125057700878335901710) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1269907) (lf 819744752982736926) (lf 1269907) (lf 1269907)) (node (lf 11511025036863824265240) (lf 819742001116659742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426915254295) (lf 16912449648) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 9076626829067826954262) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 135256305746036) (lf 10134560903)) (node (lf 92919941079177) (lf 918841539252813888) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575609) (lf 8265006130714777223212) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 7969669054559328321544) (lf 6510321741) (lf 6510321741))) (node (node (lf 43433863536651) (lf 3375425) (lf 891820486949388356) (lf 43433863536651)) (node (lf 16040452267) (lf 15033720928) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 105565196386356) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1107960283714732040) (lf 1876069) (lf 1876069))) (node (node (lf 118207768879239) (lf 3178857) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 963853888912998424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034097864) (lf 12885819456) (lf 15034097864) (lf 15034097864)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787))) (node (node (lf 999903581552459926) (lf 10940039198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495894168) (lf 9298077834343338311710) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804116164807) (lf 828747552983023628) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 13959987236) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1597573) (lf 1007731) (lf 118759604551736) (lf 1597573)) (node (lf 99517145063557) (lf 918841537910636588) (lf 99517145063557) (lf 99517145063557)) (node (lf 1400987) (lf 94569274638376) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 14496784472) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 7231952430489609371686) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 112155421147203) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 963864885774172204) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 8560027915313891016712) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161191059) (lf 3375437) (lf 9076843028238220197958) (lf 14161191059)) (node (lf 12886327464) (lf 6715371531134182948888) (lf 12886327464) (lf 12886327464)) (node (lf 1663051) (lf 12080513076) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 9396289548) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346057) (lf 3187075) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 117661435084876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135037413930598604) (lf 7305793440084505690132) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1409392645) (lf 16510730430) (lf 118760544075846) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 954870335063883822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 9298077839840896450600) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 882796796832153638) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476787339) (lf 3326247) (lf 1062963872409681958) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 116561319460942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 8560117987306438590472) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117110136283283) (lf 3359063) (lf 9003074085033454960744) (lf 117110136283283)) (node (lf 64324987412501) (lf 7895990173451506008088) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082885) (lf 12214452278) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527))) (node (node (lf 119309428007063) (lf 107212584894488) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171752) (lf 127553416003606) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 130856380121176) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 12080144436) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564855) (lf 7527082324569524437036) (lf 1564855) (lf 1564855)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643))) (node (node (lf 918828891447050372) (lf 3359031) (lf 1062963873617641528) (lf 918828891447050372)) (node (lf 1433647) (lf 14227767363) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 9298113871936450363438) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 972891877848842248) (lf 1876163) (lf 1876163))) (node (node (lf 47830836371475) (lf 3318163) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 105560633098304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 9002758783581515202574) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 156136825651220) (lf 918823944785068062) (lf 156136825651220) (lf 156136825651220)) (node (lf 101717107974313) (lf 7822284265248361283614) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151126) (lf 738675560167014408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 8560181045397803286550) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 7231871364596804927524) (lf 11208351879)) (node (lf 15637749927) (lf 105560633008192) (lf 15637749927) (lf 15637749927)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 90169080578056) (lf 8389369941) (lf 8389369941))) (node (node (lf 783713206178758790) (lf 3506497) (lf 1098992671441977412) (lf 783713206178758790)) (node (lf 12819226767) (lf 1335408) (lf 12819226767) (lf 12819226767)) (node (lf 119311039013061) (lf 7822338320538517733428) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 7231790286609372577804) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782145171) (lf 3342697) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7896161310237346398232) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 13422411848) (lf 7718232147) (lf 7718232147)) (node (lf 59930564993069) (lf 127553281785876) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 319523) (lf 1134993975838007326) (lf 319523) (lf 319523)) (node (lf 499755) (lf 10603839518) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 135250937036836) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1597575) (lf 114852675792889672658419772) (lf 134152767569976) (lf 1597575)) (node (lf 125906229436549) (lf 1008913530458210348) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575917) (lf 8264925063722461151272) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438467608) (lf 16375832692) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110511187370117) (lf 3490079) (lf 8707691956389057855526) (lf 110511187370117)) (node (lf 11745468587) (lf 963882476215304259) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 9298167914032467279916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321375) (lf 6789149491433807593480) (lf 15101321375) (lf 15101321375))) (node (node (lf 1220629) (lf 3490125) (lf 118761215492184) (lf 1220629)) (node (lf 7717953587) (lf 6641602569237720039448) (lf 7717953587) (lf 7717953587)) (node (lf 13758980235) (lf 864791189248278582) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 8707745985290935238668) (lf 7047274567) (lf 7047274567))) (node (node (lf 48932092846101) (lf 3441021) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 13691125836) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135037413527748780) (lf 8781541973183208931348) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630683653) (lf 70926889525345) (lf 134153707094086) (lf 4630683653)) (node (lf 127005338443943) (lf 11678277678) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592311) (lf 116559507521576) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 1044926383417786406) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 106507) (lf 3375405) (lf 8707836071577133973542) (lf 106507)) (node (lf 11611234445) (lf 10939662414) (lf 11611234445) (lf 11611234445)) (node (lf 963880284776317062) (lf 109962840309806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709958095064) (lf 7305793433487435923464) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 117110136283269) (lf 3539287) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864341) (lf 7527082313574408159256) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 13959806990) (lf 16577781927) (lf 16577781927))) (node (node (lf 119309428007049) (lf 10939990040) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 8264952079822667284510) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 1008923971792142422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 10067378198) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 129757942218856) (lf 2617319431)) (node (lf 57727112241161) (lf 954870335600754742) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 936830095480487944) (lf 1827019) (lf 1827019))) (node (node (lf 2080497675) (lf 3178809) (lf 8707908139066776682552) (lf 2080497675)) (node (lf 61026049777679) (lf 14362632278) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101460469257547055112) (lf 123156980039726) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892547) (lf 114358337142792) (lf 1892547) (lf 1892547))) (node (node (lf 84023517546404981246148614) (lf 3473761) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 9298023787849274884120) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879339946054) (lf 954868681635692608) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 128108541313192) (lf 1071971070053826574) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1288063580368977934) (lf 86866653634590) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 101717107875993) (lf 9298023791147809767454) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441748167) (lf 891797947497889800) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 8707836062781040951318) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13356032135) (lf 3162391) (lf 8707610890496253411364) (lf 13356032135)) (node (lf 12416524453) (lf 12885450816) (lf 12416524453) (lf 12416524453)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 1024093) (lf 108860778528776) (lf 1024093) (lf 1024093))) (node (node (lf 95668115988614) (lf 3195205) (lf 972885280242204740) (lf 95668115988614)) (node (lf 131403384971431) (lf 16912769148) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502109321) (lf 112162266251316) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517))) (node (node (lf 118209782145159) (lf 3408241) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 9298122867041077215256) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 13422690376) (lf 14295916691) (lf 14295916691)) (node (lf 62129722466349) (lf 9933160468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1368227) (lf 878297596123529256) (lf 1368227) (lf 1368227)) (node (lf 1007679) (lf 8265105202209998159902) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 10403086356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 108862791794726) (lf 1135041811574325428) (lf 1135041811574325428)))))) (node (node (node (node (node (lf 286727) (lf 16577880279) (lf 130853024677926) (lf 286727)) (node (lf 29140078338053) (lf 11275624488) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548459) (lf 9298167906335885885470) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 11007123492) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 4899020807) (lf 3424537) (lf 8707691955289546227748) (lf 4899020807)) (node (lf 128104447385737) (lf 109964249645128) (lf 128104447385737) (lf 128104447385737)) (node (lf 55531042086981) (lf 94565516820524) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353237) (lf 134149546344456) (lf 16980353237) (lf 16980353237))) (node (node (lf 18253725704) (lf 3162439) (lf 1062963874557165638) (lf 18253725704)) (node (lf 8781505959233624260750) (lf 6420178589958019465240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 12080234548) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 13959790604) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900678) (lf 3277173) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 6346436652957855711262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1135019264605536332) (lf 1744981) (lf 1744981)) (node (lf 139104127639757) (lf 7305658332095684329492) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1597587) (lf 139104597409980) (lf 118760409858116) (lf 1597587)) (node (lf 8412526040113556504708) (lf 11544059948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 819747496393097256) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509769) (lf 747687708499165220) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 9002893904764476096550) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 112163273179212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 98967723868206) (lf 1630279) (lf 1630279)) (node (lf 70925010329689) (lf 8707610875103090622472) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 46732801155093) (lf 3457359) (lf 130855843397742) (lf 46732801155093)) (node (lf 12282388627) (lf 7895981166252251250712) (lf 12282388627) (lf 12282388627)) (node (lf 51132458639373) (lf 7822338321638029361206) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798663) (lf 8707836057283482812428) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330573028832560988168) (lf 116561319460899) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802505322663) (lf 774706004842872862) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 123152819290190) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040943791) (lf 90170020102166) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 15839395948) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 878307492533633076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 11275206696) (lf 4228243487) (lf 4228243487)) (node (lf 778323) (lf 972886381565771846) (lf 778323) (lf 778323))) (node (node (lf 630797) (lf 3408175) (lf 936856486981173304) (lf 630797)) (node (lf 15906218149) (lf 639043) (lf 15906218149) (lf 15906218149)) (node (lf 48933166964805) (lf 963865983540903982) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 9076680864566774104072) (lf 942181) (lf 942181))) (node (node (lf 954862087049461892) (lf 3342681) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 819738700300075032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 138550679928886) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040680) (lf 134149948997646) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 972878684850667656) (lf 756694358199435294) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953542169) (lf 819741998834958366) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 15033303136) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 7305739397988488773654) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 15838740588) (lf 4764917767)) (node (lf 10920940896786378424328) (lf 1135007172595253302) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441222253865320508) (lf 7527136367765052981292) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 999920077649821850) (lf 6124994647185017716744) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3154370575) (lf 3506491) (lf 8707755023276515573828) (lf 3154370575)) (node (lf 11142328850567594819598) (lf 123152819290179) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 100067638165556) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 9076842994153359736840) (lf 1990851) (lf 1990851))) (node (node (lf 100615985504407) (lf 3195235) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 918817894384107544) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1008911877164236864) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726091) (lf 1071934785230585870) (lf 15906726091) (lf 15906726091))) (node (node (lf 122606218043535) (lf 89620801781790) (lf 122606218043535) (lf 122606218043535)) (node (lf 864792845495992488) (lf 8265060166213724373022) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415303) (lf 1107970729612066824) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 101166076067876) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138821) (lf 16577650871) (lf 107764488110136) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 864785690951942188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 7527046293573482151976) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 13154607172) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 4899151881) (lf 3473693) (lf 8707836070477622345764) (lf 4899151881)) (node (lf 128105521160329) (lf 13422362691) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 116559775957036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338127) (lf 6789140484234552836104) (lf 6510338127) (lf 6510338127))) (node (node (lf 10109185075051545919507) (lf 3375433) (lf 8707836089169320017990) (lf 10109185075051545919507)) (node (lf 12953428137) (lf 711652311524687896) (lf 12953428137) (lf 12953428137)) (node (lf 8560262138234951729288) (lf 117659824472116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759301653) (lf 3277175) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 756691606333358110) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 8560117993903508357140) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1409359877) (lf 16577847519) (lf 135253084520516) (lf 1409359877)) (node (lf 56628540203047) (lf 1135014320024813612) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 7822338313941447966760) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493337) (lf 972867689868099620) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1006739467) (lf 3211559) (lf 8560181054193896308774) (lf 1006739467)) (node (lf 59926403915789) (lf 13691805772) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630151012359) (lf 7896026214343152943150) (lf 56630151012359) (lf 56630151012359)) (node (lf 1585337444088922204) (lf 7231952413996934955016) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 83418980840614172431630340) (lf 3424597) (lf 9076843038133824847960) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 9297933715856727310360) (lf 31339638579237) (lf 31339638579237)) (node (lf 12249124496039062568972) (lf 9298077847537477845046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375))) (node (node (lf 119307280507029) (lf 878307490654584856) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 7895990176750040891422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 138546787516494) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202605) (lf 108861718052886) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 1704064) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 963869282075697204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581247) (lf 7895990184446622285868) (lf 1581247) (lf 1581247)) (node (lf 1007699) (lf 76974940848136) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835717) (lf 3277107) (lf 9076689898154307928120) (lf 112711552835717)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 1135002771931119662) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581))) (node (node (lf 47830836387863) (lf 3473755) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 9297978751853001097240) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960214593576) (lf 8560027918612425900046) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1269899) (lf 864780749256523806) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617518104) (lf 100066161770526) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 828744803398647830) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 16375611508) (lf 11208302727)) (node (lf 128104447402149) (lf 105564055650368) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953559225) (lf 864785693971841068) (lf 12953559225) (lf 12953559225)) (node (lf 8389402717) (lf 8559964864919107715080) (lf 8389402717) (lf 8389402717))) (node (node (lf 43433863667727) (lf 3408193) (lf 972891881875374148) (lf 43433863667727)) (node (lf 12819226791) (lf 15033172035) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 7896107282434980642868) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 78074720927756) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782161559) (lf 3211625) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 83570400542744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1135012667536048192) (lf 5839167571) (lf 5839167571)) (node (lf 1071986469458493610) (lf 108861583835156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 999903581552459918) (lf 10603749406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845361676440) (lf 963857187447881758) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 118211661586583) (lf 114359612309516) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 118758262374436) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1138823) (lf 1007723) (lf 127555697705016) (lf 1138823)) (node (lf 125906229469349) (lf 94568939372588) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295240175770) (lf 9297933724652820332584) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287234073) (lf 15570526312) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325703) (lf 3408159) (lf 936849888703348774) (lf 92919001325703)) (node (lf 3154468875) (lf 112163272900684) (lf 3154468875) (lf 3154468875)) (node (lf 117111478853765) (lf 117659287601196) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 8707601867903835865096) (lf 6375989279) (lf 6375989279))) (node (node (lf 12013723795) (lf 3391821) (lf 1044943973791891526) (lf 12013723795)) (node (lf 12886311080) (lf 7379454317788934766616) (lf 12886311080) (lf 12886311080)) (node (lf 5302231115) (lf 1135006070466281524) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 7231871351402665394188) (lf 1892455) (lf 1892455))) (node (node (lf 48932092846103) (lf 3219847) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505339063) (lf 6715389548831227346974) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1008918474234003532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135037413930598572) (lf 936857584076898324) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 2483134469) (lf 16510599358) (lf 127556637229126) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 1008901984982138926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091061) (lf 11274928168) (lf 16980091061) (lf 16980091061)) (node (lf 8265118743802991411352) (lf 891803996086911014) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13624270987) (lf 3424553) (lf 1098992669428711462) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 117653516173379) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 98531217821735768159698950) (lf 864786791201767470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890961617) (lf 8707691939896383438856) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538930286629) (lf 783709905562746904) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323595) (lf 1135007169977630774) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 101164599672846) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094446217) (lf 954852741401444376) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 9297942726354516951070) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 9298167936022699835476) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657395039200723052) (lf 129752439291926) (lf 1657395039200723052) (lf 1657395039200723052)))) (node (node (node (lf 1105927) (lf 3326211) (lf 134154915053656) (lf 1105927)) (node (lf 57727112241189) (lf 13087703092) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 1810635) (lf 6124958618387998687240) (lf 1810635) (lf 1810635))) (node (node (lf 112161729912970) (lf 3408183) (lf 1071971072872398904) (lf 112161729912970)) (node (lf 25841409253391) (lf 14228676692) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 963865985285799982) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 1044949471886901256) (lf 1876131) (lf 1876131))) (node (node (lf 47830836371463) (lf 3375457) (lf 47830836371463) (lf 47830836371463)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 12885540928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108541542568) (lf 936849887092736014) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 156136825651212) (lf 918821190502998046) (lf 156136825651212) (lf 156136825651212)) (node (lf 101717107974297) (lf 8265006123018195828766) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511405016791359471638) (lf 747682759421771784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 64329148440629) (lf 972891878788366358) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13355835527) (lf 3358995) (lf 7305658340891777351716) (lf 13355835527)) (node (lf 101716168335497) (lf 107215269527616) (lf 101716168335497) (lf 101716168335497)) (node (lf 581699) (lf 109962706092076) (lf 581699) (lf 581699)) (node (lf 761941) (lf 91268592222216) (lf 761941) (lf 761941))) (node (node (lf 86871016292486) (lf 3522881) (lf 114362363674692) (lf 86871016292486)) (node (lf 16040583343) (lf 917571) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035269) (lf 7896125296833490157620) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 9002677717688710758412) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985488007) (lf 3244397) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 116558433779736) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151123) (lf 116561655005256) (lf 5839151123) (lf 5839151123)) (node (lf 68727060930661) (lf 129752305074196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 352291) (lf 1135014319085289502) (lf 352291) (lf 352291)) (node (lf 1007677) (lf 1134993975838097438) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 828747553117241358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 11006902308) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1204363) (lf 114852675792889672658288700) (lf 135252279214136) (lf 1204363)) (node (lf 6641602578041397330052) (lf 94568939651116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532541) (lf 95668786282536) (lf 532541) (lf 532541)) (node (lf 12691792317210304249880) (lf 16510050422) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110512261243017) (lf 3522847) (lf 9002839861568947552294) (lf 110512261243017)) (node (lf 11611234443) (lf 1008918477656555596) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 11543642156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827031) (lf 7231871349203642138632) (lf 1827031) (lf 1827031))) (node (node (lf 3556941843) (lf 3539277) (lf 1062977069367787624) (lf 3556941843)) (node (lf 92487031301390908245950482) (lf 6715389545532692463640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1053954476615417994) (lf 8265006136212335362102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 7969885229540465754124) (lf 7047274535) (lf 7047274535))) (node (node (lf 48932092846089) (lf 3473789) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 774706002561171486) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 138552156323916) (lf 134704738771155) (lf 134704738771155)) (node (lf 1957999) (lf 1044949472692207636) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 70926889525313) (lf 135253218738246) (lf 4630814725)) (node (lf 127005875314855) (lf 11677491246) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592303) (lf 117659019165736) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 1044936279022436408) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 5167489035) (lf 3391789) (lf 8707908129171172032550) (lf 5167489035)) (node (lf 15906218155) (lf 7516831811) (lf 15906218155) (lf 15906218155)) (node (lf 1035937878814244998) (lf 7896125293534955274286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709958095056) (lf 936856483759947784) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 810731505810817156) (lf 3178841) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299813) (lf 7896017195049270280216) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510062301381) (lf 1008906379606097974) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 118756785979406) (lf 15503777959) (lf 15503777959))) (node (node (lf 828746454143238280) (lf 10201096216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 810734801861902366) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 123159664394326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 6125057705276382412822) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 134155988795496) (lf 4764803079)) (node (lf 31338833158153) (lf 1008913531129298998) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862583865) (lf 7527091331768779194412) (lf 70922862583865) (lf 70922862583865)) (node (lf 1826971) (lf 8707529810309797806088) (lf 1826971) (lf 1826971))) (node (node (lf 3154239499) (lf 3211577) (lf 1044936277210497080) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 14362001475) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12101532535098123517960) (lf 9298167915131978907694) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892515) (lf 8560262102494514708488) (lf 1892515) (lf 1892515))) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 109961363914776) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322848423038629232654) (lf 116561118134336) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 128108407095464) (lf 114358739795982) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1288081172555022350) (lf 954849988058832926) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288703145) (lf 8265042151815214858270) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415315) (lf 114359612276744) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781667380) (lf 972859991474765846) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 7305658333200028598407) (lf 3211543) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 13087801408) (lf 11342749833) (lf 11342749833)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 13959757832) (lf 15101305045) (lf 15101305045))) (node (node (lf 783713206178758790) (lf 3227973) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 131403384971407) (lf 16912449603) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 9298077846437966217268) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549))) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 123155503644696) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 138551887888456) (lf 16309215443) (lf 16309215443)) (node (lf 59930162339885) (lf 7231862348601457147924) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1400995) (lf 864783498371137576) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 963857189192777758) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 738675560972320788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 13960003622) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 548871) (lf 16577880247) (lf 134151559610406) (lf 548871)) (node (lf 55528894341157) (lf 13087604776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548443) (lf 10604118046) (lf 1548443) (lf 1548443)) (node (lf 48934106603545) (lf 11141341222) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 4899020805) (lf 3375389) (lf 9002839860469435924516) (lf 4899020805)) (node (lf 12416524425) (lf 963880277192015939) (lf 12416524425) (lf 12416524425)) (node (lf 97926681115943860034904130) (lf 11543363628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353229) (lf 135249057988616) (lf 16980353229) (lf 16980353229))) (node (node (lf 18253709320) (lf 3211591) (lf 1098992671576195142) (lf 18253709320)) (node (lf 11745468585) (lf 7084261376612771282968) (lf 11745468585) (lf 11745468585)) (node (lf 8560262142083443769540) (lf 1135006070466002996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 118756651761676) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551422750854) (lf 3309941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 6420223629252828135454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 7896161338824648720460) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639725) (lf 7231952420594004721684) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 7158066364012550996100) (lf 139104597278908) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 1368103) (lf 11543273516) (lf 1368103) (lf 1368103)) (node (lf 499757) (lf 100066832859176) (lf 499757) (lf 499757)) (node (lf 123709622509721) (lf 828752501791981604) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900812294652502150) (lf 3309861) (lf 9076680881059448520742) (lf 900812294652502150)) (node (lf 1417261) (lf 13690830883) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 7527091332868290822190) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450695256) (lf 9002758780282980319240) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 3556941829) (lf 3539279) (lf 134154378281076) (lf 3556941829)) (node (lf 16308953267) (lf 8264916047727113371672) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 972854493916626956) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330573028832560971784) (lf 810737553325326360) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007239381) (lf 15033172046) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 15973613678) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 98961281540148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575607) (lf 1134999473396514856) (lf 12953575607) (lf 12953575607)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315))) (node (node (lf 5167751181) (lf 3457327) (lf 936857586492817464) (lf 5167751181)) (node (lf 12684992653) (lf 1597518) (lf 12684992653) (lf 12684992653)) (node (lf 57729259987013) (lf 1008901980485697582) (lf 57729259987013) (lf 57729259987013)) (node (lf 827427) (lf 882780302345797640) (lf 827427) (lf 827427))) (node (node (lf 954862087250813060) (lf 3359067) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740197) (lf 7822239225953552613400) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 135249460641806) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 972878684850651272) (lf 774708756708950046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7822239229252087496734) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254343) (lf 1135030259722092640) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 936849887629606934) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 135255903092846) (lf 4765048839)) (node (lf 11342766245) (lf 918839888039215168) (lf 11342766245) (lf 11342766245)) (node (lf 1441222253865320504) (lf 7822284272944942678060) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525))) (node (node (lf 5301854223) (lf 3522875) (lf 9002902928456405270596) (lf 5301854223)) (node (lf 11745452199) (lf 123158389456992) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013063) (lf 7896071253637961613364) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 1044909888931430408) (lf 1990819) (lf 1990819))) (node (node (lf 118208171548823) (lf 3309923) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 112160387203096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027423944) (lf 123158187999296) (lf 14027423944) (lf 14027423944)) (node (lf 15906726059) (lf 82473304375316) (lf 15906726059) (lf 15906726059))) (node (node (lf 855771350710796430) (lf 107212987826206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 918821192918990878) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441649815) (lf 85221279006728) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 107763145932836) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204357) (lf 1112522164304265398) (lf 108863999754296) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 878307491996762156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 7895981175048344272936) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 13288824902) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 4899282953) (lf 3490077) (lf 8707908128071660404772) (lf 4899282953)) (node (lf 8560118005452542083208) (lf 13423370312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 9298113870836938735660) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338079) (lf 7231862342004387381256) (lf 6510338079) (lf 6510338079))) (node (node (lf 10134659219) (lf 3457353) (lf 9002983994349209714758) (lf 10134659219)) (node (lf 11678351528) (lf 86871619387416) (lf 11678351528) (lf 11678351528)) (node (lf 8560262142083443769480) (lf 1008905280094470196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 134149814779916) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346069) (lf 3342711) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 92369580261406) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307497500845) (lf 9002839851673342902292) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 16577847487) (lf 13154385988) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 810743601377476654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 8265060171711282511912) (lf 12953559213) (lf 12953559213)) (node (lf 119311307448473) (lf 1044925283906158628) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9597722763) (lf 3260711) (lf 972891879862108198) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 1135019264605519939) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98530627489893313900199942) (lf 8264961095818015064110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585337444088922200) (lf 936849886690082824) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 99516071190675) (lf 3473749) (lf 1044953869396541528) (lf 99516071190675)) (node (lf 29140480991253) (lf 7084333434206809341976) (lf 29140480991253) (lf 29140480991253)) (node (lf 12249124504285601153036) (lf 963870381587415094) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715094462601) (lf 918817891968114712) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 8264925058224903012382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 16912449614) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202601) (lf 13959872534) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 127557845188696) (lf 13221666949)) (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844770111562) (lf 8707493781512778776584) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 94567463469188) (lf 3391797) (lf 972891881070067768) (lf 94567463469188)) (node (lf 130303739076749) (lf 116561319690324) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349))) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573477) (lf 864774696573861912) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117504253868195217548) (lf 963875879145553984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608430249) (lf 8560036925811680657422) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 156134677839884) (lf 864777994370547742) (lf 156134677839884) (lf 156134677839884)) (node (lf 11511056563710483300376) (lf 7379562407478526738462) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038939215151174) (lf 698140414741495816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 936856484699471894) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 16509829238) (lf 13355786375)) (node (lf 12416524455) (lf 105558351306816) (lf 12416524455) (lf 12416524455)) (node (lf 106115624304824) (lf 105564659515436) (lf 106115624304824) (lf 106115624304824)) (node (lf 794717) (lf 8707538817509052563464) (lf 794717) (lf 794717))) (node (node (lf 96217938911371) (lf 3440961) (lf 1044949475913433156) (lf 96217938911371)) (node (lf 11745419407) (lf 15033983072) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 109963242962996) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 6051171644292049518604) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615985488019) (lf 3260777) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 10201186328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718215763) (lf 138551351017536) (lf 7718215763) (lf 7718215763)) (node (lf 1941613) (lf 13959856148) (lf 1941613) (lf 1941613))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516157) (lf 1008893184392675358) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 127554355527716) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 129754720993336) (lf 1204359)) (node (lf 99517413499013) (lf 954870334929666092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 783718699374067752) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438565912) (lf 15838961772) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 110511187370119) (lf 3440927) (lf 7969822193439333613606) (lf 110511187370119)) (node (lf 7181033515) (lf 954875276826345539) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 1008900882047959084) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321431) (lf 9002749773083725561864) (lf 15101321431) (lf 15101321431))) (node (node (lf 14161207443) (lf 3440973) (lf 1044953874765250648) (lf 14161207443)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (node (lf 99740291179273090748661770) (lf 138550545711156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 8707610877302113878028) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759285257) (lf 3391869) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 7084324430306089467934) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 123158993305676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1067481769849749676) (lf 7969885233938512265236) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630618117) (lf 15973728446) (lf 129755660517446) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 1134999473396236328) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627905638552) (lf 114360350629926) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7453250302387237781643) (lf 3162411) (lf 114360350408742) (lf 7453250302387237781643)) (node (lf 11068532865973856010252) (lf 123151745400899) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 118210990497927) (lf 105564793733166) (lf 118210990497927) (lf 118210990497927)) (node (lf 1013431976714764496) (lf 9002839845076273135624) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 95667712540696) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 116560447045686) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307280490633) (lf 963853888912908312) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 7527082316872943042590) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 14227996756) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657395039200723048) (lf 134150485868566) (lf 1657395039200723048) (lf 1657395039200723048)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 135254426697816) (lf 1006706695)) (node (lf 31338833174537) (lf 1135006070465912884) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564847) (lf 810742498443296812) (lf 1564847) (lf 1564847)) (node (lf 1810587) (lf 8559928836122088685576) (lf 1810587) (lf 1810587))) (node (node (lf 112161729912964) (lf 3424567) (lf 114361558368312) (lf 112161729912964)) (node (lf 34637770711055) (lf 1135023665269669972) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925351) (lf 1062963870396416008) (lf 1925351) (lf 1925351))) (node (node (lf 47832447049751) (lf 3408225) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859493557) (lf 864774698855563288) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898083468) (lf 1135012667535769664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1049465172316979368) (lf 972891878251495438) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1279072875734794252) (lf 918841536971112478) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115288719529) (lf 864777997390446622) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215052822) (lf 828747552714588168) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329300565) (lf 1062963871335940118) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11208417415) (lf 3522835) (lf 7969741127546529169444) (lf 11208417415)) (node (lf 128105521160359) (lf 12885426211) (lf 128105521160359) (lf 128105521160359)) (node (lf 614467) (lf 918828887218683948) (lf 614467) (lf 614467)) (node (lf 8389369933) (lf 101164197019656) (lf 8389369933) (lf 8389369933))) (node (node (lf 95667109314694) (lf 3547567) (lf 8560262135479863541828) (lf 95667109314694)) (node (lf 16040452239) (lf 1597552) (lf 16040452239) (lf 16040452239)) (node (lf 114912455598217) (lf 8265060178308352278580) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 82472767504396) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532423) (lf 3162479) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638441930791) (lf 963853890657894424) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 117661166649416) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930637) (lf 134150351650836) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 417827) (lf 774711505823563816) (lf 417827) (lf 417827)) (node (lf 516147) (lf 954849989938020382) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 114359612325902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 101166210285606) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335435) (lf 114852675792889672121417788) (lf 12349079608) (lf 1335435)) (node (lf 8412526040113757855906) (lf 94565516730412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389140541) (lf 7527082322370501181480) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509781) (lf 16509788278) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 756688309476966532) (lf 3178789) (lf 828753599491670054) (lf 756688309476966532)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 138550008840236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 936839991085285384) (lf 14967038111) (lf 14967038111))) (node (node (lf 5704425491) (lf 3359055) (lf 1099005866386817128) (lf 5704425491)) (node (lf 12282405043) (lf 7527046284777389129752) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 105565330604086) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 8707754992490189996044) (lf 7986864231) (lf 7986864231))) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 7822194193255813709854) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 14227767374) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856897103) (lf 1062963871201722388) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 9463472261) (lf 70926889394241) (lf 13288603718) (lf 9463472261)) (node (lf 100617059360903) (lf 13087653934) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 1008898683024703528) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 891820488761327684) (lf 778333) (lf 778333))) (node (node (lf 42334217674763) (lf 3457325) (lf 9076843010646034153510) (lf 42334217674763)) (node (lf 130303739125925) (lf 13087146062) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 8265060175009817395246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062288) (lf 7969876220142187741192) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 954846693886673028) (lf 3211609) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841))) (node (node (lf 972861642219094152) (lf 13087473688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 98966650126366) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 14362214486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7718199347) (lf 8560027923010472411158) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 135255500439656) (lf 2617368583)) (node (lf 57728185999397) (lf 100066497790006) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 7896026213243641315372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 9002677715489687502856) (lf 1728715) (lf 1728715))) (node (node (lf 2080497671) (lf 3277113) (lf 936857587298123844) (lf 2080497671)) (node (lf 11142328850567594852390) (lf 14362894422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614661) (lf 11677859886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 8707836055084459556872) (lf 1990891) (lf 1990891))) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 918817892102406168) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920480632667160590) (lf 8265105220901695832128) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449976939) (lf 8560262105793049591822) (lf 7449976939) (lf 7449976939))) (node (node (lf 1288081174635470870) (lf 963857187447791646) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115288703129) (lf 109961766567966) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748119) (lf 972862740790706184) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 8707908120375079010326) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1122313) (lf 3277079) (lf 7231952429390097743908) (lf 1122313)) (node (lf 15637749925) (lf 1135014321366990912) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 118756383326216) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739465) (lf 3260741) (lf 1044942874280263748) (lf 1006739465)) (node (lf 105015105872015) (lf 16913031292) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668971721) (lf 963869282075787316) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 101164465455116) (lf 15906709733) (lf 15906709733))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 10201464856) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 954875276826361932) (lf 14430134419) (lf 14430134419)) (node (lf 68726792233005) (lf 7305649324896429572116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1466531) (lf 900812289283219496) (lf 1466531) (lf 1466531)) (node (lf 11585104751533025017898) (lf 117658348077086) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 118758396592166) (lf 65427854778423) (lf 65427854778423)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577781975) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 819749701120606252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 1134993975838375966) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 12349300792) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134925950981) (lf 3391773) (lf 7305793448880598712356) (lf 40134925950981)) (node (lf 15637881001) (lf 109964249923656) (lf 15637881001) (lf 15637881001)) (node (lf 97926681079912863791333380) (lf 7896161321232462676012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 9127854088) (lf 1826911) (lf 1826911))) (node (node (lf 1204243) (lf 3293511) (lf 114362497892422) (lf 1204243)) (node (lf 12953444525) (lf 711652309242986520) (lf 12953444525) (lf 12953444525)) (node (lf 7969930299079227113608) (lf 116560312827956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 3162487) (lf 1253401) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 7084306415907579953182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307900154029) (lf 7305739396888977145876) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 139104060407996) (lf 129755526299716) (lf 1089541)) (node (lf 30239724216359) (lf 13087637548) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 105564391079976) (lf 8389107757) (lf 8389107757)) (node (lf 119311441666201) (lf 882795697320525860) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900812294652502148) (lf 3326245) (lf 936857585284857894) (lf 900812294652502148)) (node (lf 24741897609229) (lf 13691543628) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 819750794927980590) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457348696) (lf 9076545756577952743432) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5704425477) (lf 3375445) (lf 8707908156658962727000) (lf 5704425477)) (node (lf 8929043885775664726162) (lf 774702706307989528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12249124504285601153092) (lf 8265060179407863906358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122774184073) (lf 819744752580083736) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 9297933719155262193694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 1135030259721961550) (lf 121510599237781) (lf 121510599237781)) (node (lf 131407344877742) (lf 101165136543766) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 16376266868) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 954862087988478004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 138549740404776) (lf 12953575599) (lf 12953575599)) (node (lf 1007711) (lf 127557308735592) (lf 1007711) (lf 1007711))) (node (node (lf 5167751181) (lf 3506479) (lf 7969885253729721565240) (lf 5167751181)) (node (lf 15906349229) (lf 138551552344142) (lf 15906349229) (lf 15906349229)) (node (lf 40136939708425) (lf 95665028448302) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 936857583271591944) (lf 942183) (lf 942183))) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 819738702581776408) (lf 101716973740181) (lf 101716973740181)) (node (lf 121509793800333) (lf 7896125303430559924288) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282128667113555558440) (lf 9530507278) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302683) (lf 783715955963707422) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 8264961087021922041886) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106488855) (lf 138553498501216) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 7969822184643240591382) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 15972958318) (lf 9597689991)) (node (lf 101716168335525) (lf 918839882200670272) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441222253865304120) (lf 7896071249239915102252) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 6510321749) (lf 936831194992132104) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301985295) (lf 3350935) (lf 9076689904751377694788) (lf 5301985295)) (node (lf 11745452175) (lf 15033172003) (lf 11745452175) (lf 11745452175)) (node (lf 128107132035271) (lf 8265006135112823734324) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 9003074032256896827400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615582834823) (lf 3342691) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 9298077831044803428376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097868) (lf 9298167925027583557696) (lf 15034097868) (lf 15034097868)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 999886538786652302) (lf 10603487262) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 833265998702641304) (lf 112160789856286) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415255) (lf 10403020812) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 108862657576996) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1335429) (lf 1024123) (lf 13960151096) (lf 1335429)) (node (lf 99517413531813) (lf 900814494413422636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 774711502401011752) (lf 1466523) (lf 1466523)) (node (lf 53332287332377) (lf 1704091) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 40134926082057) (lf 3522845) (lf 9076843009546522525732) (lf 40134926082057)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 8265105209906579554348) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 7969732104954111623176) (lf 6376054863) (lf 6376054863))) (node (node (lf 12013707411) (lf 3244363) (lf 8707908146763358076998) (lf 12013707411)) (node (lf 12886327468) (lf 9297870665461944008728) (lf 12886327468) (lf 12886327468)) (node (lf 8560262142083443753096) (lf 123157382692916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 135249326424076) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 3449251) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669491) (lf 9297915704756752678942) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 963882477960216652) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127393965) (lf 828743703887020052) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 4630585349) (lf 16510730462) (lf 13960265798) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 864786796906020910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980123837) (lf 112161460944936) (lf 16980123837) (lf 16980123837)) (node (lf 123709622395033) (lf 828753601303609382) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13624254603) (lf 3309863) (lf 1044949473900167206) (lf 13624254603)) (node (lf 11068532865973856059428) (lf 1135019269370642508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217785703672605851654) (lf 100067235512366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585337444088905816) (lf 7969822176946659196936) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 117108257235091) (lf 3539285) (lf 8781713156148537688168) (lf 117108257235091)) (node (lf 64324987412517) (lf 783709903281045528) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249124504285601103884) (lf 1008906378532208694) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831))) (node (node (lf 119307280507017) (lf 83568118751256) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 783713204097630238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 117661971955796) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084186217) (lf 118757322850326) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 129756868477016) (lf 13221798021)) (node (lf 31338833174565) (lf 12080930868) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 78074452492296) (lf 1827037) (lf 1827037))) (node (node (lf 112159649513604) (lf 3424565) (lf 1044949475108126776) (lf 112159649513604)) (node (lf 8707709974640019669132) (lf 14228414548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 116559910174766) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 891787501600555016) (lf 1990885) (lf 1990885))) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322573461) (lf 7822284261949826400280) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707800064226900869260) (lf 1008911876090347584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 8707610878401625505806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 156136825323532) (lf 900827138461597726) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115288719541) (lf 864777995108745246) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 10402988040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 7969885235038023893014) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10134610055) (lf 3490065) (lf 6789149506826970382372) (lf 10134610055)) (node (lf 11342766217) (lf 954870336271843392) (lf 11342766217) (lf 11342766217)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 9002686722688942260232) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911367) (lf 3473729) (lf 1062963874422947908) (lf 96217938911367)) (node (lf 16040452263) (lf 1135030262339436640) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 918833285265195060) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171532435) (lf 3309929) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 1134990677303214104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 112163608428616) (lf 5704933395) (lf 5704933395)) (node (lf 68727060930667) (lf 118757188632596) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 303139) (lf 1134996726899245086) (lf 303139) (lf 303139)) (node (lf 499763) (lf 86868935426078) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 10403037198) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 134151425392676) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1335431) (lf 70926889558125) (lf 130854232637496) (lf 1335431)) (node (lf 125906229502117) (lf 1008900885470511148) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 7822203205952626606120) (lf 4362575925) (lf 4362575925)) (node (lf 12691760790363645214744) (lf 15973179502) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92919001325701) (lf 3473695) (lf 8560118003799113007142) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 954875284275494988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 9076536749378697986056) (lf 1843423) (lf 1843423))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 1062968273274765400) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 6420241640352802766872) (lf 3691421747) (lf 3691421747)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 936849886958518284) (lf 7986815079) (lf 7986815079))) (node (node (lf 48929945329673) (lf 3416479) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 7379472335485979164702) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 9298167931624653324364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135037413930401964) (lf 8707754996888236507156) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 2483200005) (lf 135255903944894) (lf 130855172161606) (lf 2483200005)) (node (lf 100617059377319) (lf 95668451278894) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 954855487496159272) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 972868789379727398) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1155085) (lf 3309867) (lf 8560262118987189125158) (lf 1155085)) (node (lf 11611234469) (lf 123158389325902) (lf 11611234469) (lf 11611234469)) (node (lf 1035945575462789314) (lf 8265042160611307880494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 828737106817253384) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 9297942723055982067736) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871749) (lf 963870383332311094) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959))) (node (node (lf 119309428007061) (lf 1008913529116033048) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813353) (lf 810734799580200990) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 138552693194836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 135249997512726) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 14496563288) (lf 1543577607)) (node (lf 57728185999399) (lf 864791194952532022) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564831) (lf 98967589650476) (lf 1564831) (lf 1564831)) (node (lf 1827027) (lf 81372987424776) (lf 1827027) (lf 1827027))) (node (node (lf 1171471) (lf 3473719) (lf 9076770962947600744504) (lf 1171471)) (node (lf 61027123585063) (lf 1135023662652096579) (lf 61027123585063) (lf 61027123585063)) (node (lf 12101532535098123534404) (lf 1008901981559586862) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1990887) (lf 1098992667415445512) (lf 1990887) (lf 1990887))) (node (node (lf 84022336846697872777953286) (lf 3440993) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 105563317338136) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197523471) (lf 7896161332227578953792) (lf 61028197523471) (lf 61028197523471)) (node (lf 1049465172316979368) (lf 1062963870799069198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1302559) (lf 89620801503262) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 105563719991326) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 882790748243132424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329300533) (lf 8560262110191096102934) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 128104447402121) (lf 12886237248) (lf 128104447402121) (lf 128104447402121)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 761933) (lf 107761266884616) (lf 761933) (lf 761933))) (node (node (lf 95668115988618) (lf 3178821) (lf 8707836088069808390212) (lf 95668115988618)) (node (lf 96218744414351) (lf 138551552344176) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 918833287546896436) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 936831195260567564) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 117657945423896) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 123158724870216) (lf 16309199059) (lf 16309199059)) (node (lf 68727060930605) (lf 135249863294996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1351843) (lf 783718705078321192) (lf 1351843) (lf 1351843)) (node (lf 516139) (lf 116558836432926) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 107763280150566) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1597579) (lf 114852565098911132447113276) (lf 108864805060676) (lf 1597579)) (node (lf 8412490009117514285188) (lf 107213927350316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 98967321215016) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 1269888) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 900803497552822404) (lf 3195173) (lf 7305793449980110340134) (lf 900803497552822404)) (node (lf 11745452171) (lf 112161125695564) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 7896017207143898185774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 7969741112153366380552) (lf 1826975) (lf 1826975))) (node (node (lf 3556974613) (lf 3408207) (lf 1071986467645800556) (lf 3556974613)) (node (lf 12148170899) (lf 774702704026288152) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 972891878117277708) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330573011789929414664) (lf 3539325) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135801968418967) (lf 7895981169550786134046) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 117655261069390) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856700463) (lf 8707836061681529323540) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 10000343173) (lf 70926084087873) (lf 14497218648) (lf 10000343173)) (node (lf 127005875364007) (lf 819754099167117364) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 123156577386536) (lf 4228309039) (lf 4228309039)) (node (lf 761931) (lf 972885282054144068) (lf 761931) (lf 761931))) (node (node (lf 106501) (lf 3506477) (lf 1044926381605847078) (lf 106501)) (node (lf 12684992677) (lf 639011) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709823844560) (lf 8560172030501967134728) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 954862087250813074) (lf 3277145) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93089501971846011145191444) (lf 7084369463003828371480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 9298167919530025418806) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 129751902421006) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 972878684850667668) (lf 1134996726496591896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772715033) (lf 9297969747952281223198) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 1135024762163953750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 7231871356900223533078) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 15570305128) (lf 4764852231)) (node (lf 57727112224777) (lf 12215148598) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705601592) (lf 8264961094718503436332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1728667) (lf 82472499068936) (lf 1728667) (lf 1728667))) (node (node (lf 3154239495) (lf 3359035) (lf 7969885260326791331908) (lf 3154239495)) (node (lf 11142328842320922066958) (lf 1135024762163740739) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125765) (lf 138550143057966) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 972852294893371400) (lf 1925315) (lf 1925315))) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460773) (lf 7896125281440327368728) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879339945998) (lf 963875880890449984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960491) (lf 8707836058382994440206) (lf 7449960491) (lf 7449960491))) (node (node (lf 1288081174635470862) (lf 1008895937332641822) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101716973658265) (lf 918821190637289502) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881991) (lf 1044920334828765192) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101521842143284) (lf 9076843001849941131286) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1677795335) (lf 3326231) (lf 7969822192339821985828) (lf 1677795335)) (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 16980386013) (lf 127552476479496) (lf 16980386013) (lf 16980386013))) (node (node (lf 149534520999944) (lf 3293509) (lf 972891882009591878) (lf 149534520999944)) (node (lf 131404458746023) (lf 6198817661073102192664) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 1008905279020580916) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026205551489900690) (lf 3539315) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 1134990677303492632) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 963882476215320652) (lf 16309182611) (lf 16309182611)) (node (lf 110016382146554406048989228) (lf 7969732111551181389844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 1008893185466564638) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1044920335634071572) (lf 1777753) (lf 1777753)) (node (lf 1684411689229664310) (lf 127554489745446) (lf 1684411689229664310) (lf 1684411689229664310)))))))
set_option maxRecDepth 524288 in
private def p37502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fda3d0c0530e7648e48eb91fb074a3cf47a08f450e2e480c3d384dd0ec23cd48db8f3e897312e479882f5200512e617782ed1e810016040808300b2015402980030002001479c8ffb05da07e439d923923ae091c820839504ca1c548078fe90de2229c3a3902112d6211c44f820b06520cd419b8f6d208e043402685b502850016040807f0106016402a8053000a1e8425c923923f63cf23d0d2111ffd12e60fc873b05da3cf4273827123a648ca002c47b0e3a020403f808300b2015402987a1000a3cc449f80f91fee137425c817702ca2d02002c0530e7600148fdd1d70e7611ec8f8c0f902ee12fa3d0c715010201fc041805900aa0b448f8893f23f6137490f87a1200148fe1368395049147c6176873b00a600160029202a3a747c4124400583f2139426e8f3b1e6a229c8e980051e5e149479582651e7e012c1618709043d48f62288830a477139c3ac45af8bc612f22cfc59f0b5e198a91cc1f90e5e09c412352378dfe1d4a91ac325082548ce23d84e70e5a12f2918c31d075148be0268140a4571074231435f8e16013c15f835f0445488e90c88daa42726444b451fd821a06028f8c16b162540de4bb88dc8e3b015c02c805500a60dc481b871d1e5a3e9417691d6a06f0dc4040808300b2016c02a8053000600048178f371ff20bb40fc824b04861b2c36a87130e6a1cbc132903720663f9c37888a70e8e47c44b58847113e082415282ab244640d238ec08100fe020c02c805500a611ec9158ffb1c0a3cc438e80f901ea078c00580b3127e3fdc26e920309721b2c2f5849d0a76198a49fc05324263ff49088fff08f647f48018733097e17c449f8717200d1c76915805900a63fec02a8f3124263ff49088fff010201fc04182d105ea400c8fe91fb09ba480c90f873720021c74803521388f6484a8fec05324223ffc38a847b127e12fc36586d50e6e401c8fe851d0a4a229c8008fe105861e5249fc05324223ffc37785c30be2401c8fe851d127e1d1a915c37100aa014c8eb922b05da3ce2915c05306e2475c39d805900aa48ac8fd922d89ba480a915c37100a607e439d824923ae0204041805505de0bb413882651e823cf44538f2ea45311e40fb804f0049489e29e8566a44b15d433152238a7a1e52910c4e1241d487e29e8564930b25d43a3485190a226124bad21912d5210e387804f09391c7638e87a18dd61ea43ae874712d2210c4ba87a0a43b254447f521b927a48664c9889ea42f170c30b52158f822032909c5e509ca12e249fc96d109a159c49f86a10c314846273920f8e5a480a906c04b06c60502453c7150dde000c00091d30e8e03144b8820910ab215445340b5839602d2002c58b0009482e17582e50825001600280010dde1c543a391b3091146de29291b6a41325b4903c977127d481623d84b8a40711ec25d51f588f647d28f3c34d0e1a1f143fb485d91361aac42e895e9123479c44852018ab647fe42c8896a3fb1c5c8db51fb9e6a0bb47fb51f985da0a328fbc24b0e6a1ce441b51f58e7612ea8f9c739049147c680f91d71fed47be0fc824aa3db04340bd51eb8ac61ada8f4c68b0cda156c355891d923a479e4d08952a3cb04bc09a8024a3c71b743f851e18d0216e28efc73723bb11ec25f51dba3861aaa8ecc47b0e7612fa8ebc1f90e76092a8eac67d0ac615328e9c715236d47464d0891ca39f04ac47e887792ee21da4b9c98912e547363e087eea39719f42a651c98cfe10cc41351c7932623e28e2c73b049124c64d089309247221c4aa485990b2248a45dc9971175470e4ca895490af215c49a51c191fe254445251bf8d0a154a8dec617237723e44c9893ca373233c4c78888a36f001400086ef090e46d63a391b391f2264c4b551b1838e072c07951af8ec21e4a8d6c8cf131e26628d5c5330cc51d6e39587508eb31d64365875aa353104c0ff83150681469e446899c92f721644bd5185884a46128d2c3b1081a0c0a8d1c1fb03fa104a8d0c63f10e2157c42e8924a33f22a44c888f6a33b1464331519b886a1e3c4145175901e45d28ccc2531fe145e621c9178a32f035c42c886d020146564758887932e221a437d17d08bd216e42d886e916b210c45a8296a32703bc0f548cd932e23328c8c47d08fe198a8c7c4270cf2450a8c6c56b0ba1462e0658215059d462608c87cd0b75461e3bb82b2a30b19e43bb881ca3070c748c0c2990862104a8bfc67903a145f64ca88eaa29718f48a5517b85c20fec1c25179862e0e128bbc3d9038545d633c881aa2e704dc0e25171838e058c0f4516f850e0c428b6c6ff0ea145ae385849ea2d322748b3c991115103de07b801301f1459622f88f390ba23ca464c85d1191258642189610d91458e0b381c2918b25f446251619a3e0ed467648c1934223028afc10d0049457618380f4a2b7071c0f551598aea16ea8abc211051925e63d9881d12f226564cb8994a2ab0c2c6145153887a118c8a8c1df229f23a48a6c9a1112122664ae8898a29718fc2af51498d9225a44c88960a28f1a2c3468bf0a28b106c23180c111e2074c446c85b1119450e06081d32283040489fc887132e21a289ec0c1018631f289dc68b0d55119e36e86d5038e07a40b281631019119623383ed08c944e6336841b03a144de3469135887a0772357c09b03891ab6357863d0d5944ce1de843908c9) (ReplayFast.packedGroup 6 0x4b9c99ec37726054cee0da803f013d4ce648189911276185a99bc47b0e5a13bc25d498d83f247124a1c801131a22c22e0c1a7014516f62de86510b8121fe084858b02b2185c43f88e712854cd637f9258893f11e424f52e7a5ce12c2999c6cd0f4d4cc637f932f8e561d4a996c65d0cb217ca991c03d01414c6e397827709f64c6a43cc99110f11b1636286c113270ddc11948f988f20124991435386a60d1c20947ff8f721ffa30dc8f90b16264c49e861a87270e3c1c982b8a6571f24209532982120562964c72d08f613ac964523985da48e2993c6d90db60092992c2d101e94b9e9738906a647152424e45478a8e14e433145e98bd2198a2d7c47b0e5613ac2d7532185ce0aec05882a2a63f016c97e43a3873a0e8c209498d91ce26324b1c99312c61b2247fc1f90491214642888fe930f26444c3531d8e5a138498dc7010ead49e60f880590e4a49e298cc7610f294c5e22a8412a62b0e5c124531388e200bc24453118ec21e9a8fec1a923f94c3e39487a6a60b1cbc37e9304a60311e4980530d910e224a985c2a10825498e93188f8a61300bc2fd530783e21c941bf8232a6030134980530584e21d4a981c1f10e4e08ca001c72f00054c0627b849ea5ff241c9738230a5fb11cc39185c509614bee0dc92f9850a029297bc4570d3e07a297ac96f0e8d4b2e1bb833924864b2a979c00900321c2c2d4849ea5e31c6c1bb92cb24c21782977c5ab02790ae616282b908254bb68e38904a5d70d6c0a052e9901a1cc429752e792a222ba972c6590a95178637587468bbb17842ee8662a5c71d1c92889688bf711c437b8589091117e62fc86570bf547d603c91f4a5c3188496fc5750bed4b763e0870b0dcd4b6e2c58488a5b31c2c2d4925aa2d711e48b552d7a53e016c96ac96f25a70244431c95110c54b460d7806901450ebe39b806d09790eb61d68407075d4b3e37f8756a48f07bc92352cd8fde0c843cc52cb83e24b0a964c5e509794b1e006800902f54b16004817ca4d707c412a823124d60242961c71b00c208ca25bc47b096d4b060f8810903160ddc1198159257f22b443ec97710f90a2e145850301490dbe03984ba86d70dbc200836aa57b19ec95dc6950d6d471603c91c4a573059434e85f6a56f178c25b52b58ac61fca959c4f30e021d42958c64f255f1144419418383063d9c0cb9010830706540cd8f6e82ff060c00a817ea55b0f0495352aba5564ab47f6825b20254ab612f82611fc54aae73f8e7504ba39c2954c43d0d1a24fa953cb3d078e33a23fcc10d02751fce33d86290d6d1e663fc86cf0fe51e5e3cc86cd0f2d4a9635c84ff0d754a8e2b1867d0aa922f64be88bca5431a5c35b529f8e321d1a94ec29105c14a6e38782228b4316843315299815a033294bc7c10fe107ae20283ff0d3207aa94ac44d074d4a4e37280249eb3039c3cf8f5892e3239c4b852918e0e46ba104c1ef00660aac104528f815a03d2946c0ad01a14a2e8d184130f920c9a944c7c10fe94a1e07a829b015a0b3a35fc4790cf619f425046bd8d7e193c35e48e587fa23d447248d5931e2352942c6990d6d4a0e05680cea50315dc3e549819326260293fc0ad01e549f61a3813aa4f707ec14d8024a4f30de41195277802e1b9a93ac727095f11cc257527388e6019425852719146260e4bb8982a4df0c74209526d83f21cd4373526ba2ce217a934c1150bba1602933c4050cc54996139873500d6091a44fc89f24c7264c4305261a2ce25a292fc9031322217a92ec015003603ca495c98f125525e64078978a4b711e427c8043093d49663948752a4af07bc8e0820ca4ab10ec22f525388e2121a778c03300763bc2928c9911205493e0f782089033203c40c524d80d2027a925c7a70532104a924c2bb08251f0e3e18662a48f0cd437880370415491637784cf0e8d490e1e488a913222362920c7eb104948fe086813ca467144c3348528a457059434e81ec81ab1a7c22b883481a7034c00580d4a2e3113c8b8493f927e1aa28fdc681091a15328f8c69b101620ca8e9c441029207728dbc44301d6077a801c43b24553e963f387e10dcd2d06213877d103925b6355893f88c623764ad895d11e107a60e381e8914f112c34b88330e6210bc33f88270ec20512297c697109914ae295863f0a5d220e33a877512f121362258834908f1a440a581db0ba2211642b889484ff1a144134145904a209c3e087050dcd04fe09f800d0289029e0fb80410e1a0d6413f8220814b029c00480a48e3b01a405244bf809a126a25cc8610797001c4238844849702bc29a80d0810301dc0404083931e220a040c47b0be21cdc25f407f88aa20da002c7010931000e0fc839504ea0922000c05700b2016c02a808300fe020438e80051e6e3eac7fc805305da07e412587130e721cd400082430742000a07cc6f10411000e07c81e3106d000602992392066000c000826504da3f9c80686f10795092e0299239206607e400180010972091c125900d04ca0e947f3903b0de21c5c1e5c74712d625b4423884d113e237410483cb054a1e8622c830e800b015c02c805500a611ec0028e011e5a3e94176873b01f212fc8eb869d089e07a225cc1f9247d001623d805900aa014c00287a11e723fec25c873b23e2475a3d0c005010201fc041805900aa014c25c87a120061ccc49f920309ba)) (q (ReplayFast.packedGroup 6 0x1552992d16723de4c0c00d93a6a3df1c9c0329167264a08c28c3c3010e6a47ba2d3c301230d15fe2bf87c9022d16762d3859ca6d7018c9b553d9863a0d929ebc32525014f5615086e6a7a7172440053d1a5da4d029e7c5b509414f3636a8790a79746cc3a053c98b0618d29e3cb7d0c1236f29e2c72927871bf43a953c188a2104a9dfc2d106194ef633f8820a777221c89c438d871a06024c9c06113254ee61ad85b6a76f00f404e53b590ea221230dc61b11e94ece39991dca76319ec2dc52e38e3212bc37792e2a75f115c9d6c69f22b54eae3778746a37746ec24253a98cfa152a9d3c37103014e960988116a7471bdc24453a1829a12c23abc72b0ead4e761448758a72b01ac9ca4fa39f463f9a9c9c70112c94dde13b806b01414d9e2dc933d8cba15323a5c6590d6d1d26137806b23251b063a586c10e914bfe34c81e69f473fac2e38fa2a5e316d48b552e780da48128bcc06d22f14b7628c80b482af055c43e8006a34b11348d252d78e3212ba956c6ef0e8949f6227926b8d32456a8fbc909116208c28c9c2ef230f1cd412351858e7612f28bcc72d09791f0e8c887c290ff063443f514384da4dda5a0c05924d5268626692d69107203c4414997884a450a243c471090d264638f92fe931f0194973498b84ae4bc24c4c1f923ed25fe213918692fb11e49ce497780ce4e2a4b3c4c926cd259639493588d8b0184362495d88f24b724adc0652679254622c92ac929f043c93e40f983de03e24a5c80f1681229e453852e903f203c40f420783de081a106c1ef0419082e0f7820a890b11c4242448b88e2122a4a4c3b522f108d60f88234845b07c411644b188e612c2118c1f1046108be0f8822e928f114c8c94945901e461240dc80f103512b623984ac896711cc259481d901e207247ac4cf2725212e47a884a913723d444d488f91ea223a438c8f510e124664ae895a91cf257448c485391ce214a432c8e710c9213e4a8884e928325444a0490792a2241a48bc97d122d24364be890c90db25f443648cf931e233a459c98f116521ce4cb887287fb265c1fe4913932e244a43ac9a110e9042e4d0810a91a32684468431b92ee0c6a487c977131514564c485149083264442047bf92fe1efa364c9670d9123864b286c88c9b253c32648cb9292193245bc94b0c9921d64a2864c90e7251c3264515921e14521fec8e107f90c6e465831a852f22dc14b410b90e6042a425c8750215001e42580069093212400348419082001a427c84f000d214e4298006a73f1ccc25b534180be4d0295ec61d25794c0e0329302875f11ec1d7531f89964c7a1b7c47b06dd4a6e0fb929a84131bd4104526988fe49a293ac06524e93bc601b8ef0a457071c91551b78d2646da923c25d248d12fe23c84be86bf07dc1af400588f2001208bc1c9022d0a8e0fd82a2848f07e4123424583f2091228dc47d0a35088e0fb8222844307dc110421d83ee087210fc1f7043d090e0fc8242893711e424d44a188f2128225ec47b09790c9e0fe83268b0311fc2c0421b83ee086a0f3c1c703cd07b60e381ec83cb071c0f25175885245d224ec4790939126623c8498a3e701d48f9535d8e6e4d72001c07500051d960fd8764a47301c491c51f188a247c28ebc07923ad210e23c8842a3371a148cd539d8a7e12729cdc40d08120ea29ccc5750be51c76137871ca72f056c012539584de02829c0c4cf27014d7e0d682850e3908ce38d81f126fe08ca975c10d25d54b0e03691dc929b1ea43a042f98c9a0ff417c894ca57f01840f8935f257e4b0a96dc4cf25b54e4e01c92daa4cb01b4909c7332405460e3b0879091531c644549213253d23e638388f891c70c448c0831285ff11348c142f992ba238a124c27300d607e4932873505f20bfc124539186520502458c8e71161264e12b8992920719442f948a983e211cc4548903046612c41b885c303010926124938f8716104a9c6c26f0139121e01a80c5090d4e2e142809ca71349843a252d1808613e4968538580d24e129c3c181003603d29c2c181001a02729c1c7310ec21b9a9c0c039248a46cc96d52cb84ae4b2a49ac64d126a17429bfd2610e8d4df604e800b01e947ce0fc83a523e54dee1e58904a6f307e41cb873904894dde0fc8249048e0e2c905531583f24c5295bc737256d24a64cb8928a5b711c437792daa38b09b48e2497180b21d1c4b8936ca6eb465422e536b88e64daa3e1c7c30cc604542c051d985da4a3a2d8c07923b116862d885a0a6e707c416c8230891311c424453718dda1d1a990c1f10465264e0f8871b13251d963b29320a6df10cc20952ff83e24d0416c92fea38b07e48e2536d8056065c048536b8b8e12c29b4c64d126b24d44c78948a38b0e548e253678dda4a7a9b2c06f03014c5639c9314a6c7205c6e4497192e221929b0d26301214d7e084818d02b14d3e0d9934e8bd317bc2f452c980ee4b222cec59d0cc54d7623d80770be212f2960c06125814d6e34085baa6b30a243aa53578e5a12ee23d806d09750a2e0dc828aa6ab1bdc2c787dca6a7006c07d5351836a4d3e01f80a2a69b16a431b53018e024c029a5c6970d754c062d5930091bf268446f83fca69304240c6858b007204aa9a3c2e908254d1636a8752a68710c41b652e78b8e4b9a9a0c71f0aae12ba99fc6dd0f4d4b9e23982550e4e) (q (ReplayFast.packedGroup 6 0x954acec19b01214c9e0e481cb264d566e37e84fd0ea11d0e3d48742ab2b5654104559989ca484aacbce0d098a384aacac8a510c6525aac9c72925655646ac8804f00863742ac8cdd70082389aaa8c68d2aa1563e2e183712653015c0c49328ab1b1cbc123558b887a118299cc14b03b54906341843324814bf62e2933925f9500e39d8079280556261ac821cab0f031c0e95585826e0f7c0e0558388fe11ec2fa55818cd2031c0e994b72ae555fe38387050b6d55f646a88ecaaf71d9c33155798cda532a0bac16f02ea0092abbc5750c3e16e2abac47908fa152aab9c6692a1955c63f187e90dcd452604481048ef71dec3b89148aadf113c34e817703d155b636b86cb0fe955ae336954eaad3113c0b181e4aacf1a740b281e6aacb156c49bc859126d558e34e816503d15586227817303c9557e336954f12461aa2aaec68b2ab719b4aa7955992461aaaaabc0e503be224435655558d5a0404aa9c87112bd55460ef82b591221aa2158c2b507e20ac2aa7c4250182074aaa6c5690a9d45268a48744aa971d8c28d55498ad618142ca55479d26423412c9078aa8b1a6c41955438ad621d21d5c80b07555506228880caa7f115441a553d8cfe4d2aa9dc44b2a5954e633f8826aa6f1ce412255358fb20d0aa99c4470619539e217867f104a53d4a98862529cd54c621794aaaa5f10bc413552d88560f74236552b80e2090aa94c2912a4f1de406382b2aa174d748c283a89333542c4cc43ab82d60eaaa92c44b08d9548e34d884caa431c2410f48c985c223242af54df8232537aa87c425297e1f64447899f2a1d547e33a881caa3b1f1c2c051ed872a01d48f6551b8f92043aa8cc42b08d9545e44c82e0aa2b01d412148c78e12087244cc899118d52ee33d94baaa272304170551185220acaa87c77d0cea207a4a5c67512955436289852caa1724ac2ca5509847a4a52a83c84f11c1541621187d91035540e0ff876d059d53b633f84350d2e11444138833106a1e14a765501841e0d92a7fc31d06d153f642c855ea9f71c1c24f54f9a2fa2072a7bc8e70a4d53d634b86b8a35b108c8d6881aa9e7235444a54f18e161272a77c735048953b63988144a9d715e408b54e9911e24baa73c52f08961a5c4198731242953961078366a9c725ec3da54e18aea17d2a6fc7cd06d1537634a86250d71536e289855ea9b31d2c2a854d7826e0da2a6ac5650d79235e46288d6a9a70d6c3cc54d1a3fe157aa67c69922e1533639b84b6a997047c0e854c9a61a07428d6d1ad0685531e322852ca67f4ba4398933ea98b166c33154c3862e237aa5dc69529755306a5b8528a97f107c33780c7297b04a40ea54bb8c3a1ae2464c8c9124952e6440819ca96f245c44554b58e6e12ea473c8e7133952ce386821c9103221c44054b18096086aa57c703043952b603b9204a95711141eb846ca953077ca53c101294b21b444b54a380b2132c393809124be12c2a50c703293f010410f517989de45e2a4ed43f066e488aa4dc7a70d9a1d428afc06f22bd52663938230a6df1fd43f7831d26dd043e0878326a30f01c48c3520d8b5a48329a9c06f26a60612a4bc0010121525646182e0a9271a5c419549180e6484aa47c02f033652369b085faa9171c0c3a952db80564db493192daa747163c9d145a780e2169aa44c86312de521e38d8746a90b0ca410554838e364912a40c287286551fe36b933ea8fb00ac2689408a8f7011c10f547989ce510aa2cc70f28b10a06381828124b151260259448a7231bec9c854778d3a456aa3ac7c5064d500e387804f280551ce025870d06c60882a38c9330b9951be024849aa8db00ac0ca89a0a8d71c3c02784a0a8d31da41515467805e0242a32c6dd0d9a1fd2a31c46b08255186176830ca8bf04341ab8140a8bb179426f9184a8b709e41ac8220a8b3013c24f54578a6214eca2ac5df0bb2198a9f1d3e304154bd643192f4a8a70b649ed54518b5612faa27c70109e625f2978c04d25e125f6024897ca89b14b4a25c917116d50161359404a8930a04381944786ae0882a22c079244150fe19b943ea88701dc90754418df6494aa18c72d286150fe37c820aa87b13cc3aa543b8a2e1daaa1cc4c10eb1488e91183c8a7c74f8c09554378e4208c2a1ac24d0eb150ce27e8758a863139c1b7542f80ea5012a16d42b22861b2c110821f068a0adc90584130722090aa15c2bf06a2086aa14c73b048d509e15b8412a2df0bc4234916ea84b01ac0515423835e4932a10c3771849507e01c83350415507603083772641506e3868220a7cf4f9c4b554198c9e17daa0bc6cb24055056365821ea827057c08b54118e06087aa07c6570d6d503601d86fb28120cd4a05c90110aa082aa04c58b09110f3619a924724460f328fbd1f70961501e37d924f23821222a02c72f0e06500e47f824704420bfc10f54018e1e08829ffc04309ea02829fec70f043d4fee160821ea7f306349fbd36b0b8e4ce29f9c109015600c49f953f580d206b404e53f388e64dec9b553f18e3626129f7c04104354fb638d93eba48e1bc44c253e990a62424259538d80d64e329f3d21904154cde0369336a7cb14742b253e390ee228a9f0c04309f602829efc2f501e94f763788746a72300ec244820b0b064e429edc71b04b208c29d3c3fd11a60e122aac05904b24db22a7c54f0ca6) (ReplayFast.packedGroup 6 0x772ad2c6090d59564634f845710655596289866f0c9954860b1844f074d534633c81d2a7b714449ed54618f1e09faa0fc0c303a54f6e3498833105e10dc3cd93cfa9a2077a9dcc45703c94e261fd843908ba0dcc16d5357808209ec71945458a6e1514331526d8e0a49b21c4c02f0dde268438c86ef253e00bc4b58969238e494424486052b510e1e1c483f5070d4d56349920103b54d26347856b2aca173a9a2c02d0de22682095c58d067a04aa982c05927b54bf68e3921927214b4e02693ce929b1bac4a6527789f64d5a90bc03b0df612228edc14b029a2f2a724cde701fa37ba71ec4cd09a638f2723c33d0415391638395ae9c8300249014e3f84f2562271dd389046138e615280f89c570ddc1194a838df638aa540c1c903962a0454180249c5700ec715499180ca26424fcc03b0df6493a4fbc1c9039627dc4fc80249c6b006493b4e2ba4a647049274e2389e65692708cdf1032a4b4c4524df98cb637de20588349be31beca0f4ded913a21e40ac4de98dde494a6f1c4dd2b4921fe26e887e9bbb20e48ed881c90ff14f442142cd808e0b323abce1510fe1d5a6edce0304a238126e6c04b1c65372e0278e3290ff1bf4126865b08164cbc9e288368eaf38546e88757049a07240e38ddb10fe07fc3848e330586012cac48009004e08741948de91bda56446ef8ddd1b96378437784cf2812162c47e8877240e260c9a493551b9a1ee46f1839902f606140c392169bdb384c12c8e049bd3385443f824d1bb638cc004865b08164c548c9883690ff21fc3ab8dce90ff1d5c7128de91bee00240388df101fa21fc6f64df78eae38946f48e111be203f46f68e471be70b242a180d29bd3097c7014ddb8eae376c6eacdd51c7238ea6eacdd51c82377a6edc7571ba6093471982c3008e51846e78df31bb603f46f64ddb84c203f46f44dd18eae093433086551bf238d46e887091c660b0c023804f0a9a39146e995bd1bb5374e7158ddf1ba6095c6ea4ddb9bf237441268e33008e1d5c6ed4df39bee09846f94dd19c6a1d5c1268dd11c7e37547208e231bbd38fe12687571c6a374471f8e231c7538fe12687571c6a374471c8e238dfa56ca6e8ce231ba2374c1278dd49c6b37e43ab824d1c9238fc37e87530e5e38d46e74e49849a198420286550e1238cc16180472b12013c2a688250f2d38fe71f8dce90ff072c43f4e359fd2094471a4e45a68a38a2716c04d2b7538967168e491bbd386640583b090a321449aa4df19bee097c6f84e018e6a0bbc9884df98eae373c12681c90caa197c0e38e250e1238cc161804b0012013c10e83131c8a56241e783dd0b7e382c70c8df902f6163c700818916e5391612694331c5f381c1308e129c57391497e4e25849a38fca4084fd1c56388e712825b04aa388a712ce2f04a2389271fce0304be384a71dce3b04be389271cc2611c7d38b69828e3904a238b2982c25904be388a97ece3b04b238ba724cdd304a63742722c26104aa38e2720c25d04c2374271fcddf04b638b271bc16b037d38ae39795b69c23072c0e382ed01e137ee0d3809c90ff0b2406642cd8e120b3410f475790fe1d5c9828e048eaf1d5c703824d049e38aa43fc757049a381c709825d1c551d5e126865b0cbe37ec0c381b3037206b43ab8e3703f24c54ada85f7260a21fc8c28e3f1c0238347088df91c16386c03192fc90ff07e4ada81ad037206cc0e481cb09820264993802511fe11ec1b88e011c1a37e40318e0b1c22171c43f4e378eae37ec1268e370dfa1d6404c93270ea51d5e6fd824d012a01ac3ab8e37849a37fc715ce371c051d5e37e93c50eae102c32d88369bf7093471b8dfb0392071c700806902fa05ec1cc83951c0638ac6ff4e37808238ca715c7590cb6197c27785030be538a637e87949bf737ec12680a5007e010c7158e2909d2383a715c4ff1c1d38a632d865f028e17d432a85b91c1a384470595cf1bf1389e0e481cb0dbe1b840124dfb9bf6383a6ffce0504a6384a6fec7310f4d37eead0824d014a027427f850109d201ac9dc8dfd1c66197c32a85b90cb6051c2fa8dfb1bfe389cae78e2b04a63922713ce4504a638a26ffce2704a639026fdcdff04a637ea719c2c32a4137f632f86550b72196c0a385f51c6e38cc7188dfd2b9f171c2c5818d16e14db6931936ca8b71c34a2d55a78b6a569a9f1c6f9067a4f8aae6c70304fa1d52507c0c1141d227e44f9246ab5b1c2cad655cba2d2493a257c4c7095d572602280ccab8f16a43fa55c5807a033aae1c2f501ed56f617695bcab830e5412155bf8c5e189425b55bd8396071c03880faa85319e4214881c9beb453c2304deb80f250a26edcdf51bd603f46ed55bb83924bba28fc51f10e956de37e8754931f132c4c74e438322171ca514e3f9c7e56dc26284cf1c8538fe71e8e41099238faadbd5b71c895686383804309ea5682adcd5971c1556de2618e48a61f1d8498755b58392072c23c8043004956ce3978752ab5b13c4ad642758e5e09d297ec58b25f9478e8f1879284eb09d43a955b180221b9a6ecc5c32b51375e6ec84c51bad4eae431896f275556be278853d2b5b16a424c55ab809a1fe2ad4c05b0961569e1b18142a4db1d8493653b98392195432f813d277204eaad2c7072b414a4e0e481cb0dc64a4aad1c70709e2568629e849cab3b016c12d959cab3f)))) (q (q (ReplayFast.packedGroup 6 0x343c05d961b069e03549d1857308c620d4475840707fe537a9d1c43b087a2eb21a7d3a32ce60c3c416961b1c3e10c4b218311041e1cc4b0d841d195a118c475888706422034b38809b0c4e0d3c1b5811922fd0d3e1a781c4ace74e8c416830f063a586c70f84312c87104c14e8dfca747586c70f841d2b224e8cb215671ac3659be5bd901d077a34f2b21ccad2c86118a9d1c31d08a20ea439a93a3061d3d8e28c963a9313262403893ac8ae7118c474914d01aa1a1c2b9963d01ee454c7b18bad2c971e7c5f656058d964ccaaffd187131201d40f653a388620c74228935588260a743d340bba7e2343cb0d80bb1b73370caf88c9688231034201841127a9364e206840306cd30f6076802497c732040728ba095c70c843e5485190a24e8a570c36706d22806025821e903f285c50c86e68ae3317c1de8b24817728042b880ba8ebf154c27885508ae7368caff8bfe8ae30a6422a841d2a7e0354418865b0d0e1a6c17f96052cb615c43c3878d2cda586c39c830308c6035c474914d2c9515c606a953f0d0e581422a865b10620a64b00966f2cda586c182872b0e72418c833901d20be40243d48c3c817728045f1876d08aa1074407953f01aa159c32d86870d360bfc8c0965b062a59c46d18d9317fe02ec28980e503be224c44b83fd10b21d7c2af40bb901e2b8c5708da31b2634ec5ff8db90a26039433a815503be4d5444984a70952244c4ca88732a1a149c40f85730ae200d405d86f72a0d2f8e5008be32cdf1b2c36784552a7e20c432d869b05fe20325f1ca012a7e196c22a82ff05321074a9f80d510621964343965b0ed65814b3687392c360c0c23180d711d223ac8a6899503be2ffca8f8be2ac0b107455b8ae513c220ecb02566b863e0092500d66b054a280410b82ef091e1474260961b203a40247f9902d049e2a0a500c7a30f4a0c1422a8a012c36387a500c2ff2cda2b9452d8a01107659bab38c83b209559be1dd901c987b095c61e566d886246048d183210dcd59ae2b3961b209557d6340848d2bea16daa8bd1b70886545a9f8d3f11a1d59a647588872be5599e3e6836cac272024b09566590b623c2b31c29f0605598622a8809100a4f52b2fd0411fd2094c7fd565d9e623cbc1298f3ca7ab468c9ea8412acb710f421c8bc6acb3011ca085657808e4a62656c43b1959595603888feaca757ccb28d19508c9593e7978f3d04be094c727962d1e6132b621c8cacac9b0c84209564b980234f46dd964982aa07626c3d41f1b0d591e36786cb101957b6af6836cac8723a48a69642ac8b104c8d1829d0dcd58f6b1e8cc501ca2eb2b21ccd91b4a46dc6005641987e58fe0448b7aac7b038c0738becac7707a48ad806f01e958e604e8508ac6f453c22e563580ce4a1aa13c431068a509ab19c01b030145a68b4820aac631f1c373562f80ce4ee29f8d3f11ac94b0e28792c30a0958b60358242a7e30ecc20e93f10eda586c23288eb132a19e440e53f1a7e20c3cb16824d2c360b44142826d050e09e46e1900920c63a1c7f9905f260a1ddc3b99169040d58b69f88312ac4b039434981dea7e3586c1d984c1054a119447588872c4a0c44126820f04da0a1c6e1900920c63fcc82f877327e2081ab15d5911bfa0352b14d02d15063fcab13c30507d1589622a8299060a10c470f88e3068a0b3cb11c0b729a15886246862d0b79587e2b3904aac3b0d14209561b9076370ab0cc69f08ae20dab0bc7a50dcd58561a282ceac2720143735611853a50eab07c39903d1583610591692641582e34881deac1310f40ef56078d2658160729152ac07035c8ad56018f4650eaaffc0e503bd57f6474845cabf723cc23155f9889e104a9fdc04727f557de0aa869103b957d632e854aaa3f1dd4a8f55f38cf2553aaf8c9450cf2469caa755ef878e1192af6c40d059d57ae1a582ceabd30b3c14c8310abcf230447455df917a0acaa16c2672859567eaee95dea4cf1a149334389898a0e22095c037025556762809376aaaf1a2caab5581884a5602acac0592b3d50be265959ca67300ccaca52db899e4b6a135c26b285d186e267861aa5c71314971494d8e2a2532723c6f91c8d12be02d84ae875711441d54e3d8d224ce26ebce3d1bad532e21094caa92f00a4a4b548384ae520aa72c43129c9155626a8554a87b1c04a1e545380b2514aa03c03b280d502601c9408871b044c1c647bf90221efa18dc1f506350a5e0f98296916b07cc45a451588ea1452965c18b259557962129586a9a310a4a6851d980e2476271fc70d1c7d510601d9440a9330194a4c55898e1a5622a82c6712a09578e2179524a613134498453a380724e8a8f6c1a923d9578633f94f4a85709e4a15545d80ee517295bc47b256d54e6224926a928f071c4a352d38e164b4a9fec04f27f95286217953885070a0ca50518580f2461294dc04f25354e0e225884d270620caaefc69f01aa56448b887311019499e29e853124ce209aaeec4492ac5576e33486aaab0f19dcac355d98cee4dd4ac355d78d3218ac35c54df885219e4443899503a2537c8ba55d58ce2048421481d0aba710cc09b87eb06d14a5611b9294a55f1a5c95755d1883211723bdc7790ef5573e339954ea83f19dca0f55bd863a058c1e9952127720c0406a55bb8d1219b435455b587761192a52c1df294a040aad7c6910296) (q (ReplayFast.packedGroup 6 0x58946a75731898a3b1aa77c30729dd5cbe18e83a6ac5f01a4b1756678852599ab86c0b72e195cb60738f44ae5707a4037915aae4f1fbc1b35721a4b21d4cb82c72b106d53beb90970522f635941369379079e53bc4185705a2f65c84b8283cf1ac95c16b828c3f2e42371c8bd8d6507ba5cb4b93963d2e5e25dcb95572f9bde509cb2e971f0dfa1bfc79f88171e8525de03380f1001625dab93ce1f2e4d5cb621881c70d3e564406a94272e2707a48ad873100de5c4ab95ccd91a7a2decb94c089044e39cab93d009284e5c967f9825304a25c8e82f8e870eb214048254e2f9c5e373ab90d709086211b2b8fc75324b21cac418571d8b02198ab8dd71b04b609547f0571b9ce6093c7385719ae32095c12a8e7eae333ffc1308e72ae2f1cac40686cf0ea552e621494b922fd5c561a58412ae274c449435711877e2dea9bec06726f95c3e12e8fe0ae1b2234a68570b80e201d47965709a2f63592b83c79b10695c168bd830b1ac95c0e0348180aa6f53bca9b8830ae0301ac47f56ff8026033ab7ec4c10e8d08ee11d83a8a2f711648bd564b88aa592ab7dd5fb133d349e65e82271a4d4636302918cadf3051c0f656f782920e12b7ac43b19b15bcea9b91d7048601d42fc56f188720ef42305667a2fe45d408c966685b70b6c1fd8380a2f7586c8bd566f81ca1a4ca52561bac36371a8bdd17b2d5e59bab76d2710fb959be8bd85732c4e45ecb5785732cdd262634f8457131131066208d3ea2f75b9c2b98311041e3fcc12682a506525bb41d9826d050e0f4414284652012417c6568e8711d21bc438d805911822344103889d22ce08c499084570d3e0354ac881e922b61e6c3fd814701ae45eab76ce1f08624074b3b8cd9063a113c21d8413051e5bb4b77c41b08c55bb647488c101aa4eb43cd80d705c15bae20e881aadd3202c41b56e781ee58f47a356e596f60f1c61f56e381ee5b86b1e964eadbf4dd40e656dd89821d02b69cd9508365b4ab6dc3f108b95b162b48f38ac971e943d1966caba72eb4b258bfeab073694a90d62501ca529a2b9c5732b065b146e383d32a420c74ae9843305ee325c6008db11b4a19ccb64c0e5132d548621982ff28c21954413876d05920c14616c7571bce030c61642f7889a071c0b1952108260bdc9dc568fac86507aae7d30d283d560eae7958307be0c4ab43d1910289560e2b996c52b9e371c21994610766106cac1965b2d91560e22a8433038e0354ac8869f23021e943d18c1906920c84411880d0f160594ac1966cab9f5b142b996871b8e115492084332b9e0354ac8968f038e104c17d93acad1f1e9422a83212d1d573eb2d8c971b6230046d295cf261a5892b6cc21106c95b5e108836aadab1ce4b0c56c188aa1a7c8c886e7187a1e94181568788625b14b6094612da20c14b4356d3a6ea507ab68c567201d5b1618784310ae6106cb628dc728c258f4b67cd9511865b360619140ad8b106c218857308ae371ca308d951186030c445886d2d895b2e20d8cad2d931174475888711855b1e0719152ad8b4eb406b8100ad87039477556c18ae6371ab56c2372a4159c620d845cab7b106ca0f4c419882089c66d4cb78ce6074a647c6510be9230ea0f8d948ae7586c46183df062610c418882991c3e0f4c20e845508260c84b568572983306c40f448c3991e59c465b88c310763064ade888517fe368c8a696bf887a5892647d671063a32dc461841d062608dc94a9521028e05acb5e843d08c623a4475914d110e07743488c8ead7b2e84af88bfe9903107421e846311d223ac8a688872c4a3202b38ccb7118659c441d8c19192a34ec22a88850cf210e46d1914d2c4a265cb538bfead7757c469d56b9853e104ab5bc6510cba154aa75c137063e53aab38ccb72ce15ad621e8c00996f586c65b56b188aa5ac2b59d1a729a15ac606a82f5275932de4618cb72d5f387c17f4cb791860c1465b56ad8d3e1154a9f95910f4a5a3e17a922b1019599614e8412abff5994081539782c24e5a9d1c067014132deb43901c9187230c1874c19abe63252461c8c32d1e0c74b0d93a30862107423194df11d5230e461841d2c3615ca461c69f08ae580c22b869f01aa57fc3cd8cad065202ec20e88c319ae32dc41d846311de21b44bd81030f6a01f4046873d2d2a3062b55d64322fd230e19480bb11860352b1ac20f059d230e22b869f2bfe1e6c0e38cad086256446fe87310d9a1d843a888c324560c4410796350519579e21d82e32bce400ab54c4572d4f035c9d648c391862032b47c431063a5a3a5fcc85b117d2f6e5ed8bed094a2fe2647d5f3191d5a96af98ba0a9d7056ca754c81abe63202b51c4a50ab55a868a781dcad3f07140df806901415a7622181dead3703946f7569983920c7c8c056978cf210a4b4681d0987b03bc61e5695841e0a32b49c0e51a9d5a4607184432c155a3e22881c72a42058c20993b9053601c407a568da34e45d2b45c8bd11155a2606b93b8ad0f30fc1dd8d3c9187107419087c108260da4147811905c2230c443917ead0b456c056963aad0701d412356818d3e45c2b3fd15b016258eab3ec7ef06d159ee4608884acf31fbc1b55671992e107469e84392ce159de69e83bd16f559d60619673922e5432b38d5f32c87465423153f1a29e118a2b9cc012c0e36921a7c36b27fa16f205dc41d27e2) (ReplayFast.packedGroup 6 0x209413f87832dc20d1c3ef844d23462bb411d4b25817610ccb708347089a28d418e85732db11f7e05d95e318bd15ce2b980cd2cee072ca3d4573808e01141b24347868e1f7cb7082d1146a0ca4b438b252ec215cab43c3472d0d5b6651a930ba27a4b1a1a3c0bb26165b643ef92412e660d1a985d6e12db24c2c3ef8a352e311f7eb7087df017628d42198453038e468cbaf80d2a6170c24b8845739dfa0fa413c826d050e0a141268ef91df63c1c2b98e4aa58f159c781524d97a65e5468d47df8fbe34f21a3ca352dc202ec2238433248220944118dc30caa1a1489e924d26160d1c963530ba616104c71482e91e0e1eb478552c7a58e3bbab99c35b146a4b1cbb08eeeae33325c0608efc8fbf28d4b0b47db8fbe1b0c3ed56d981765ab61ee95e2ac2f3004bb0978aa8f75ae4a3d4f179e2e3ab407e8f52ab931e8cb0b4f5587be5ab2570c43315c220a278fcf551e3e03f4768547bab9251eab5ec013001203429a3c4470c9e19549a3884cad4b007c00880ccacef5b6406681cb082559a621987eb0d0620a2b20d74d24fd522e01e9394a58f5d0c5bd514ba296219a926c0d3227a3c42640c08b020504e624b813923c131c634085530cba16fa05dd6e12d6202ea634c2f501a92f6eb8d948b2e3115c6bbb804106c902ee6e3857118e202ec1e88c5e817731c4b708571089a0c74194924d046e4a541d4880b01025da481e8c6917a602ec5ed4c69946a320463495f11ac549366388c5e9a771304a204c71885615c41e796e1089a11b22b8c5711a79317e51a83128ae74c14378802d22d115c62b88573076628d464b8c5f17a65a94b2d91952ba1317eb998441174359a4ae845738ae20f741ed96412f0915c651a97930ae2346c69d883b18bd15c62b88a352f265e345e98bff10765af22b8c5732f2628d41948c69017615c2592d6771ac915c62b88b25174231c40a48e751f4e4b1c9264573af2628d42b98c691a362f4c0609795aede353ab99cd1b146a5ccc6345711ae2230fabc9c42b2dc2115423657918dae1d4ab99d7332be53aa612b8ea8af1f10e422e578d81825e2ebb78da4af131c0c37f836aaf0f03946d24c7198e22c92bc2cd3d18023694ba7c69301ca5d3abc1c6dd0daa20328a5d1d1229525fe6e197612be65a2c4bf57818c3e15d4bbfc48d23c15df6a9f88310d365dee39c880caef31a6c41b577786ca5d5c10f577580ce49fabb9c7090f255dc62ba861f0d0212342db576f81ca529cbb6417382e605b401256ad863a5ab2bb6c4412c495b66206829f019a0114b6c576b8e6a23fab70ca352dc20c3abb4d61b1ac95d9e3409224adc328d4b7083db061939c673f8e7304a639c2bb2c00901e951a60589468aec7002cb1d57618182325abafc68504fe1e0c9c156f981ae5be2b44c1472d115d76b17809eaeb7221caa757598afa198a2b8c57118d12a7620c84628343020c0d04a9b95362a74012547baeae51ec1b2575786ca1c341b4487190e20412afcc31d2bf1545e148951695c30d9c3848ae0aeab5a2c15956d782665b5aa83c3bd08b908a611582292a0d5d4e037817aaea31a740f656e1adc228d4187574d80124a62b83d17d22e95c16224915a8a971a042a5419f9112020c0cf4c71811631c2b71c69d02ee07b2b70c42b2a49545e3cf9516ad97110c8a688c103be0b843439706ad7758f408044b989720242b46d68d2be5317eb5d8c5ead7b5af460154e581823262750ce991d120974750517b911622f41584c2dae3239d47fa825920252d8634f919094b71ca4b824a35946a0c148bd92412dc645ec20d8c2d23365b8451a8b61110e23acb6594e5063a296ab65c3d114b530b62188a3522f60c14a308c2c8477114418e87e92ae2584c11d4c2d946a5b8c61683b307a25b2aaa4d19508c130b6b71917b0fd61f34b708a35041e10c420d8b6111162224443886d125623ac52d831d06ca04645bd8d951b6219dc0619549020236ecab7963c94b759dc656845c946b28d48bd8a5b2e9a1db43c782c9062230b417f968707d15d3652d8a3522f610c4ba696e107d20bfc32a8826ae671104b995729a27e0412440c8810349361e3399728996f106c65b4b6188362d843398d86adff4edc01e96fe94b745ec21894612dc228d452d96d096c3106c6c381d1283e04845b0574f88825292ba6ca3506215d26339841b2e5304840e856e584a63fd2120c24106055b8e51a8d64adc328d4b43c5731ac954260b39508a707564406a869f0e625a1a52dd6e51ac928d61858307187e5d241e7917b08d25cfc51a952b048656cc03a81e514b60b0cb704a5bae9211a41e78a352a56090c03a81e522f65cfcad9843110460d64b704a35a2f65d24b9f8469079e0f742188a5b0eda0aec3ab841323460c841a488250c9e4e0c00880191469296eba483dd079e11a4b71917b2e7e10c4411952f0fc60d2432786552cca20cc8d187310dce38d40088a35946a296c4db809d2e515b8eba4846922f65cfcb8f83cf109a035432d94272dc55d2e0909548ae93578c8bd57478022008c09e5745889211b2ba1c1211b615c46b888d3cae8339246e7573f88621fa43c58822ae7b101c236573b8186073ab99c885229a5ccaa77c429283d45ee8bd94ef08963592b9cc2c320015cde214917eae6b47ccb0c570990da5cd2a77d4ef2e115cd60728102ae67))) (q (ReplayFast.packedGroup 6 0x104ca3493b8a92b108433994bca8c31a0c2db4db982ba36e29c1c3db2a314a1e100928684c7080404483c504c54a1e3bb96769acb0f046b251b981865ca4a0f51a984a63b4a8bfc0e32949231e34e92de90b754cc23642e3a966231c411426384c60ac445f885b2291098e3d7826305c64522592c31716493f2e20e881c9ec719647b14da3912a23546d14db38522107c1fe4da3862e0ee4b7b4bf989fe4cea159cbf90565365e1dc8342917711141ea846c855f22ec1fe832f055d359e41d91529a7b10d4a30415782ae30fa697c3c32ca2532a5ffcbff1b4610f46fa962482af34bc0ab4cadab9e58925e3c3b52c6d2bbe31686ae865b468c21a8aee851f10d42094157987e2f1c147832d02ae10d4bb496e6851f02ec6878157065a10d420a83ff178e02ec147869f03d2051c41987fb2c364e0c8b88cad19b634f269fc5171bf9336e1da950285271a042a982930aa1335e38587f4964b1084592881892ff0324167415782ae25fcb1e80f7175b159c79c4ae781c637ba1a0c01d002e03c20abc0bb1a1e055c1968bc701760a3c1a08cad12fe2eb4b69497f865a51840ab43418682058c9dc80d708425184b6749498f0a1e2cb09438388ae071c8d191b9104d0d0634f845712fe4ebcb7a842108ba23ac46696d30f1e466c3e6972b038e59fc8d49286852b006c00a80f4851f2f1c6b2415782ae5b9c5e3976882af5e4c0ab8bc701761084bb4829519b6359c69f843f08c623a447588c111a2221c40c941f1b66365c340843f0d3e115c0e380d52b221e6c3fd8949028e4ee406b82e1051e104cba6957b1bf90a565e381572ed2203c2108bc7065a02ecac887fb175a336457394d122fe02dc05c80bf023634f418b843f1aca118c47488eb11a2237c4668995070607cc147829506821f5c3e88aeb04512b9e210888711d649546b241578176343c1b8869f08ae075c5e380bb01aa5644bb4938302c60f649dc80d702ae371a149c48d0ad1055e0c397690f36108466c8aeb15ce359421d90032bce23a447588c1110e335c17094d122fe3f2c14980bf023601840ab538392fe583c80e48e791ce5432926c3b9070946e63c29382a29710fca614e3da372532a6b1c4292db135762108819237254d25d6cd65175a34f26a7c325075134be182832c99cf106cb474cd7a52a371a662c887103132f640c91a72a0931ee1e1954929952f1e61f830b06592c960948b24865b0cb464b4bad876a343a55ac2f52c310cb661f832d01822eb463d924d2cb6585c55a4b5381762ee4bb78cfe956b2f1ca908d2e865b0cb4069845b81824b1a196c0c1175a02ec63d832d19ce2ee421e952119fd0cb663d80c1065a3c4460096412f0e3d1a196cc7b018210945d691f1065a300455a845b2b052ad606084251ac635746a78bd30d2254844cb810107ee18fc433886923a222ec2af87ab056525fe6b283c316f50cb68f8832d046e0dc4168897f01762d4c1ec8ff51dfa07c465e8f6702360494b208f3300ba08b44558c0101b2039455a83ca97a75a4c5e94cbdad4a1a1422680452532033400d801d053e050c18187a50f463e94412882108021e24b0983a896a72d4cbc281cc96a72214443914d11d62d4cb5a967096a72f4c5a98d5d1a9e32860728e3c98f75ac41964c538cee54325f6c76d2a5d2eb65d6832c8217046c0854bad861230fa196c32d192d230e05d8c53084244f463d9141283d0cb6196830e91731144b74432d818210944bf842f118602ec1968bb91a1a3284071829108965b2cabe88b92a210cb61968cd711860304212897f085e2eb41fb8cbd056622fc42d96ba975b2eb4060952119890cb6461963d01820cb422195d317da04048a58996865b58f4148832d292a224c3cd95d3109a1a1c0ef549585220cb4a4a560fac1e0f92bc9c0bb1a1d5e364778462865b0304443832d0c82553abc5d6a905c1230e461830eadc7113cb7148c3918602ec629842112fe10bc0e3844923465d7c63d941f111621b489e95dfad520402461ccd912fe10bc0e3844923465d7c05d842f227a577c148841f227a230aaefcd0d194255f467a84252b0f5444b4595869187370c4618d9511161de4aef5785823e2dea65ec76d0ef209fc65e557d8eda1de413f8cf4865b109444388bb07fa073419682ac83430684444497f92fe371a94ac4292af936e6191929492ff25fc6dc576185ea0c3a6dcd7691b715d362bc8577064d5d0e21c95d0aceb0beca34497f9b8e30fc64b830919b20a444bf539b88ce37f2429c11b024a214a8f1c70523c5266eb3a899a9b4f1c0c11048b39b4e0394080886710d2453445d962507ee0ab2435c2e527350b8e459886a85bf0b8c1fb82deae671bfc3a986d70fe15c6668783c516f555f6443899522fe0ce48ba5503aa062522a9ac1292a69540eabe845c90331084339812903a10d0621188192a060d02b88c88711d65b9621c8460adc300fc09d56d9a9de469ca8f55f7888257dab43c113064d59de060917b2be553ce44381d0a803013ca00547b82aa1a441c294f303b9346e37f87f098bf317c67083c11a35317e1db83bb19cd2c968dc8342946b003400a809c8fbf13a42fa4573803a003c0674347abc60c4a11dd6e5202502ee1a38a3501760f3c1e8831281775b841a38a35017610cc18e844d0ae608ecbb08de6847702ec2198b250d0a) (q (ReplayFast.packedGroup 6 0xc7ca094cdb99b618243098d74847708ec7f145a58b4a5312a72d61908ae4d740f454c3a4c65652a59c4312c8951ee44395e4a8d343fc88a84cd1da14f067f182ab20294cce3838498a2a32f5c67a8b8c9a9f11444028d4ea16f04cc02850979e723c0c07e8e7aa10301b402080a0a0ef22440ee42b58d1a0ad40ee506f887a4542758d613106d3a861a8961c9d230c749e04e8b9d223ac4745825304be3a82758ce9104c2095c7504e8b9d1609648374e919d223ac4127825b1d413ac684b82511d613a46840907704aa3a42844d089216e094c12f8e9ea16f3a3c12c9074a113422476d8251216d45f658a8613185145ee2f381e89ddb1c2c3f74c5f98be2ddc3008b729c6b1034201836c99c333846b04e118dae16026f9c1650c4e17d26e2d14d23a536968d1966b0825368e8be84649b2b1b5c36587ee9a4f07dc0fe8d269acf1074b7d96ea9acb2c343078bf69a4f1b9436997269a1b1a3421e8cff8d5622440ef4cf587762f2a670c6011ab5336e5bb860716b532661b487c1192f5d5cb3e4c9592321ab262fc6090c1e36ba620d5ff08c9300634485cc97ff004cb194be38dc61b644064bdb802a00240a142d388860b4a5e9d5e5232a2a725dcc6e30da21fd25d6c45705f52b96063877922f6579255bc0c70ef2561a50cc4432b5d285e0e3838f03d9278632a8bed0ead0e063418fa510490b4e8a688d111be0764169838092ef115418848d78882368a461c44b27051ffe20e8d66873f1e94406439d805e38421cbc341156e1b9a1c7c38b082503c6078975287170e7c64a43878872336a196c22705be235c1c3426380165d92124c1ad03d1059e005800901e5055e0ab824d0176098c0b3824906220f8c14c8455072e5da440a84351a7a159c707832d08260e3c1c5832510624ac43d287a3104a209c50b93c513c10e5e124816702ae093418896b101760f8c1b8845504c60a6416883b31c3e0e5c418906d0f361e9417782f50f4640247a3872517a6017411a841b17fe119445688ef121e25ec1ce8ff3057e104c50c87ff20d50e7612987b4872f09341cb838f2012104c15f9724849302ec131844b085a09241618ae504c6092415b82c30582059c183842d0896055c12680bb118654dc1f3839d2b2220cc32c963d01ee5b9c7988f3f1dd6310406188171a4e3d0c1498798873b093422580bb12ee03dc1ce84130f920c9c00682210d961b344068dfd16a71a6c41a49778896071c995959e9187098c12482b702ce0c1c216844b02ae093405d83d71186104c1c79591106258f407b963f1c9e0104b0282209187098c0b3830702ae071cb1f8dcf12ee0e76b1e8dee8493098c183844b02ae09341ce8249118620c4b1e80f7175a593a461c157049a09241318307089654dc1ce88c316a65c7c39586cf0d9a203434d8bb881e3006c00a80f087274644b1886628493098c0ab8167073a0c1c216844b049a0f5c1c988331062196cb1e80f72c7e393c124965d175b5c7c39493328727098c0ab8167073a0c1c225824d26f2230c5a9971f0e022f6c37e864f0cb2196c1c9963d0aa62eb25edc15704c60c1c0b3839d049a4de44618b5308965c7c3668bb99bfa21325a9d63d2cb9230e131830701ee0e76183842d0896564406a869f2e25059e0ab824d0176098c46182bf05820b0c15b9525062211540b397691a7a209c41196d10caa1a0c3868c5f08260c949b74167849a0c4422a81f70176387c209901d18be5c64191839d106620c432c87a505de0bd45ed83ad016a01040b380250da208821cec24d10120e745ed90090082095c110870320bd2b96a9788230c9e1a0c38692891065230e0ab80bb04c6230c57297691a1e34f46b296d095cb093480e8ff304b60974b914ab79c6a007c0784a1983ee1f1450bd45b0e1a56c24f0c5672cbd230e13188bf885a5492459c50b0ad1098e13194c2903f030421e952085f7071c8d1975e85c71a6ca9f4263992e22cc21780bb02ae093417182fb04c6207c10088bf01823be245fc8b3085e02ec0ab824d05c6034c13f8df31fd1207e05d8ce101822d4a1dbc441076e0c5ca3d426382ae093405d88b3061a207c1eb88bf04c6286245fc44b085e22fc91e883325620ba43d287a30cb654bc41291a308261c143e28fa50fe922fe217838f268e54bc412876d0e0a1d5cb30426382ae02ecb528a4d15ca26dc06082631e21207e0ab824d061a02ec459842f05c60bec22588bf247a20cc95887a505de1e8c17a865b2a5e20941d491a30e0a1f1440f95c913c25a945268ab7018208040728eec917f0bec459842f101222fc50c8a1717c6230c342827f0f06051245fc157049a0c3422588bf106a1e8c40488b3085e0bec5748aed180236940a280e50cca265a45fc8b30c9e54bc21788250e0a112c32d91a301760bec45f8a4d177233fcb0980e50f06265c33b8cf4917f1094060844b02ae22cc327952f085e2094382876d0cb6468c10082b1117e2234a0f8aed1b2a1e0cb0942fb889622cc21781c72b22035434f95e3275e07a417d96751a1a104c9c18c958226300a17dc2fb28d1300e3e48326916702ec6878157049a325464c94e50842080464c8d0d1166300a64acc95192d3436b58830c992b52cc05d8dc51a1a3254a598dc2a987055ca5ec24d062552ce943815685f70e3c1cc841305f64ee2a34c38f0732) (ReplayFast.packedGroup 6 0x7a23cec31d079e537a255caed01c319e4bff980715565fcc237847d08f2254c4aa895912be23048e88887132a5ff4436897b2e6e53448ba9429023202dcbde87cd0eda23dc4808c710aa6268c32a8acd156257c43b780b90d16285407087d10f762924af689ff0956039c3cf82df020609643da44ab942a10a44078a31116a0c1c17f88e514de10e452c40e18dee21444b088530f3a03842558560b00f5fccc0389553013221c4ca94d10a4a50a2c03c6792ffd530606194c0afff5ffc355580582325cdaabac5632ae9600e444892b0b256006bff86a8aaeb19f4aba4a4d81762932bffc68b1589469e8d39428affb221c4ca97370b1e45d2bb2c47908fe19ecbb285b92ff71f3408c9696aecb11e423f9764aff31a5c8c857f79c3e1ac43599190aaeb11f423c95750a9a1db4b59c0b72d6650a2bfac5890b165a5abf9c47920595fc632e854a926b134c3778934afdf1cc4988538f8a021d621c8c391271d5fb636586d50f294d3e035934ea62b09b498a53a1a2ce49449d093208e8b1bc43a257eb8d321ae2bf4c4270eee19ac40e57e7808645aabdec6f32f795f76bee903eafbf5f7c5c657e5afca3eac2e4903aafcb171c2e28fb6afc75f847b485891ee95f862c6858b205153c62dc94f10b755f7e39f8c04afbb4104264902e8d6f19ec35b539389f64e4abedc6970ad15f6601d8488afaf19fcbda53638f5e4d8a437c42910de50a2bead44726b5491604e80a1037218b40da8c969bf701a46fd51b385a24c122fdc5fb23664912be9c4e921015f463ba877718f95ef601a97bcaf8b064c9fb493592d625a44b791c724a2218c38c802f26265f14ad484af24a615ac34785130cde24d2be7c05b0056065404857cda2ce25a4bd457cb83720292a23c04b288d49e612a9278af9301e4acc477f8eba1ea43bf57c7916208d2be2c057031e519aa2fc04b28bd5f0e37784d3262545868b08d44a6c34d8498957c18dd62682ad3c04f2b4d5efe38d805912d225bc8b3925110c64c0c258814d28cd5ef62929252a8cf134ca3347438dd61d0abddc62525cd5ee62f294acaf6f51642b1946aaf6b10bc41256f78cf65bdabd9c06b008209a405057b1911e53babd7c70b22b15eb609e952d02855eae3ba8ddcaf531bbc262929eaf4f1c0c13e82c304394cf6340933d0b7d38ee38d8e3a9fc339c412f82591fc10b4e21e8417062e117416988e8af4b04840d08d86af47038cbce57a1887a1a344b6551781d6545abcfc4270eee3772bcec68d0cd620e467f579b8d1a3772758c44d1d6134360728d0caf330484b9b9785924656ea9aac699089207a2892c02f0de612224c0c6fb2249236e218918126a91706034803f0b81236690c943e8d8b0ddc1e488d911b6459c36248db91b623644c091672f091f76207840b074d17be2f794cc8d8f1b1c3ee5243a4864c0abcbc5170aa15e56033809eacb309f4b2c579385824ff2b2cc2c12cb15e262e19272a6b314049ac52738e4e49cabc3c3712e015e163ee86c728391f6e01d8589066e1f6ca1f57778e3e2582842cfe31fea094473a420d8076083283ed08520fa162483f576fac8644e2addc6012b753ad634085529d573aac2c48eb4aecb19ec2db575f849e3a72ba9c75d0f01362632e86530b6d3226644877d1b115d3622180e30d1a5292b9dc69529c14c8eb209322ae4f5c9c7498eb3049e3a8ab93d72704b6095483c5727a106094484c51bba376185a92bc6810b6d449692b848aa1ab3fa4892833721a95c9629783070f4d532633c842929915c8e215961b08d949c63bc8c128fb749c43ed5719839e5c4e49186a6adf719f497286b4adef16dc32b86b8adeb10bc41156e98292110415a51598cf618748ac55ed8862083caf6561588621034b0a46a58cf21a948e19174adcf5cdc98681dca9af0c741e994d6adb3114c34f93af03d2056c61e56d7883a1ddca7c8a9cada71ecc4bd8958ada3115441856cf8e5a12daa1dc78328755aee3c487e710512666a8287d913315ad621081d0ad3b01c4ac6569391e61192b47c6772e754d1612f9344a85f00b4a174579883615e2b24c4412c9136e61ec8db8acfb0f7cb6b560185425802aebc67b2bad391e01b8e4684eb1bfc13a5579884255e2b3bc02d1fd122a603288a8a64b01bc99253f380be4fca6eec66b1bb9542e03b950aacbf106cb2f567196521824649566b86ce4bc41b25661884a074a2bcc4250af1045e0ae8116acbf55240e95413825a504ab2dd1a71295593e21e95aeac8b038cb4e564180260024066563fa0ee1aaab1ed1f30be558ce12f8251215d3af687a8ebc9d93106c4b64ebd9d7a3b2476d5503aa0616fab18c65d0ca616eab0ec4331051586e20383ff06cd585e35688dd08c9583e00d800d01a157fe2928f02abf3044409e55e78a1211e424786e698df02c42094579885231ba18fc579063d576626990eaaba7071cafc55cf8836074a87ad5cf21ea131c8844ec9898a3b22ae7c4cd09a6437a956d2ad236637a2a09c57d282556c68a88464ab0f05acb975511af125442ac1c843093212fc385836aaafb1bfc38183669aaf1c0424f4b4faafa2d3c3048d56aafb183c3008b50aa6b2fdc3008bfcaa671094aec5519886655c44145511843e5ddc966836a95df0f7c09b8aeeaa07210c1b554c5842201429d2c451074d0c7e18f93a4a827))))) (q (q (q (ReplayFast.packedGroup 6 0x3cdc2e28f3aa3ef2b1400c801f15362bf43428b61232203ccb4d89ec9493150436f86d90f4e0b442b38a48951b29ec41f8af494932924546903f08f640bc2a08aed14921b6436884790a0e1414b988753235a093413b85c31ff61c9c03291f6ae631b64368847b08f25cc42825831887a5bbac17c66d302560b60708a7c94e760b4539883d15ed60b641c883f14f960ae336841b2f4160863359820b0535c4c40c582781c227ca440cd8702422202c12c83d01c1608e48b8958add720f4b75581f8982607ac10c41d2f41607e31d8a4891bb2374230581daad628aaa3dd47b12a9606e21a8826b01345c4c044b61838e2d82c0cc66d132d605e1288fe8b02b1a6c5f158138d4e248cabc581191221a9ac07c3cf08d945fe221917ea35b26f43048adc8b2b2064a748594a2cb46b44cf83f522c95f8ebf18f6eb01b0d6c2dc580b88565d92c04c6d90dc62034c03c4572ac55ffe2198368affb11e423f87eb2fef1a0c2df57f5898e39fa6f9c69d1be55fce23c847f2f471a0c2dc5195a32a0742bb2c31d079e0da264acc9513395bc620e96f0ae4b0c741e78445074d5c6e0708aaf14565794b8cc9230d595976743825120110ede3fd83b6acb7536c8e88884aa03414c80883371fd544d682b902d0b163de2842d71b210938a64aa89952a092a3e090971883ab14942c781d4950f03d49d74a7f94fe2a1c36f86d1151e1e443ba8e152ff12a5e32d86b88c3719fc23e847f22691506b928a970ac6186c2a0867f0dbe1b643688f410816196c20288271c5220cc6fc8dfd060a1d4a7a0c67f2ff12a8e33f92a08c37150436c86d108f611e430d87510ea60a24283461baeca150436f86d10022007c3c880cf0aca140430d8019003e3c2474080fd2a023cfa30dc011003e033c55180192a024ebcb2d861b0f561b7c36c87752cba51dc3d38f40aa0354040795741a3625d02b2eca110eea0c1cb2e4aa395ee53d433e8aa30dbe1b443c8867b00221b8c00f80e1019e030c78488170fde3c32bb2c6d90a821b442b18750ae63026c3a9572588f611e454b85070a821b4436c82890ea52a5e54b8540acbb29a441d8aa294b31a542f9454194b257842a095758032007cb2d93af2a034f7c06a45418a8211ec23c85050ac6578457a86df0da21e44008801f019e55d4534950114f955d641d8aaf0186473e78487af1e0d44d60e391ce8a83006400f85412aea54e22a0d38b0032004400f94f50cfe033c07985410c3727cc5578ac701865b0a2a0c6bd29ea150433d938b226a1a8436f86d90046004423c844b2e4a5eb45088f73202a409c82c904f0332186ab2dc019003e03cc07089f3158e03947a3563f958a27b450280e52cb951de54980e513a94e2e35e856328ed28465088aa30efa287a508c7750eee284289aca4908f611e489a8505151944d623d80110dc611e423494770a164e2c14293f507ae44d497494f50c9e20caabad3df0a5d540606187751e1151de2b2867d2fb61ae29c5c47b0032004423c938b0a155186bf28faea26b11ec23f90f58d2a17d252cca491519293622494768a831b7c368854114b1292652490f5149a44d4a30847b2a02133c819550188f611e480f546188f2130c2649024a39f1a6433151a788a6558a87ad1a721ea2934144904ca34f469c26284792045469e23d9030a1eb004400c84c101422932870d0f50996135426890e09d971a6c3314ebf8986132475f498180762602566c47908fe518254dc83901c129365268a9b0986132c23c84c9159a3afa565c4cf1d952a6e526847908f6130436c86d115363ae426787511d952a6e526847908f6130436c86d109aa13443a890e094b319fc3c84a4d88f611e48119031098e39f24e7c68d088258fa4dbc67d019d122e07289ce81c303844db848a949311ec56697dc936f5fcc23d903d098622d482b448b81c2130423d8019002211e4566848b203e40942668e77014211e4245847b203e03845669025099226dc3568955110e5cdc2668e77204613044ca9175149206e480581af1f524b2c1378ff694930064008809e936f2934245847908f6407c0708acd204a132481184cd1cee20541948a591ed2047c52489b70372402a52cc023002206d409d4a4986521b44371847906721fc4814448b81c22b3426080191492131c26184c5209a39fc8d39013091602dca68933b110e223c7b88955133e1ab48ba83391499122e0708a49098a2b3426084c3209a131c73f91a72026205401180190022007c78380352a024ceca11809f1ee23ec40c38109091625543568a4d15360ca465e8a591595122ebfe9295239e2654bfe91750dee122aa80c6df0da21474292879120b1469e00c80110372027a524c0e108f62b3481984cf206211e4adc88150da211f43718a490f9a1fbc2d286870d4a2bb2524c0e108f62b3481984cf15da1ab44aa88872ffa6024a688ad3155602dc52451358da21b649ac4acd89822a5e36c86d10ea129be269973094b3205436886e30fe2292623e847908fe1a042df855302321db4518d1a72e6d285618e84312a0127fe34891349347596caf2487587a6561a255c4432f45038607084ab15d9161e2c38874895712ac45ad7f7209512ae4d18a8d2aea12ac45a8a969347004400f8a8d2aea033cbf997f51e4a030c55548b59ac62b32255ca8d095618a4bb2485188a6) (ReplayFast.packedGroup 6 0x4dda36fc1b3014918ee21e841b0cda590c0e9461b8aea18742db41cf8242073a2a6c44b2ef11506206840306c90ac610082b088f73e9c73a81891ecd088e58a8c1f0786309a05ec00d258900660088d4f2b910046008801915da29cc508863b0179004600889ed00322bb411186df0d1a2844539866d304a11ec08c9559227111fe4aa86aa88f717fcbf98afc844717fc00c8aed142211fc23d869b0bea051c89b914d12a61a3453980e18cda1aaa05ec01113d9008e2e5903080231b8c00840198a82004431280bd0031007e495891480331a5c51340118a9a03840088a8d15d900462a080bd0032007c34b8a530cf619f435980110c36035407940118046004409e801f019e2ac44d88223152503860708aed116a150231dc43d2aae2b12070c63b135603844de49ab8bfe29fc01180112fe62b343f5813a81c318ec2a680e10cda2554443954f145628344d58a7d2af2290cbfe966902321e3cb478a68945719b44aa888712be23cc31d841b03a204642328a2b2ffa29fa4dec66d300118ee4de863b02422b4a31dca110c7619b489c888712aa600253dd3bb12a929ce2a68a8c94a702f46fb97f894931a5c4174a3da48218d2515c54d137a29ec1e18a52873b096c1ce4a27906a20bc2288be2943f114441a4a118a9a29ea502cc192e891a1e34f884c8a9b28142a68aed14fe2bd434380bd0032007c69e80f3158a159c1838f59147928163438019003e45749d749f38112040a415c3cf24611b66803906505b23d12343c54d15da1b6405e866d144e2134343869b235a20ac35349e5879e578a213c4270eee5e6a4eac089294926deb2e8ff290630e34209482baeb6255236fcad30c022b7236cc54d0dc61b6436f8aec8db3578c1eb86d88dbf44844f6868d0dbd1b8e05e96190d3e602236fc66d01c25564c0e46d9817a112c41a98150da3112c418463b937a183c569461b8c3611ec817461b9e7202f42ab90448a9b02f4297447d889e07a223cd369231911beb1b964e87b75c64abc42fb8c1e2a3a111c0c302423bba05ec22313e62924008801f017a0bec0668a1085f719fc7a08405104d02f62378223017a27cc52485ff15da289c54686ad12be23cc4aa80e10a9a221c1ed82fb0d0a49121edc47d08f20f6c212866d1536074a2a6d82d304e28ac245c43d153911be05e89f3149217fc2458aed151a11ba245cb6113e62924008801f0c3626dc508446f8d5a2554443956b144d0bee3568955110e579417d43db941a579453442fbb0562752111c0bd149227cc36f86d10f26088c3ca8b6105f62bb45468019003e387c82591910a865f6c78884ff01e63a1c07e8f4685f7292436c847b0032004423c801f1e8254f4acd93df0ac656e46f7848b1501088e36f86d130661e5205ec9f314921b7c368847d08f25a9455780bd29423d04a73879523aa375a05eca4913e6088c557844b0bfe1b7c36c86d100222bb405e88330c9e1a6c8df8a1f0c6218d43d3854d07b6566c27f8e010612087c7458a04817b0bec52489f304462abc55e842f089620ac05e846d07b710bc01186e307ae0f841ee830d17720c9c9a38824817b2bb421796a50dbe1b4400c97470c6a607c2e185e72bc64c5405e879523ee279205ec47b08de09fc7b990351e123ecc8008aab144e00c405e8063021207c49bd927285f72af452489f304462abc217844b0dbe1b4423d86e30d3e0becac8959f0f2a5d1c31a863b2dea170c8f885e7177207b42b38fd5230e3e748818a73216209341ed87272582434255eca4913e62abc217876d04fe2bb433685ff1556289cab58779110e255455e8af78d161a9a557d6a514222bb453fd1212ae9284636f86d10f261a5c53f867d0d6628448214a7f8dbe1b443c9847d08f246442a98e151423284457b8a2b0ef22aba111c22314921b7c36c8a7f2fee2784b988a049baf006400896a5013e5d0253fc9f3149217fc36f86d90da211ec00c801108f21e4cb528eb523622bb433d862b0c5229fcbfc809f0ea2375c7094eb588fa11e475a4a1f88fa11e4b528553237d088e34b8aed0dbe1b643d3869f0c9e27cc52485ff0da20064008801f237e49143c992412bc6088c2a680f3061252048c9963e93cb2af44f28a1f28ef0394c0c5245802211f423c801f019a154a8dfc6df0da21e54a9791b1ae3644868908af710722bd2890c83915f92b1e21d8462953702dc8df4a738db21b4423d8019002211e4b1c49f38dbe1b643d38af50da2004423c801f13e6033c1838ac70f2246c4576856714e62a6c8798f212242149455751b1a36227cc36f86d1158e1e4436c87a7003e00440678a492ff21acc17a96b108f257fca3b8f38a36327cc36f86d1158e1e4436c87a7003e0044067829914920064371840f080a0b3c1828221248a5d02563c6df0db21e9c5248435158e19fc7a08827060a37445024ac78dbe1b643d389f3060e2bb43508a8d2c3d27ce57a8d3d0dbe1b643d38a49060e0064c1b8aed0cfa5fe445a8b61236229ec41d8ac72d3627cac1bca732ae957fe81095ff20855b4eb6986aca4c3521c930822eac731d4cb1c57f788fa11e423f859d0b4a5fda55bc425156d60d63bc95808a9b1b7c368847d08f25a942a6854f30671a143c9573186121e9a524ca490a822bb436f86d908f61e9c17a93af15ea2b148fb89ed0d3620ac0728add1e8a)) (q (ReplayFast.packedGroup 6 0x7f40fb8d26a96719f49424d2786ca04dc69353d5a7aa281aa44c6230d7950ee34691d2a80b19acb755403ae0e11824d3c1c7134d386620d95492e9133ee22781f903fa05dc70c49c9887a10e44e44a57ae6e291e08c9158947f183c67d49b395f220ec57849a788ae468a4d2c9a7134a26ca4d3c121023e291a2dac5b5147e295c1e189a6a7cf1a34b2253d594c61ddc52e53a595f24e5e52787d9159d4dde224842f2345269609489a498f71b8436d883318f620ba7f0c67d29b139c67f08e711ffe09447f653598db61b4c0fc81f71fe64024129825120be4d647434a419fe6407419a8a40a6df2824007801d019a49e60608f08946f038c51b526181ca0402916c6db002e48b2921c7cd06853be618b8d5c9cbb022472e4c7b88aa1e9a520c3372d2d15ce007801d019a34f42b949a9884231ea2dac5b507720ed44d445b5934a0ef452045af8ac61af21b0c1f9001e005c0fe81f7003a0dc49b69377049a4f9c1b087cd0b5e11441d385b506ce0dac21580cd034e3be477d809f0df21304144830f1e0e0b4438d92608b6b293c1b093e726da003c0fb801d019a16d2778c1f903fa4e922dacef9066e3bf22d7d3e703f207f49d281f726ee07e49f3828d06c209349b6801706e24f5477c8efb1dfa392c37c8337005a082c44e88a522ce218c98192791e023c3c2d7935d1e0a1304aca4361a72e500c9f39377049a4db436981f9001e07ec37281fd03ee00741b883a9074e033477c8efb1bce3bf49b7858306c216b42d48eef1dfe3bc437d8df1113a22948b3921d2606122478084c126b90d869b6800f003a500c0668de703f61b94369837126ee4f9c0fe81f907520e9c209936f1dfa3bec0fb8ef9049a3c141b08eef066a06644dc816b0d5e07141d792431e010d862c183610b6a1fe477f81a700761bec72584d129864c4a911c335248e06649115403803a003c9b680cd1e194f9e9bb936d001e00741b883d107b203340fc8efb03ee3be412686d3001e0084372813b1dde00dc9f3833d1e1a1fd40948287050a3c1c725871b00b24c8445588af238e218cbe185551dfe16a478253e783f23bec0fb8ef9049a0a1c1428f071c961bc438d80592c194dde501937726da003c00e80cd03f207dc77c8efb049e3bf29bbd36d27aa379c9bb8312a7ab003c00e80cc9c0f381c72482851b9d4eee07e8e86a0df41bc2325397889a1114187537b87fe0e9a7fdd8171ff54dde222846b234527d606089f4a6db0304511524d862e493291ecab124792c961da8b24a6d32b4c9d7535b846e48c29a6c1032aa61aaa75ccebf1d714d1e0098009019d4c5622486992e564d54a9c81c7085e52842368765106137d66fa81dca5fb19ec24691d50c5219742dc52d1826e45621b4c31d07a60da2962c6770186597a960c80f0ce221ca93dc45324d549b6b2d941ea4c71a3c252856085430a84a1d52458296182415a522f8dfe4732914c6090d5147de0a28832a3cb1e6c29751bf900e200c37351b1ae060034a1151ad81825d54ab55191883a53e423151898d2e112c41951878eda59a28bec119110e5cda2dbc5bb2b5616da8afd14d226d457634d882ea243221c4ca97372312206a868c433104941de8a691b6a08b1a5c33f8833028a20d22cac67302521652800c3952c590b2e016825100b2572c99042bd857a0b2c2094fa58e561f243734f59813202540124f418dde016412c948928cd3ad6056804500213ac61b593fd18e137deb28954e828b1cc441387610289375e0c48a269b4b1bec51392632fb1344e039920499f7199c3544cf78d2a4e62628c68d20ee1a9a3e9c6f708e227e410587d30ef530fe39a82ef0722091261ece9110190046008915e97c700447584bb980225b625b0c01129652bf6008951895eb00446d2438180220e024a4c011129105ce008817295db00449cb4add80225722569c01118792b36008964a958b0044b364abd80224f52208c01108212ac60089612955f00449364175802205d2555c01123c92a76008957095370044a764a93802249ea547c0111f49229e00888a6828b00440a246e780221b9a012c0110049262e23997768a6f1c6c02c86f104b600b429b9321131602441dc93e7290d262e37892f48a6f1c6c378825b26fd0c7e90186d50a3504c65498131263a210c298902e82630c7c42185190a625164a008537026248a481788430a6214e454d4537863e1964a2c88430a621adc330865d28024d6c1ac9173205e500c616903f22fa30fa18fc0111086146429885370cba5164a00804f0e1e07dc54e898b0146009418f9413295a40ba4c5c06b00d22a3c0368ff91f5640d4bee898b20652a76421853124ee40ba549c8430a3214c4a2c9401153a4b4418f8a9324512a76a2c88430a3214c429c9401205e5ee418f9229153701cc84b4a9380da40ba547c06d201a029cbea46c78dda1b1c9b84a8d8356179426f85ab0c6d2a06025940494ff0994a014a7d84f65f4a539d36d28f929a60d884f12b5a4d3429d85310bb9294e2d5922e948701ac1379350933319c44cc4a2b8086126a513c02d00ae0242508c10d034e00fc97e49758e2a25d43a14a0d876a5b924f6c305014126f64de89ed18a21dd462a49ed8efa1ddc67b49bd99f631643bc8d1284ef01ac13b93509363135461449ab85da570248ac069116b069c04f46e3807e) (q (ReplayFast.packedGroup 6 0xa848df49d18d3646fc41949c78d361f2e217844b12490c9619287ca924b47dc42648c98cd6311a31fc43b0c7a18fc2af88c9124a0fc4afd48dd91ba1aa24e2d07712a507ee0fd81fd0896104a07dc9c503ae07e480482d10dc21b6c00b801d0f4e03ec83382d91e8d271616886e10db61e9c833879f01aa275a4dfc1fb1c3e07f420981f7085628b42358a409367115451c46c9907629da31dc43d178e57da2b9d199200d0d0633680c1140e284c21c868b12d9008601096b113ea0d042b9883f13c62ae421e841b195a1b24a904573868227d4336841b0ae618ec0e9888712aa44ec4eb4573868227d40fd81f7016e030c060982b136627421a0c9bf14ed00864fa89bf13ee00844ef8a32804327dc1a089f5004220fc2b98a0f1dd6030c364c0c113c100864fb89f5138e10ec4fa89f70042271c50d866d03f607dc67386c9228a274405b89b3938a10d44d94a1b8682038c7a349c7b056271a4fbc9a7137e10d418749f580422ba204ec1b9013926fe4df83070612003c00e80cd085e111c8d186db0da607e40fb8e031bce27d43a98dfe937f112c4df49e1953e34f450d49c39c0a37bc16c8e16937f10bc8d189bf0682003c00b857313c211b47248dcf050a27dc57389c2946728bc43789ca9453039cc0c4a078182281a507ca3713c527be210941e93bf03040618a091a7a29924e4c6971069269607185b5ad9a56f2010c021085e2722010c9df0d2e31ecaf086db001e008437289c9086a0d8440694bb0c4a050c4d285b507ca3d9a4e4c9df0d2e31ecaf0953d0ae619fc36d86d3001e1b9441388252b46566c3fa89c90c3a55024efc69718f65784a9e85730cfe1b6c00781fb0dca10cc41395a32b3627242058c3d0c46176c8d5856493931a5c00b86e10db6003c0fd81fd082620d4ba08e0b1bce1e9cacc92a52b2e27b450749bf838e4dda4dcd02114de41024d9c78f059d21be9f387d781c6529a364c41b08c623a4475914d110e074c31e866d13be591451946b7885219acbb7833d1acd11be3eb87d10d911186218836486ab10a441e83bb08c105ee007802108de21bc0bd861d027a0d544d2861d274a1b4c37287ef1ee90d561aa89b310de11bc0bd861d13921b4c37287ef0042003c09e81fd03ee27ba1aac9b310de11bc0bd861d13920ecc1aa417b90de11bc0bd8af9137e1adc4d981f903fa26e4a6c8a2903ee291c5038a5714b9291e20d84392dca45f4a0149b9948e26e41de8a5e948f07e40fe94d914530ffc40583a893931b4c00780210dca07dc09e96788d6f05ec437846f08b228a435b49bf90de11bc22c89bf139228a68f885b493932be40bd89b32a3126fe57c817b10de11bc4d995190d6f1b4c00780210dca1fc409d9159274a3e320bdc3b310de11bc369800f00421b944d9817b0fe204ec8ac939706ab0d544df417b90de26e4237817b13661fec34a89c90cf615d467b86b7245a603430d49c9876621bc23786d3001e008437281fd03ee04f43f7836d15120d561aa8e1915a905ee0bd886f08de1b4c00780210dca26cc553846f10de05ec4d98a29086e27245448e1b234528a61d9841b03fa07dc230940311d61f344439737023245649cb89ef95120db20bdc9c9076621bc23786d3001e008437289bf13660d5470c817b15aa1fc409d915886ab10f421c89ef19f6298a0bdc9bf07661a5420d84611c3223ac56a88870aea17dc0a3817b02ee27bc6fa863d145207441a9c7cd148d05ee34a83b3137e386456a85750bee19ec0fd8017004205ec0e389a708ae198c1a983552c61272657c89b310de11bc369800f00421b944e48aa78fe204ec8ac939693930ecc20d81fd03ee202c54489a713921184a0188eb0f9a221cc02836c95130ecc2188af11446295e6d1894490df11bc52b83b315120f4c553886f25a21f344d98a298836500c57c486f959e1b4c37287ef08de295c54483d3154e0ecc20d867313661184475888703a204649a1886f228a28a2437c6d30dca1fbc2378a571512106c33983b313660f4c553846111d6221c0e881192686597c31281f7280621bc2c68a2305563faa553c4372ac62722544c6d30dca1fc454493a5159e293c59291f114bd2a2631286950cf6186c8ac81a929c248b435b4a5788de2a244d98af914ae10dc21e956313d1295e33c86d30dca1fc420d84631ace23ac9d2888714ad2a260fc846f1a4e0ffcac39563139207dc4d98af913ff19e420d846322fa359a237c46f15f226cc4ff8a8915e22a9c21e84391582368ca144ac18eee4f54a6789c4954f19e4a768a22951327fc4d98af1151210f421c89e9299e297a544cad90cf2106c36d81fb002e07dca01965f10de118405b876d0eea23ac1678aa7110e10c4b9b8a4f274a47745608119067a4bf454484a51fcd27fe4d983b315b22bc4af88a232a32293c94a83b51126297ca678ef113d2051c4ff551988625362237c46f137153e6b0c82f5277111be57c846f29f2269c33c89b32ca6288c2188d2f149d53e64d383c3149e10c451189b32be22bc2237c017004205f44dc846f07660ef47788a5e88df26e420d8ad913d210f42375397a72e2694b4b4f8d934a3e329a1c1fd03ee4d0aa76c83b2dad2a5e32a8a96a9cf15ac2ca535b87a24d6a8bec7cd11d645f41b554d983fa07dc1b3c3672ff60d92a61c11929e52e8621c8ba09a4f) (ReplayFast.packedGroup 6 0x177c3bf8e8500563ddc70d8de31bae41245348fb69bc721841afd21906be41224bec1311fe2177c015897d20d21c2c2d4849f130b13c4824497d80ce417412986f11eee2614723494d8a7e41223bfc94d0055177e0988ff10056092c74285a3850a25c2125c4c100ce4174129822500560164266903b2092092c005800900925664787835f113a459c11882d101ea1b621afc02b1eee391c10490691c8a4182125c02b1c36378c830835f054a0aac787897d0a7e1b2ca3796bd0496168ca2a84bc86bf378c830806720ba094c7bb8037044a00ac70d80f9113a22848b3897304620b441af90650db21dfc800851d0d9612721afc7330f4e12dc36685df15a904c6015806720ba386c387827927f63c3c1af84c128b2168c4b88e85099a40ec09894551a2625d607e8f4492e31304be5435f8056019c82e835f04b225c21afc04f0e1e09e410f8e1b0442509c9fd8f0f28b641a4015806720ba3ddc1af89719d0a253627c92fa86bf1bb402c80310e8e08cc4b4896f06e2459c4318231012203f4168818703123d147db81e101e100ae033905d1eee386c82a894d1d0a1354015903b06be406c2f089751fe2013ca2d8a7f20d2401c376825912e125d6033905d005640ec1af901b0bc241544a68e8509aa3ddc378825f12ea25c4803497580ce41744a68e8504be00ac81d835f20363ddc82a819709aa471413681bd162621fe26e90488bc31c6c38a900720ca01e42aac26d23250d7e015903b00ce417482a894d1d0a13547bb826106be3fc429b93eb2446401c38a837120ca0bbc8eb435f80ce417482a894d1d0a0984015903b09aa3ddc70d8a7f200e1c6c2aa886312de1784830887f209100ae7bb9055129a3a140cb806720ba135401584a30e32016c4ba901b038a0984be793eb10be218c4d08ff122ce49444b786e90dda1bacad492d70d8241a483085c32fca0d7c6e582c304ca401c981949906e21e7c0bf90650ec24a445d6879492eb019c82e87191eee41544a68e85032e13540158e1b12ea3fc4027945b20d21bb42c689a127f209647db900700ea50b24bac1972689253682a90771fe245bc81d806720ba1c644ba86f11eee45f48cc901b2356241c4b7874704a6401c3a49065129a4124ad09060a357019c82e871900864dac9fa8fb6a33309749f5517d849a0a149f5901aa2df415483b8ff112ea019c82e8f7722de09341378285200e4fb480d516fa0aa41dc7f8806720ba25d42718c2904a644de8fa900692eb010c033905d1eee1304264903b209201b4ad08a0f20c20284832824d050a406c4ba9246a0ef4154033905d20ee132489b5077a0aa41dc89bd03b14fa412283bd04900ce417438c870f04f64fec78780431eee13d49d197b301423d14803806903e24fcc7db4c6f81ea0784637500189ba0dba4b2c5a928b11c7e8fa903a80cf019c27b9001273a3a12033c0671e8a1c047bb905520023a1493b804309f60a244b2903b20ca11cc02f871f0aae4124a27959d1e1e401c0508031015607c40348fb72fca04249f4500180ce3e967a28f8d81fa3c3ca2790489de31cbc75fd43d2091385e7a2965901fa3c3a033cf771c2e0024033807300e23a1481d90070056380c7f8827d2822369c75f905518f6132c715925f24e53afe13e8e4989ee1d6270bce171fe2412413e84f30eb138ae70d9595203645bca134e179eee385c91c90069c2f385c81d94312091385e6fd8e8504a200dc3808e1b2092513c2798f0f1c2e38ac26590551c924184104889d22ce5264168856901ea1ac40058ad49c9313cc90f4e2b84a20164048933910be41848f7800b1c45385e0ca81972036520482a4e039bf63a14128802d0e02002403780731f6e40ec721905509ee4c04979849f1eee41a42c1818902124f8a6ffce4720d137ee033828927c137d61308e849b47368c6f3c4ff2091368e51b8d2789ea412251bd055049a13048158d2720761c6405390070e9241946d1901b04ba3fc49ab9061129a25ac4b491c724a223d49b58f77146e3eda6d1c74920ca1c646d1803f1eee23d447b925126d64d047db8f4505da40026d1d38d27ea061c0d98fb727ee162c7bb40a78e32093412982571fe2406c0209357014e4fd483090691f6e16249b593f7120a06348e38f772f7a0d5c78782c127dd349e274904899f7284467bc7192f524e044b48f7724a228dc9b58fb694231bbc142827b04de406c7f8900713ea5034a418fb71eee28444b54c7b80de01ccbf24bc7832e06447bb8eb51f6d2ba633a85130c992b9e004920495b31bfc37e882095ab127424f8acf8a7614c4560c5990cc52ae61ac941a954f00bc9b046338cc651543588632953f00bc268948c95131344a474a77801a00240c04a6f80825092532c7292b99298eabc89232b4924fe20d893e94bf106c47488eb229a221c89b818d03a12976130946c93eb01844fa41cf8ce6073a52bc4cb1d7d1dfe375877e8e871c543a14a4783fa3e9251bc03f1bf520ae30e8cf68c37111441545038cf6186a13bc50304ed09ce139934e946706a4a2f4a2d85124e3a50dc6852d75083637d820c882310242084a138f0e5842507c4e924c9281e41c97e893ef071cb6042af883e0aba114c1f104510fbe1f7938893eb095c71549e388aa5df21c3c417070d278634796a293bf1a7ca724383886a0e0a4ebc69b00fe)))) (q (q (ReplayFast.packedGroup 6 0x9a638d8049098200ac42f886322ce25bc4c993711f6e41a408695a684cf00a4260959504d108ce1339446836f00ac0268e1b036e098412f901b285a3fc20dbc12f2076012411990650aaa406c0db8269930a4152119c12f20761c640fc807d0092130439e802b009a386c11990550a1a06dc80d826d285a3fc41348f0f065e3edc0c8936b24be289a197c1f90056013408691ed072a090c569897484d308cc82a8049098200ac29f92d320d2259c9a28969178e49449a08f448467261402441b78056066c9a28ff10e1e09949fd8dcd1e1e418401497c0825f21fc02440a39d6a3c3a024c02b009a4bc483486ed009206dc11980a31d0a04bc7f8802d287e48644b5826929f641843a19065065e4a7c81d807924250cbe26a84cd20aa40ecbe4904884d304bc7f881b700564bc4834804901463a14016943f243225ac4518983066e160c2d586c709aa4152097c0a31d0a08cc0fc802b25e241a40db80490dda0134a2c88430b0616ac8fa9055207613540cd871927ee26845ad8fb7005204bc09b80751e1e0094064929a814708cc015804d00d60cbc7f8870f28b209a4110813701450cbe1979055046606dc024802b25e241a419d802b25e241a4a1f803329163c3a19dd21912d6259c38f432f8466290c015423380564bc483481b70dda401c19785ab28b23fc419d89f50a6e3edc74281a704650cee015832f0b5651647f89007036e0124978906906763a14266802d207650fc546889d1f6e459c4c9433ba00e00ac19785ab036e06d41198fb7132622ac90c802b065e16aca2c8ff1009a53ec83084bf009208244a68f0e865f401c01581b70092013482a832f09aa1324742903b209201b4ad08a0f20c241943a1896922ce264c45a8fb6865f06dc39e802b25e2401c38d906900921bb4026937113ea25bc7db8863065e2454742432f876600ac614905500fa066c146949716b65164787813705824a6a0dbc02b203606dc7f8824b84f2019a0dbd01b049606dc13690068467013491f41b7a03612f4125804900564bc483486ed1c3a1c6c1428e85005a01640db9055290e08cc4b5896912de48648b3886301f2082c1188091065e0cec21f829103224e9a0dbc24b050a3a1402c871b097a0124015804d1c3606dc2d584bf29f6418482486df0a7e14c429d8111021a3c3c3198fb704124ce481d93a1113912f6125802b1c360a1474284d5099a415481d9049036e16ac36f84bf022214c429d86328497092c74284bd200e177c266871e8bbf012461444bd84963a14016804900564bc483486ed00b212f40c381b720aa135496a9486897b092c7428049097a26c482a44bd8bbe092c742802b009a386c2d584bf093e1b2c39d84cd20764124a2b84bc8e7700ac02685ab29f6418425f824b1d0a016438d80491c362c4c82486df0a7e14c429d81111e1e18cc104903b113a4e840868fb68bbf092c7428049005600542ef903b00ee3edc39d86df20a91cee26a819116251b7e02692ee8bbf005402c871b005a012401592f120d21bb42668b132092177c7a2806f1f6e06449d09055113a521452945df81fa3c3c29f856484971b7c015404980560934024901b00ce3fc412f82531d0a09cc80340678e1e511a024c24d00560134130825d04ae3a147f8900714de1c3ca2c8137044100ae033905d0056012480d874504960934130825d04ae3a147f8900700864b64537870f28b2087c110806b057e27b4a6b962c8497092c81d87450bbe3edc39d80492036019c82e8f770efe41a452e92cb1d0a401c02193948eff1d14125903b0092406c015806720ba3ddc96c85a91d0a516426697cf113e3fc23a2c9850055177e2ef873b8056019c82e86f10dda3fc44b290688bbf012480d806720ba3ddc125903b0056297474280432845092e024901b0056019c82e8f771c36137c1258ff114fe516480385a920d24b2c1afd7b91f6d092e01584df0092406c033905d1eee00dc12e824b1d0a010c96c906928463edc965818b200e527439d826f2f0d092e1af80492036019c82e85df200e092c29b45df8056137c8fa435f8092406c015806720ba3ddc70d87190e361c5481d900720ca137c53f945d230a1d241778ff11f6e170c74291d7248e015c0c4810906e237b2024c06720ba0124098c7190bc240ea024c02b1c360124803826d06be3a140988ff1009e1c3ca1693fb00e225d4787413180560124803826d06be3a14033905d04be04c478785df130a1d122efc06720ba00ac136835f1d0a097c7bb85df10f6412490c853f1c8e56b483447458092401c136802b06be3a143bf919320ca019c82e825f02623c3c47c90610eba1ea43788f77006e07bc4fe874512d648644b18e4704161edc83483290e16571a3bfc06720ba097c7bb802b00f201d481d8fb7099a375c824886109e248649798dfe86bf010c27c81b9284904c6024900704da00ac7bb813120d24b64742835f1bc6375c07e8fb71e8a5c2c4d5435f80ce41747bb85df06be21ea098c049200e09b4015806720ba3ddc723889d10f204c42ef89711d09177e260826d099a40ec8e2898d230a563c7db41319eee391c90c896b00ce4f7482e404980ce41747bb81311fe2094c3bf8e8500b225f4005800900923c3c2ef90691c8e22748b3823101fa0b4407a8f448bbf25f40248f0f02623fc4033905d04a6) (q (ReplayFast.packedGroup 6 0x63c7bb8fb7021a4b24906903b20d249cc93a86f70d1e494c98985130cde161423c40e981463fc4014902b0982131c81d872d2b990046001900704aa0164014902b005e004447b890124a22194aca809120aa061c0c780e91f6e4b2481d802ba4e6170c9924011802240ec0158fb700ee4844824402b81463fc4001900704aa0164014902b06ee5074116872105a2419498790612f7a5964787401181463fc4001900704aa0164014902b005e386c4ad949926063edc16883710022242443295950056024482a8f77030e012c086920d20d21bdc989858302820d2c1ae80a901d3028c7f88003200e095402c9049036e13f453240a980de31bc07840118006401c12a930306e60dc4a4c82d112b63edc0518ff124e649d42e1801120c24c3c36c961926a500463478059005240ac01781f11c3a1bcc89292530ad619bc28980111196218442b95950ba10046289868f1f6e07dc014902b08e238742b584830cde232c42b85d128123ddc0f1804b079602a407480111e89028e001900704aa0164014902b005e387437d80a3025e218442f91c72432459c9289441242e27e4105943f0cde0cac1999049046650c481d9499260649cc93a829106ea099e2b5868f0a260be2119d0690dfe0a94014902b2882147490b925122ce000c80386fb03e211c470e8f45036e4c6483097bd05521dc478796bd242240ec393949924e6258416a856b11ca1efa0f1c56f109655920dbd00720ca1b64a1b412f8006401c02c80292056028c1ce8f7704aa00bcaca9055209200a481586fb09fa04ac105943f065241a48b685ad2ad904ae452921d27ca5102051c003200e0954014902b005e130426384d12076415439692c91f6e45b40c78377293a41a2001c271000500ae26397ce800700a4815802b1eee0124742812f1fe248e47a280550006406ca1c839c800741240978ff101460124742802b1eee000c0db948104ea3edc47e905520d2042443b812a825f012474292391c2d028e0248e8500563ddc0ca81892036000c7db4049945a4122015d04900561cbc014902b03c63a1402484fd09ce415481d97e500b6000cb41901b025e2a2491b906880930124a1990548093078c7428029205600ac2e191852076131c39795b720c207e470d97e5000601d4b41901b15020124097819b1fe23d1499c80a283c700ac2e182770a0245e482a85c12fc900ae015904903c63a14280827283c700a481580031f6e06dc47e9207286609d482a906909a206442c48616836f00a4815943304ea41549849068805700ac3ac4049a03604bc38f872f005240ac01784c705de573483287551fe24d0437f890511b241a2015c02b2076139c824402b80563a1480d872f09460124b4e958d2d0609147a28fb72ac2063c82484fd038617e45988b0901d62da2024d2391e8a0124824412f9c36096c7f8804b2822369c175834b230101260158e8500b6130480d8029205613f482a8049095a241448491c710ca4c24a17906928e63fc2024c55705de4192015c6e30a024122014c0291d0a012482e802b2636401a015c02b00924174980905500523a1427d812f207608940328727036e17047db97e51bf64e4c7a290650db202942ab81b30966406c48483772f8d06de024905d00520a247424049809200a46938e84825f00a4742927709c6012482e4029825e41741338fb7005240ec03b9220805300ac097905d04663fc4a24901b1c3601341338fb704d6401c12a810d260241540cd81f7099609a47a2806f1d6a004478780b30052525ca51885f0b86459c9818371030a078c2d081b728b109a61198ff1025e417470d802b009a099c7db826b200e4c0482a84cb2892406c12a899120ca1ca413e8ebe84cf00ac097905d260241541198ff12892406c70d82672076263c8038a8100e2385a133c02b025e417498082331fe2512403e81470386415480d819b0e0201342709221288a4bc424f8015200e41a42c182550d8a092e194813a846704bc82e823320761384a2290070496380c907424b9e8a04bc7c6905c846704bc82e8233049a09447789006846704bc82e8233200e48e47d24233805604bc82e930120aa132c119802d0e02013470d8e430e4e3edc824944f09e6388c2988f0f093e41842d086f504120aac99c889d0596061c8b3837101fa52647a282d103c603c2119c02b025e4174380804d093a06de2799048825f00ac02484c10496401c097903b0e32099c9699069209213c482a81b71fe2097c9a28967033606444b4901b1f6e494403a83951bb247f20dbc02b04ce012482484f120aa092c803812f20761c64260870f036e08cca3580752036160cbe28fb684cf412402484c1005613c429f853d20aa3c3c83082671fe2097c99c8187032209a47db4267809213c4247848d0496401c03e802b009a06dc119801500ea070c09e424b80921304015871b04b2099c125886110be4864928832f091a412427884dd0a7e14f482a903b1e1e41849b582091f6e28cc7f8432f8496218c4b782590092130401592d320d21bb4a43424b80b2096402484c10056092c7f886f1005a02440c3904909e2137482a903b03223edc086826925a641a44b389691152459c928806f260a5cb496b4269809a123491f424b84ce092c015426784b20124260901b0a6e3fc413482671e1e0b04824853f01a5) (ReplayFast.packedGroup 6 0x48644b78de913f21de43604071805240ac008800320ba1bbc9bf802b09ca4154001905d002200a481580651d0a00bc2fd906900e23d1403980a701d23c3ca4b8187033606440cb901b1f6e3ddc1ad91c5200e4c1416880f500161fe2074c0651d0a000c82e91d9251e46cc80340a7805240ac008800327564172038c02b09ca4154001905d002200a481580651d0a00bc2fd90690dde01c4be1858325ea0194742801100064174014902b00aa4b6c7bb80fd28ce3c3c0c3819b0322011480d92eb1f6d01c6008800320ba00a481586ef23690196001905d005240ac008802b209213fc274905519f640ea008c01120c201940388e8480cb0194803824d0006417470d826104be406c0748ff080e300ac0018da320b90196001905d04b2094c74293571fe10046015802900064174008900704b20192008c02b0052000c82e80111fe2097c032ce851bce28da008c02b00ca0934014902b000641743778e1b0022464c83287150f5250b40238f0f27965ef2032c00320ba406c6d18df480230934001905d005240ac70d8013001201c403580791e8a3a1481d8261203650ac03282c1056e3c3c61f80112f790196a15821b043e0d1436586cd241609141518390805700a4815800320ba1bbc70d802b1d0a00bc053824d04c2096412f901b200e3fc403280e920c203c43a0896b238e37a4bde851d1e1e011c16096bd285903c670d824d00064174130901b04b2401c12f8ff101d241843d7906c81d31c241618e33043a002c0048351068a450c90586d505460e4412140a7a092029c014902b00064174377929f0e8e028c81d40a780563a14014902b00064174017896b238e4f946f440a38006417438d913680cb000c098905c8057028c032903b0056401c13780a720aa000c82e802919ee40aa053c00320ba00ac803806520765ecc7f8826f0e3201ac9a88f77014e466480d40a78056401c13797ca8147000c82e824d01463fc412e901b014e5f2c82a40a78056401c001905d01463fc412e901b04e63ddc032903b0e3200a481588f511ee49449b58fb7035a1c72051c02b2f66401a032d137005700ac7f8800320ba019412b901b049a00a4815908125f640ec053905480cb00ac7f8806526ae4182032c02b1fe20104001905d005240ac824827b14fa4e8c81d80a11e8a01948e397bd1e1e0b04b20406580ca22ac482949901ce4b5a015c00320ba094c015896b014500ae015903b005240ac01d800320ba094c8e392191bd203e428e82a501d225a48b380f120c25fb48248225141e0dbc7a2805d036d03c6001905d04a600a481586ef0076486410580f9238e485c6f4871b03e201f4238877b0a4a1f4c2b6831910e21efa074c00320ba028e014902b0dde521a015c0292056000c82e82530056241c4b797a8805749cc2e1800320ba094c014902b0056284482a8285203600ec05188ab238e37a428e85652091028e001905d2606264c1b88fb7009306bc8d8402b80ca00a4815803b00064174129807d1c3a412401592d724e60124455949905a20c340958e3880931a3c01d86ef238e48646f4921701f2144c337856b090e21c4326402b8076094c4828909243222c407c9499054a4efa008d3d120c9000e00180491d09000e014902b0022406c00184d10145000e008901b0006401c014902b01d200ac0788f7701e60a047f840f380b21bec1288a7281e300ac07480112036000c80394491fe20a1c07980f1278a4182079c287266903c6128802920561bec02c802f20d216249848a9f280e24040c38191055621547db8f0f04160434022824a805703a4008901b0006401c02c8029205600ac83080f101e6512436986ff1fe241a4128858926122a7ca0388f703220aac8b38fb71e1e3ad40db40f3a0ca00ac830875d005240ac3798003200e1c8407480112036016401781f108e2387407894491fe2094407990690b124c2454f940711ee24040c8916712c2215411893210f76082c16b8db311a64932079c003200e004480d80f128923fc4128828700564184014902b0de60164bc8835b050e346c3fa85830b662a9c0c3952f07d503c6008901b050e419401590610eba00a481586f30006401c39080e900b207c42388f7714e651f412888f711f63fc44b089732cb21edc787852501e241a41ac95891a360a9440a878081e3000c80380e9005240ac01590610de63ddca3e88f724a2016453982511fe25964787890110ca03f47a29049286240ec9398c7b0022406c14385ff0f9a16f40788da70016586407940f1acb23c3c0019007005240ac01780e9032e03f47a2858b0022406c1438e2b01e100ae07485ff0022406c0019007005240ac015824d04a23fc4a2482cd2f4e0b0c7bb8f0f06b2162c0cb85bd01e3030459083dd062500ae07480112036000c8038059005240ac0158ff128923ddc53986f720d20d64bd3402b8006401c832872101d2004480d8059005240ac0178e1b0df629cc1438f77209203c478780fd1e8a50c43b2903b1c863edc0d4812f054a493c44e9251005504be037830d06260b44178846b0462104c457838d120e5e22078c2c9008a0c4c2a1830d251a111cb3180d08147028c82a40e9a0aa004480d80a3a9024122008c003200e0164014902b005e387412a80a31fe203a400888ab115e471c43189072b2a024482a8187032a))) (q (ReplayFast.packedGroup 6 0x18ce31986c114f11b16a748d868d831b048c487fb0d2e16cc9a587f30d7a19f42ff86230c5e1b1c0a392f713b6274c36297b1125d1b1e23b84730d8e1b1454a8ac90ba624cc44394ee8d8f11dc2398927125e24c444785d329de2a62362c67908e211dc2c9812113751b068c487fb03f21a5c2d9847108ee11cc4f8935526961fcc35e81470cca2b5c2ff86230c5e2b7c4e085d3024224cc35bc9290b251936217867f08924d5434c846d0d7206c431193148c7718a435c46338ac616cc3198a79158614bc3cd85630b6611cc23a863b13a62ab4a9c880f01ae19e42ae891f110e121c3478a992bba52ec4d695d5152918ee297879b0b6611c423984750cee030c294891123a2157406b953913d518ce34b847108e611d433f81f914ce29b453889cd08ae03541c1879b141619dc3bc852712224744b01855c8ba311c423a95bd0cee53020efc47308ea1a4c90081de8b6717442d995e08bbf512c29445d195f616cc2d785df0ba1185e33e91ea8bf7202c2fc45e1887a106c65645df8d262b0a2e8c679101e11dc23a864d116e223c42c85d129de2a422e8c47308ea03942ad45c18eea50a22d9c62f137617fc23884770b6624a42e086730242164a2e0c62915a1161634885851272226c24383f92b5d16ce31185b30d261a4455945b3926617fc2c28ada8b47114416a458588ee11cc0a585ce8ae71a74a7041a581120f140d2456f885649ba2b6c56d01ce038c5f7456d998e03945d7455581ce10ec345863f12da44ec1f8951312a5150e12381ec8a77436c7728255217d14de4a882228a4b030c3eb964489cb0c74bff44bd9076400a259c92313dd12b641c8d62890f11d423b8872890710a46ee44798d025a5c8ba8119133a5c349b343a18c1e54144cc899d0c86246451f439d873a0ee41de8ce8873b2cf41da8b568737586cb9743979a1e36c43ec8dc686fb1a640b981e884cf1c9c37d802f1b4a289c430885f238e48648b39251288227e41059303293256a4257866f083e0a4418b837d04cd0e5633f8393104e20841ff84330e164a24a4943938a7a4cca0dbc03b036d0e46aea860f2e310e3621d896c871319dc4cb400f889610bc342800e87035864228977901790dd62e485c51f850dce14f80b486c30d84757825120fd0d8612782551d1d0d7e0258da686b73f0c7e485c51f8d0d1619e834486a31ee49e94345adda082a007c00f12490d0600787ca8677003c4e34333801e2742197c00f13ad0cae0078eb48633003c91e42f9801e3d6216bc00f237d0516007814485ab003c82242bd801e4da200cc00f00310aa60078be28547003c5dc4281801e2bf213bc00f2bcd09d6007839284e7003c1c0426b801e25220b9c00f02e509a60078aec8497003c56e4247801e2b4a122c00f1561090e00789f682eb003c0ba4233801e2aaa117c00f1539086e0078a9a83fb003c4ae41fb801e2a3a0fcc00f114d07de00786e6804b003c01241e3857a087a0dbd2170df6502a0bdc061260d05060278ab8826311748a791d2825f19ec31b412baa8e04ac85d82511dc104ae12f82531d4503ee335897881f3105c31d40f3878254ca078d05f04a64022074c83d3041029e335913a813b1a4c07287fe804310c4748400f95e2003c0108af8802f0bd493d400f801e005c01086c9013a05ec37086db14d6412c9ac89fb060a28bc3d3879f20cd02760ab904b26b202744fd8305145e12ac4e580d50dc21b6c3d3409da0964d640fb8ff31c3e07e480486db0da61b940fe80fb1366468c15c8b61058e3c4452790630412290435b889d076610e48b38465045e23bc38d872129c5007622a89c8801f005c010800f003a0334053841d02f60272053c6d30dc21e4c504877726dd027636986e10f26055c41c836120c63c443bb83411411005e00b801d013a2a1cb58809d813a10b421580a70612288c5019287149d029e36986e1001e007406686db0dca0e5c4f48a3926da038c775409d83f602740e389e8813b008436986e1013a0c1c3c9844b234638543bb8a22813b075c225809d0dc21b6c36986e5072e26fc0718def2345027641c81572a4a003c00e83b303f6269c29786970caa1ae404e95c306160334703409d8db61b4c0fc800f002e07dc5018753013a3892051c5750c3a17da03ccf4727763c42038c98d2c790196342882880ab188c95d402b8e7e023426d402987420e6c209401183ee009414f8a93282a091a001c0292056000c82e801109821314269903b20923a1401591f514fa15ca015c00320ba00a4815801109a63a1482484c5207600ac53e8ff0805700ac80d8011098200a4815800320ba131481d80a309a63a1403684cf20aa47d4803933b1eee491c44e9167283a0d7a015c00320ba00a4815801109a63a1426785a320a90046824802920560044001905d0dde015481d8719236a019474280552076016c0088029205600bc0388091030e000c82e83890e3200ac28586ef1c3a5f0c6f4866f0e8e4b8c4b489350a26494480d95a90b8615ac34788cb10ae17440a397bf02960534803826d27921ac45c6847d184901c6001905d00aa40ec38c8029205600449d54055805240ac0328e85005e0044015800320ba139482a80710e261c6c38a85e1200e419480d82ef00f2091c700819b23ae477413290612ade3fc4ae18f4500aa519c4308863238e) (q (ReplayFast.packedGroup 6 0x2dc1498c868baf36ec6e08bfd0bae19ac41e8d0d1b41175e6b08dbb0db22ff4183868d1b82175c6e083090eaa36f236ccdc117fa1b64346866b0dee334c41c84290d56254c4aa914d110e26548e981d1299645d465581190dce327a37bc66b0956038c22186f68eab1a3433588392f3e1aac6068c7f12b20224b8446f78d6e4f1caa846d9966212ac5ba46c79b7a12ac66a46b7907236f2351c0e3088627522fec0a71b41175e591979f16e916ee22b81c7085e1a1cacf967526565642075c6930f3e03ac8db91ff29b516ce46b91d286cf10c4107831d06cd14a631a905688eb1a64224842f262a28143b84473888603acbce42db81ee3d1a135c8d1118210e411382da83bf1cdc425401f9586077c135801f08e611d4294459785ae17f22adc58d22e914a69d780d723d1149e10b95e884d709ac4f5447f8d3611fa243c69b0aea1a0c41088270fce11fe1ff8405066655ec41a426b83be1a3400f866d04d6121c23f44778e161262135ce21003f1adc225826b0a52007c0ef852713d61a3436386d70dba11c41998ad10dee2b6c23b855b2f6a298412292b08a4f1adc135879b0a52077c336869f0682165c2938ac28b2f1adc0ef86f72bba1d52293c68b0b6509ae00f86b704d6112c34386d106660c643fd89eb15b6175c530426b8a521adc0ef884d0da2193c34d97832a5e09ac3b687830a4e2aa456198351449149e0ef8aa11576560450e4471885e09ca00fc1df0d9a1b2c35b866d08e211d400f842f04e62b4423b96f50eda1e2c3c48a250a4e2aa223bc1df0cda1f341178a510b2e53a440c401f83be007c35185ff0d9a1b2c35b866d08ee11cc23a8afb1586203c3bd88b7023221642ac879b109a1b4432b864f0d361bdc2dc81fd0b75007e36686cb0d6e14a4217827315a2007cb7a822f0db2294200fc6cd0a521b2c35b842f04e62b443c587090f121c145128aa9018e007c08c8121025226ec52883dd06d514a60ef852915f51ede34181fb10411ade35b81de8a4f1edc293484ba3ba0204422c0732771175e0ef868908ee11cc2eb46d983be2064094888912561b623bdc47708ea1dea3f9c683104a208420087890f06091418c928104951f5e2288805106d15ee2bd8ae28fa720ec8c847cb8876339a2cbc47108ee04a42cb47bf812e36e4049802483db1a740ba81ec8baf0554afb88450bad1e0616b833322ba115439987a68eab26ec3078ad08e2b20f420e866b22ca501237bcadb0c022b42373c7cd30151b6623884770cce164a363c24b14761b6456145fd8d3615d422b81752c3207b446385fd0c3e52422adc47708e6156a35bca79107e2bca2d9c47308ea156448e86a687df0fbc1c243418d060d022c2c69f001d14a641c8af283bf077c575401f88e211dc23a801e83bf077c36385b30a522a1438a85290dce077c339847108ee1adc2c246e78eaa077c3638121025226d4a9d8a4a8b0b161429486c70eaa14bc3cd891f156611cc23a855d0d26035c9d789dc8b0b14a4363875503f22b7c297879b03be11dc23984752582247c2ac8ab28a531b9c37b869103be19cc3aa847108ee11cc0fc91890ff617342948933101e24a42c289c10b2654ec0948a548def077c2d9860315151b9e2d98a8b03be1d5430186e70eaa54e406b81df08e611d49aa8147269219cc238847723121fec2e989331252164c0908129135e54ec52246e78a5e46243cd87fb0dce27620efc1df14f22b4433d86970d7217fc3638adb23121fec297879b15861b9e23b847308ea1a3c2ac89370b9914a623b84730ded007e3378529003e164a363c7810c3a2b443c086250bfe1b1c3c086250bfe16cc3df892d121a26ec3738a8a8f7f19cc3aa87810c4a17fc23884770b26164409087cd2fae270236cc4430db11ede48d888f2bc91e063db87808f771ebc81a47b78d7a14742d985648f031a5435c867d15511dfe1bf92be8ef75cdc33c93b48ee319fc35c475583be29e23a3ca5b0ea11d169d7949113bd1b8e33e86b886a72654443973706a645d2051c69501451b261198025092e16e22adc1552bee117e42285ce83bf077c3a2845f14c2115c34c85b32ade2a2c56189bb15b61a3c2ad445f95e61d14364837108be20ec34c8457275e4bdc06a95912e561b8c33e86b90bce2ffc9ef46e38b661b8c556445f8e8a1d1c477841b08bd1d1e9d780d70b6621b45458c811375117e21c874508be0ef44dd47458b6611dc239847503be2a2c56193af25ee601c06b814715b61a3c4f0892110ae175c3fd959083bf27ac0ef8ac28ab711dc23984750c161b9c48591d11262156cb7c85ce8e8312dc90286cb00121272364c6c915e51cee24e850283bf10f40ef471f8bea1cdc1b7471d8936126400494168e2b180c56d41df81ca077a37bc48728e11b9e238847301161362372c775107619d48c846c98d9214742d986e38aca54f2370cae709351b7e20d83c326ea532a36cc0eb03bd18ce205840505a9174622a82d48b6718cc2d985630ba11b2657d841d0cea20ec36445b38db216ca36dc1771016231a36cc6330bfe18a43178ad1137611c423b86d58ce60484c0197488d8f1b1c4dd46d3910e588a364c47108ea1dd4a7b951e87570c741e983aa8b6716cc4f58633296617462e88aa888f3123423c87cd2bea36243b696b323f51b1e33c847108ee0484360d8032ba9) (ReplayFast.packedGroup 6 0x1a9634b88a90cf21074a6784570d4a118c8c88d6711d61db444381d12d0a04643e689270ef621c2493c8fd0d8f18ac371446f88de35822fec5fd08b21b1a47ec9331a1517f66dd85fd1ac223f449345fdad6217f2493c83d083a11e623c84628bfb36ec6b08017124e20f420e869f22e217f4352c43b0d49249e20e883d11b2118c474914d11e224640538beb27ce330a2fec46311e2246441e85fc912b225419346c78d8e249c6b049338fb236ba493cdbb060e249a470c84f11c1224689d88912ed9239633586ab2386252a363cd6111ca1b1a44dc89b1756039c5f5492fa61a55aa496c2611d5123960ab8017038e11249d7869f2c7602c4493842d08264bdc0ad80d72d02262418588e507ba300cac849278d6e21c2472c6b711ca01f461d8925a10a231461648e5820621b44ac85fc91af0adc15f841291ab030c0608c788d8f2ff43638dba918b1c0cb9048958dae1b743d396188dbf20e40ab43ef932e468493042e187de07643fd8897229a292446288e90f360b821f7c43d077a05240ec8897112a453446288d511d20fba1f8c86710d25b2c44383f1283d005e6e0801716ed167621886e68a4f030c44f40178b3a11bc00b447991d245345fe843d17fa58946d0401790e211e42ce83910dbe11bc00b88e5124a23f43d18299083a118c4758887132a5344b9b9175285219e405b81190f9a1db446b95ed0042149c32f824515c6092a492c69714260c1415488fd0a4f1e3420e845908c623ac44386792b9e235c05b84310a4d23960bf84592c4e23947d389159a7205245fe4017802e10e469c8299038e008433c8d2f1a15005e0e38299002e008433c88d79352342a00bc67908b20c141f4801723221db4b0081c708aa19f414c96192c8e26a46858431158a5934b4c89ff0e72085412146df88f216741c886df0d2e235c41d953f1b1e367c5fd879b120f03943498513087a4f3a46bc8d711fb10f45fe48d7883a118c47488eb229a265446b951f1afe58945f048d79b3e58945fd46df88f2167423781c7053219e469786df0872235c23288eb110e56f467980211a49235e47282ff1a151b7e6738d9088f311e43d0859c88f3235c2ce839119aa11bc80188eb110e5d2436f84791b5d1b7e237900311d6221cb9b81190cf2573c05b88ef10da10ec6b387cd23221db422c86df0ef757b418846df88761b7c3bd8ceb01ce320247dd61511b511be41d8dbc803f007c23744b9803e12e2429c01f10a508a600f82289093007c4244007803e001a420c01f1081238600f88e0909f007c42743cb803e0f2a47cc4930b7923961de8d3891af235c2ce48d9887a10ec5d548d79b7a20ec454459d8b3a2dda469c0c310c516762ce8d60915f453446b8bfc8b3b1674b5886791b422ff40728997060e324a2cec8af0722167433e852f23121cc46fe93110ece234c2b1855117fa02dca688885229a235e66a91b71b41234e5fe889b19aa36846ba84430d26022ca52459d8cfa071c34c84492a724d54b42963b01662ffc35d86b90ac618dc33e852f23122024331859d0b4a4c442cc8c70918f1db4a8648af885219e41c888af1b2214bca7780c30f36222c48b88d3118e1dd4a868da091a70bd4a9c48c7918e2fea457c8af0722364446988cb9b7a53bc4458917018619e44658cd517fa191429248d38186112434c81c70a5e462439896851bfa4c4436e86cd0ed25e0c784856f102e1fc478648cb8eea14b2463cd9f116b1a4c072926c915f36f4454cd631b21229e220814902425b9a452c08b020911e62b1862908f1227e8a094d09137038c0728cc290f7141439b92c290c7038c080886710d2453448994c72c891b6633c94ca87230e446dd46a5887232aa2ebcd9f19a61a2c1c64555907e1e7c2aa42e1adb60b821c8c3910bae071c6e0887b0db22d445ba95f116461a7c22b92f72e561a94598875516d22cec05386f792aa257c94a96928d4b19ac20e86a507191b661c88dc110f619ac2eb81c70d3e115c97b93af2e56035c36c88630dee1d54697889b19f91bde37b889b814e25544ac895f110e21b4479810308ca065489c486390f6357c6a695f1014e319c4aa88872af233943aad69905fe060236cc3910bae370443d86d910c621ec3aa86f72aba312a36cc87b1abe57c436c8c6690f720e441e8d5e90c74ebc97b84570d3e19ac0e3963b01622ffc010877b014e25544af888711e655e48018c9e8ef7330c67e843b13511b669d792f708ae1a7c0e3963b1a9a02c45ff80a712aa221cabc802119c90e466dd8dc110c60e445bb46a58d162da21c8c3070d6e1bdc34580a72ab625546489671110e12b424183910d4a5344b9b887b0eda321c3e680b702321b643bd8c7090ff1a2cbcf487babe653bc63c48799b42557464948639b82218c5bb48778a2202dc1494871992657c46de48638d6e36840538955110e2654a6895d52e6e53bc8ba9429016e04643e6876d10c633344258cba90c71adc0538955132a50a43b6888729a202dca7795d510c61e7c6de486381ce1adc053895323a21a2c2af85111b5e0a4c6c84861910e2654a68973722ea50a405b811910ab1f343b6884b98e20a4c3bdc48d0c7258c23aac6f70d1628a407380a71922254c256879f090647443b6855f0a221b6237bcd9f2be231fa373d64d18791b6663f8c79014e255444394d12baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f489d895f11e655bc2fc413dad62106cab7813d12be23cc23184390876329a09ed56f083617e49d780d7019e04f433688eb11de221c43695cf227202dc05c80bf02321abc8cd878f0db605946ce811d030e02dc21886ad0bfe18340818abf00fa12e40e0824d06b257a236dc96b0d591abe22b81c72b2203544038dfd2fde236c3668311259a57b22fcc4630b6f10e421d8cae827b1a849d7856704c60a5494198071e0604f40618f6d1afa04845ae42818d0a0a02067c9d50bf216dc06786af0cda108489d8955110e5ad40e981192f02274a357c0cf1aa517e62db80cf1aa619b489d8955110e276a2dbc0cf19d1161e336868b283e030c289968f07e6161c91940cf93aa033c336982b0b6e17e4357913b12aa221cade913902325e045f346afb0562fc22fcc66d30562fc489d8955110e20645fb45b7b0562ef20b7c24b065d033e33680cf2276257c4798955110e56f40b789d50c3e44e408c978119f225c436d8d2882df19b4067913b12aa221c4af88f313aa05bc40c957912e227a4313866d2276257c479897112aa221c40c957913d205944a991d10d161a749d780d70bf234d20b7c66d019e44ec4aa8887038e27540b784352b7a106c3508d0719f2361c3c7919b167a34442aa85b7194505be336913b12aa221c89c811912be23cc0b789cc8bf3202c45c89df0bf105be3138d1502de124e8f88ce282df106c21c96e506aa0ecc3578c1e819f1a740e389d5275e1c3421a89bf0aea187c36d86830cc605bc05981651be64ae439b84b51a7a200c07a823312960a64abb849309c6033c0e082cf04f20f8a4dfcd032ade36744df8d308e1b340c4ea89cd0c4e1c3436d8dad1a6227ac21c83b5258a3602386cd9d197a36b22dbc70d136905be9d7869d0aea071c33180b30db6115c97b963b02de16dca3a89b493d75dc4bfd978093d355bc5a249df8f36128c2b049dd8b5255324edc8191ab525864b08c0893b3131481e49d781c632ca38fc1650d3a1c7c95c49d58d4215a482549d38186352a4e8c5e725ed2736ab783e502f240724e5d02f208213142669021008639ea4bfc15f02d22574549897e939327244e584c52fe9272e81984d31cf1272680f9025099a39da4e3c1c92eb12706021804d037926fe20b8819076a5c424ddc3b51df125d64ba80c9004926d614c9316864f200c4da83272cca0b5a4dac6cb0d9e1b34193924a93671a3467f49b1a3ae0a34188439d92d603946b2417982f20e7468e49afa2762fc24d6cb350c1e333a4d5d1470d55269e6fe8834933334346644179873a26620b8c17902e200924d2c6a12c3d266e66580e5176526665a483c319c5264e1de8d308b4f350c1de8b808763169c1d8499199d235b43ec8d5a931f1944a0c4985881a57aa1d8c31d0761260e3c6878703ed25d64ba8024925b24b429d454388a6150a1d0c123074125f63569553020925e624a925692eb2a4c96e4971882e28324aec16912b925ae6ce860f16d9259e33386691b152596204972b1525258e34e845322b607a40b7824692c32fdc3ec8bbc92bb057c012495b981220e4602493392662fc24a8ca93082525360448880928f06041838946929310846564947928e005c69e894890bb1a3442e93e692932ff43468d910a4a33524a3d59101aa1cc40c08449038e005c21789472d02567c90a8948928f005c0c083830d0634f41858d911b5e2ddc61d80c3128d25263e492492de9251e0449729039d24e607b8f388f8b317c6dd43898786047cb6f4181830235841c480171a7a36845fe881f192507ae060952083030e2400b81810cfe56441c18bad03be105421981eb2bae324c6858b770182047c0e6888b10da22940828d7500fa158c24686290a0d07ae00b818107122eb433f8383192636bc339899701ae07aa1c4cdbd1b22005c0c08d610f8a174421a85b501ae07ac1c4493581ca41ba43cd14d082e0f0cafe47c59ac21f1466a89a517f91f1600b81810cfe335455b838319250e266c88c931b422ff407283888baf317c294420586460ae20c0c1811b75080e101820511c106060c083811ac1060643c8d610bae06044a4866d0532005c21a8455038e104c49a878f23361c34443895522763682386c7c50cda0a64ae79139016e046416783050e1a0d34a0087f52a9a5adc316977e926b19b449a913b1afe339c2da843901ae55a4696493592aa221cade8d908baf358449a841b0cda175a25cc00109711d560a38386870320fc6de41819b7635840c08dbd107e25220c0c181275e035cc0c8c928303055c0c08d61002e252441f8d3d17f6367c2f08d8e830324e400b81c70532114c147869f275e4bdc4a381130eaa091c0c0838b05ea0e024a5c78b0f0a07da4a4d82b17f924e66dd8dbd126b358466a85551b4124ce34580e710e31e7ca6d43a387461f24bbd43ef81ca0fba113c22705bd17f6bc18dfc88df10840e940179b8211bc2fe88710612005c6de8c9318764a1c6854017aa76005a493c043038923669a3927e91531db4b5b487188de0c1c2fec8a908de17f443880170cfa1a5ca9d86b901ee226c31588fd0f323d0a465c62f0c2d22a643888cb1b2121c62fe846f002e112434c852f27364622237c46f2d6235846de8da1013a2ff2352c4290cf21dd44cd951e88f3039c293446f88de17f400b8d611b7a107435288d908f1) (ReplayFast.packedGroup 6 0x280a3c5c4210f150d761ae97148a6f116429b456f888a15ba1bec44f06f9297609e9768928f017c4a34521889a4d6a169c3b505a5075629081d494ab1c9c9d0435588720d52528c25d2445293e21291ac94970974a4e4a458cda1a9a1e6c25d0799290e1de8d28948310ec21e8bb0947f183cb744a3b886608bc4124a398786105c22e4a2fb0262ef2501c7751f9527b63458bf0936f20fc66e49adabca532c627497f877a31824a8c83f1b31253e2f393b89173354c5148c6c8de710cc3f488228bf7017c187456d849a2492258c4d31e81121634d88b91016280a1a4c72d0be50ae6222980e83530adc10b928a819f04fc7ba40b39806254202fc0cf060e06a469e805f141a02cc03e82b92e9a256a15cc97f016706a469e80cf00be28344f68a05145e02cc07b856d12b6189c34680e30886529415c85fb1e66095479842b98c4e061c69e8a050982147421685c308d20f5c1ee8def1e765bcc798825104b23cbc79e82c3056e5004a2487031e7e104c79a97811e564b3437997e1237502ce067842d089211b406781a91a7a27b402f8a4d04c62814aee8a250112112434e81c7085a1a84b42963b03d255bc05980a907ce5d9c4a783491cf658545048e571d06489c2c78e7680bf28bc06789ed035234f421682b9135a03dc02f8099012a25d4a09815f2a4a189c0c384c107ae06cc82590571f7258b4bc08f7909d213d480487992fc240f439393f680bf26b407b82b9145e033c4f681a90b8628d445f84c10a3a11a48258f4709d213d427f8a2d207a40b482f805f0dde1c642588905238e12149298583226a009cbd649ad857225fe06789ed2bba4df452642b9945e130406789ed035210b415c95dd0c4e03dc4d6807903860b0416480cb12fd26b628e82a507ae412c03c96f3058214fc4db42b9945e033c4f681a9147203dc82588bf0982147415284691c3e3a1c03c82c101960ae429f8ff3129e40b4bc08a830cda26b412f90572866417a51cca2f0982033c4f681a90a3a10b43508449149a412c23684490d3a071c21682a52d0a07a4ab7952b01520f9cb0a9427244e26de4db9628945f033c4f681a91a7a1a842b489d5141a28bcaee80f712b6038c79c4a2f814a28bc73d4a3789221422519c0e301ca33220d4c0cf0352548a47dc939199203945d843279ff639ea0d4c1a9019e03dc224869d038e0a542168a1123e220cc4038761064e11240e3842d08da5a1447d4a2f944a022c513cd79107235ea512cb7d10722e02511c44b066528763078d8a9417111491a456d9416256a06ec0dd01b2213a0d4c0cf06161a842b3869b089620cc50897ef0d9a4964526904b2082410c79c87af0ad901460d681a900a22572508cdfd2a89282e3468a0b0d46283666f883919b9282e59a8b7d09562e02504cdb7107236d2502cc431072311a501c301075927fe0738b888bf737acb79816b0bf526b66b2885d135927f634582fb8cda0bea4fdc5752f45063e0c78fd293ef193c97249f58ca2193c2fa49f18a1a141c380925893db0c2c06749e98aea276c4b5809e93bf0a6c05a49db808600fc2dc496b80d201b4a70492d838a4b4c285425b9fd2096c75682512125096e12d975e86c30d84496896b13b6093c74d85891d49276e74a85891d1924b612d825520f641d42c4907086c341f4496836104a23aaa496d09b212a1624848423b847624b412b970e925b3fb41278ffe8a7714ec4968eb704b242724eccfe913b2097412790ae93b3433c129909293af260c3f641838306395c73a81991cf9274636593cc939b19ac3348b66938b038c0738b06930b1a34c0893e692d70d8474f493981ce038c5f848c7994604a4667478b862e047c6cb470d89aa133c75d40cf819e1c343bdcd3d027b04f441f883d1b911c3606786a10e1a1dec09e8683090e0e0c3c2878b066611542b389aa8ef71c342ba80cf107e20f46e4869b0d06121c1c187850f16301419982d708161154331856d27b636a2386c0cf0d42159c3bd813d0d36231cb9f870d1356383c566953e918f1dec8f88d531ab6347467489d3292a2214445914d10da5db4aef8bd68ef7033c41f883d1b5236d46cc8dc90cce47c46a084390ef65cfc20d8cad180a1c360e380d5159a1c323bdd1f11a8210d46d48db51a2256f40618b2511161f342adc917118e208a1b1c56d127104f66b488391ad9033e1b180ce81e3276482f40cf827a033c4d289d51c3e1a6ca9f80f1159904f609e896b134a34f42ad877b20ad156e3368d532276255444389951ab635b42ad97368e1b071c21880d52b224ebc22b962b100e098c94188db053a1d8416789850e1925ae07b896b1e8d26fe34e81650a85248e51f89232ba926be4e2913a935703dc79c896b92d6275c5e7496b81ca039c5d442078a0a010c28640f18a3a0a6421882a50dd2085c3c687ed059e03247f984c11c3e0ca42e182f305de2bd480484b5207a49cc48291c724325104103902d01e24e4c4db47ed8862462a3bdc9d12b211c361a6877a8db71fb44bc46af8aea17cc03b92de827b04f41b1c9a50a3a15d42c180cf06520a941b145f993023fca1b1c9d52ee2123481689810c3e5dfc1b18ff28973561404d94b4827b12e409e866d305626ac4af88f323e20c14ad844b9827a60ac20d84b90cda23c448c813d305626ba25ccac7176104f6b58841b0cda)) (q (ReplayFast.packedGroup 6 0x557c2948c5a870320c443c92410cda12a409e845b0d4205fc1f683810c121c2431a8fda87030e045f043ed8cda34946918bc115ce0484922895507da53ca43cc13d1b361a8422d8391027a12a443c8d290cd62b9c4af88f32de2352a43cc13d1b3604f425488310d42116c1c888790cda2b9c4aa899522ea1f34a14876d110e5cdc08c94d1016e2794af6913c93cb18243368ae712ae020c28f8c2e90f319b45738955132a221c30486891a56557ca689737285245d462d80b702321db43e683072bda32946108089269a039c69046f995c6345a1a2c6f906891c260a6814b178113963358fca895304f422d84a910f220c46c895a512aa257c44388f30e1244e4ba4811906e213941e895ef185d1c266a586f38866574c34383cf2b221da44048245045e1bcc3848d9291c3047c0908cf090f312a443c89e5027a116c4708a812b4923866a3819917c121e6336813d08b63644573895312aa45344438aa72996328467744a9827a366c41888790cda116c09e8d9115ce255444394d1042e44f2253c4a70952238210bc31d02e610c410b48798cda116c09e88791b222b9c540c953229a352cb278be690f319b409e845b1b222b9c4aa883106e221e2418c66d08b604f44188d9094ff04f45f344e59a5213946c54a3f958a22124d6c42b301d21e62158d9b0f3a34a2418caa115cd0e0651f8d84827b269409e883f0cd20e0441886090d1220fc22c86a114ba49046da97132e9120c63048689305e34421c0c9a508b60e0409e41cf887a21e4b27413d9062116c09e8a81156219a453f86890c121a9c4a98955110e24a44d695e5039e49046324ab1950220c4334845b1abe31ac344860915d92a0609e8831145e116c33483830d062d3c6b086890d4e254c4aa88871252073c6ad413d934a04f4418c45b150228bc5588830958b24c48c64ab18d3e0d0433489470d121824353895910da2554494888712a6073c1858c3901864522540ca2f134a19a422d8a811562005c344860915a12ac641c86690d420e4434486090d4e25544ab88870106182433494cb2d1e345408c830b1562281428f8d429503269422d8a8115e22b12568caed14e52b166df8c910efa56046cf4a818d42116c1c886090d1219a4353895508b628bc21680d52b221cc422481c70cd22b44373840d11b529fe63398351a9928be5758a2f17ae19a422d868d1ac218240a586a7305e31444aa83ed110e361c67492411ab528be22d8a2f14fe2b143348ad70d121824353895312aa221c4948a812bca073c56d4ad7973e60d45f54ac595ae2fea53fc45b145e19a43468ac50c12052c3538c5112aa0fb444386692bca29fc6c3924119152b1622d8a2f158a324cc1a8da0958b1a343348c91278e2bb2517c669158a2ff434486090d4e254c4aa8887125228bc92081cf17ed28be30486690d1228ba56bc6090d1219a4353982f12a625545dd88871252490456b4ac5abc60ecc334868d128e18240a586a718a225541f684430882221c5628af324825e9469a4af3b05e338a562c3cf060e2b12575c9a5027a2bac22d89a50d6e2bc653986090d1219a4576d47b0d4d2bae22d89a50d6e26944ad814b0c1219a4628844315d30c1c50646b78d6e37020d0c11f03412b9e344922895c729846a04adf87a25cba56ec55517e12b6e9208b9c95af073c5fa4ad38ace383a568c88729963442564c4312ba52b16a658ca295871a843d3c0d326151cd66fe87a70e6a186a55fc69f08ae59fa55dc45b0d42005c46a834101a6317c31a8f24957358ec559c29b00422ffa294c69f0682251c304845b0a512ac62168173079e4f62556c3ed283d175e35085d690631a7c22b972b25ee4ebc0e3842f0d0e578cb3a88308a531a8429443f3856e15021d8d09304b2433a10bc995110e599a0b9c20f0862574c14d8451063a071cb328217042a09140b9961907624ee20e7c56b1b0e073c09083f295571cc43734aa9853e2a0a542ccaf14f70c146124a6f8ff6148228fc14d14dd0fce2c983f30a3d29961848b8c89cb1fac27249fda3b63eba46ec4432489116e53d8a8513fa2544542805f08b6066446e956f0cda290c6fb8c7c91bb017c5cc955d17bd116e4fe86a100be034c542845b18c5066620d866d0d1a10f40cc86a911ba299415a495192a2352a550c955110e2a824fec9fd14f72a145b24a6f81120efc0d149fd94de017c34e8a85153e29ec6cd83411b16360489e89fc953f2a1402f8d810d162a7a537ca8517ce29bc34691d31126221c02f866d2a9e31f2553d4cb17692a86a658cf8953f556c63e4a9d96ae20fc5be4a9b8d0655fc2434a998d062fb4ac04a798ef229e254ac2f50d0d2a4689e8f0294f310645e983f714f12a3eaf28b26951b57945944a858d42017c5424a8b81a64b1a544cba30efa301a543c23705192a16069856701863c0a541c44d24dd29561de8bca8333106c0cc8a552b1622140c9915e833344e420d8a550332562a1e2c3e922a24072111c223078a4a9a540d4cb2bca2e4253fd4cb2bca315a4e3c9c7004929f66cd8a7b9072366253cd5e5018e5d52539cc9d1072326a538cc95140d29be8f88d2894db2ca43078c8a94d71dd466f4a698eea1de45d34a67a2f6415a532c18b14f509ae1dd826a94c320fcb0b4a5f901e2ba20f1c70903c529563368a5e80c7018c52a4a039076) (q (ReplayFast.packedGroup 6 0x1ecc2b080bf0dd609644d04b278cda24a6b5489968b2328a445c8591167a068469e891d9a2a1a845a8459191722cf451488b9128e068469e95a512aa26544438d15128e18240d086890b21129e253879f0ac1164633586a11a0624a4a6894290b22247405b876d164d28a645c8a2896a31b7c6884a299a0628a462b4b4f84c65e525a2c4a521fd2cee0ef93b32c312c4e22b952c95671db43f648b991722accc038431162522e655984572a5a0d5445c46d38cd6120c355876d12aa1b4cb5b48a9a9a250a405b88a895732df4af88b2895672acc34f8457038e2cec02f8ab8923b2d1448e8af6968b039c2af4b3b88ae2bea43bc8770abd2c9e2888292964b2554443956a8e6b1cd43b4856e962f29c46084a8f951e2d8a559c69f08ae071c97b963b15660c3a589c457038e0354ac88dfd0e620a743734ab380be2aca581d41121092bfe6b086071a89278625289e10c923002113c79f044d2bf62198bac95f74e0c1864af9932a221c21494d12e6e207405b81190eda3ac2575c79f2da52776b8c956a8b2f125c24a859692331a2c48c49299a061e7c68845919a0616446834923827a32fa3f5c87f162d1e86af28b228b231a2c491429b85364b722aac62d13b90d562aa8ca30aaa26dc2aa83550f42251c3448cc90cda44ec4a98955110e24a4ade95cf197e02dc342919b0f1e1f343f58ccf0c0215ac2c884810aa6144451e83f915da33721aac55519be3324053895512be221c47988f1132a50143e684e50eda221c33582172272573c6578119016e0d54af68c1a91e355ac626455591e2340c2aa8d1091e323c421987a1128e2bac5d6924112ce20fc344845912a236d4ade8af38c025c4a575caeb0f41183635092410c6a317c88c45739916183463944b98aea18840b2857309724ae2478c4590d4229744788aeb928e1a2448cc43b15d523c621d841b08c623ac478888712322bc405395f319092bc6ab58c9c8c731a8466d863920ad2ae655c92f6949f0a445274aed907e2bae3368ec895c72bdc48e926295c319b449f46ad8c261ab2130c1c708ae0354ac893af04c24bda364c6810d912b6e98886cb235d2b5e12c8f4895a310f4562c67929d92aee3868ed0953700340048184871f0bbcb9a4261acea0e3a127c2611536097412790ba9537423412b907884c3436484182532131095654d825504ae09847514255a1760954770470d8e1a209a54dd0d91d66096484c48cd9ede3d940c88e568fef3b4ca3484c91d8d1fce026849c8fcf51fcb0287f68fc31d9c2cf432f865e36ea3dbc73103ed190632a865b153637e209dc00902751036204840d07b20e9a2ddc075038515ee200937a88330f3c18e957d0ea656cc395861a86871094a94433f8b764eba153c4390832117415388ea855f0abc3f987830f121f841258318865f182c6bb42a7823e0c5c15342a18d0a0f4c18e82a12c3a2b845578520854310cc22a87e905410abeb0087f30f6e1f9c3d2831882df0abc3c1878902de0b5c3f1857a855f1a14b0e960105021fa43d2832e85571f9c4bc42a7919a221c0e881cd067e0d0c32082ab054e0aba44cc89925390a863f18145049648c4150823f045d2ac63d187a504e50516342814505420912557c7830f120912553c78905012a8630297a482631a4c0984a9b828a20ca540c513147909ae13583bb11d24952530c12d0266009246fc6210aea2a6a0fac621273107ce0f981f511bd27164e28b2f01ca2c0a521c67f0d75085610a8024947b1a3caa14a1d906a20cca3f87311bfa20342ed957a940710cc16a49e5a61a5912469c43b11a516563ec8594933b10a489048d587762d22469c3bb08b9223612292ae9063059cbca47798cee1de406395e5296e54321f8c3f116f5148e18e836c87e30fc40fc852310622df243cc14711de465c9dc483196ca2ca45468b6d0ef2222c33b80c72ce5148e2918b64904f43b488a84d11da51ec61f58a8307d11e5675e90e11d7114ae29b8b568a470fc421a867f104a209ca9e95e11c8a1db41c185d104360b24295817907ca402c77e8b350a46234c586452b886a19fc413876d07061744920852b16691bce33b88d28a57030c295466f955e1ce4524452b961a2dcc337886287e32dec5b286f307e21e5c5c08b7d0eea034c0618f0887e32d945be8b8107e20c1c216852f089646243cd846d06164de43ba94ef0186222c44f886d122e25ec06b81050a561ec4935807d0e7a12c457f97391ce10fc6183844b166a038c06183f102011bce379870997022d5c41d8b7c8c7b18f4a5446f397022d5c5b28b7d083a547c4ce888d2b7919d633a8a0283430fb409e895108b604f425481a10de656443438731038e10bc22582bbac8e5e0c40687c10f925bd420982bb0f291bce34f83410de6364450e8cf90df31a24c1741a18952578c1d9813d08b619b437c817f1062182438481a11f5e04f422d86a1147a33e2418c94717c2349406988d502923bd237cc66d07660f3c6c88be719f218240a581a08a530ee40d044a9827a29f41f641a18342532a1f6c381095204f422d8d910c120fb46a583bd14c236621f6cd1714861be21c0c83110f2490409e866d070256443fd83ed0a521a243048ae7029a254c4ab893101064634aaf851f18ee0c2c615452987021a7c4a38aba87db04f422d8879070212a469286890c12) (ReplayFast.packedGroup 6 0x26b40ed4079802e05fc42d807883b7005c0bf81db1f712186344955a8a3f1a842b4903e83b7076c03c814b0a3d1e76b23879280f3136c4a98955229a265443095f700f1147e344866d0d52255c0418955132a277428f879c90b7476c7dc461f8c3e27521cec2ef13c500e628e802706520ae416884550bae27545a9869b0982570c17482ef0f4620cc7a3900906660174374848f205a00e41ce90568073170c70f85e30bce40f47dc92730e4e241448491c71162510492982351fe600e41bb8ea106ba3e3a0edc68911921aa44a98955229a26543e295f703b6052c58841db8d1a273c61180e503b520f65808a2916151f165c7891917051e560728b0c8e9b2c94522460fa9e625522fccebd0f2a438452b8aca8b7f5fc42df4279963a25145b340799686557458d402786520ae40138c6900f100d61948313049a06dc7f9965704f609e41ae8f111d0e40747bc8035032a2d02013c0270b860ca415c874d0856114c0e380d52b220ba43074079934a009c2e1832905720b4403c824d0c72175c2608583091a40b40db8ff304ca09f413d900920be3a1cbe1919f260901e619482b908a6079403c831d06520ae422981c705fe238c21583cf10b501e601385c317fe29dc3e285830a3a0ca49c28639091a40b403c80cd054a17e239ac6090e691f1601385c30bad1d363508a9d14ba2bf40d047238e9a1d3c0fb46e789522e045be97ab16c9183e3d286e689ff1a7cb824027804e116c3e24027804e13fc2c280168b2f15d40e386811d96145c2cb44ff804e0ca415c84ff05ea548a180c3012daa595227fca4d004d08e611c9156853f01dc59d4139853e4b72013c0270302017c54e883d0e69009e19482b903021a8422d8963004e147402f8453107a297427f85ff0c1e04e43918db4827315d409c47238c1e29b4af88db689ff1a740f486a114ce415c00185e5207a1c8c825856909fa13c426084ff20be40b47438de925da56a241ec329057205bc22d42b98bf6085c44a82b911ba112c21585c30d42289492086410c6a317c58695e3107a230c1e794272e7e54dcb8f817f1fd63ff48268faf04a6055458848dd842e17ec2e182b91612164458693e7229a254c26d473595722e0226dc6890d5619ac5c042b9912a10ac15c85fb0b22085c44a84db0e6a170c0bf814b01ee038c796473594fe237439a895a91bb256c92085c30d4218d40bf860913f9136e2fd88950b22085c26d479d9792281c5c944db96261e7446e866b15ce25644868955132a221c1f6860915d63014a14973729a245d43b68119016e1f3463895ed090212345c684db17b92bae3358ae712aa26546028a07174923763ce924118111e7621588dd0cd62b9c4aa879d0b861a8431a860902fe5e645e2814d1f5d24665038c0491bb0fb446e8c090e6b112c21586850c8254bc39a8aaf0da123762e186a10c6a0fb40bf8c090c121a14a978fdb0eda05345e48aeb178522562fd8591042e0c3c48c889511ba2c340748b8091bb2d545828b5908e62d3244ac6a114ba23743368ae712be23cc44a48dd8c1212a433688dd15ce2f645ea895512b25e642148887132a24345e881d103a6207440d8119016e1db43e695ed18e22e1c240848d179a136e047873f09b524665968a9d12312d4658295f7167d246610b8591165a2d44c158919160d2d463368b05135e2d32596c30f1a7a0682589c66d11b921864308b0a95c304f44a84999980a20fc5eb47c583422dda2fdc9470bf51ade0d08b5e8bf717eca9d82170b2226645fe8b130d6e4904649866d0d421f145968ae11b3d2cb6a8b8da09627005c584d2410bad2bee336885c95c31a34c0891b694e329c464e4abf96fe545c5b74a719b92545c6d64a2f94e230124eec9dd174d26864d08ba6933326642fd4a29960e21fc58749b7974a256c60295f1134355745f9499980be20f2491d14715c122e61f68b08912b10ecb7748619602251458747b582325dfa306c3b32d2517ee2fd81808b23328c1aac3550c1a164410b8bb107ba10ac40a87b5189a251c506868d0cd61aac4a98955229a537cafb831d195d1ed60608cc901ca227a306c591102a183410b8bb1196a19ac4cc459186aa1ed42c8484b94c207123dad6ad19bd164610b8bb10d1a1ed465a866d087a3b221aacca3042e0d5459a84590b2228bc65f45918b22283469e883c8b231644215884b1762337466f868d2f3e19ac3558c4d12a625544a3914d110e2654afb973722ea32bc08c87cd2ec9212e5d8868d2ab634f4626483d88962bea3dac9b7196917e616085f88c1b32d441e8cde86ab1a84187835514ba34f44d08951107e04f45994355861e251c1aa805f0622093410786390bae415c7f984c10b0606dc81684f1209516461f68b3486ab182459a421786aa164410b8ca3162632d210bc59119461ed42c8821716690e462b3860c842f248c34f86a1001e283444a83910c122184514866b15ce25544ab8887132a020cbcc821729a25cdca149175016e04643b687cd2bda212c45c4a298d3e003c66f48618d420e443048689141a337c3358ae72f32557c4aa886118912256506889493432cb409e8cb0917332a428f8c16912b017c626955d19911ed62c8835519691646514859111720d5467480b3885a5a0497b815b08ae1a7cb9593af038e2afc1318413016622523d9c2df0f6a)))) (q (q (ReplayFast.packedGroup 6 0x2e9c1ee813712aa44ec5cd40d9829e036406e834b06ca55746d64365829e036406e834b0d1a5e7caae8da8869f55746ce434b8cda0c5663084410472321215ac6011915037601380dd00f103660a7866d01b2045c1a58ce10756009a0a7c0ef136d04de443899529a245d41b487cd15f1036609b868d0cda1aa44aa888701b22bc206ec3dd08560d3a06cc1370d1a045c03c81392abe0d9401383dd08561a3433686a912aa537c33684412aa2036415a814f101e1a343548955132a221c16883151442326c21494d128521dbc1fe80bf01ba0a5a1b2c02707ba10ac346955f004e31841a7c31d068f01fc2b84139aabe31b209bc0ef13ba03bc5178ba4822f60ac08b845901de009c336813708b204e41a341378bfe009ca9a813718120d945d283b32d1a1f341a74117b05611640778117002e009cb0b81398756454208bc6893056116403c80ef0cda1aa44aa895f132a23cc23283b322a2268427294050eda1f34013831d2a1201f4077897d269a02dc06b8369027229841b5804127fa0094b5b811686d3030c0608b9880f30da4013807907ba0f4c1d18d1d088219b41ce43a3b0560da21cec2391aa50da6013807907ba0ecc07783658cda0d1a1acd5f71a390d2e68e88911aa50d1e5eb83019bee2e92123d6bf1a6508e607289b282d326744aa4079868e01e203fc31d2a120bdc5304079804e01fc0e28133025a45cc0e180ef062610ac11c830108aa091c34d807902d223fc4924247830a091c03a8b028603451caad8c108473009c18e950905ee2984180407f868e0d642ff80ef004e01fc09b86210c5a06ec00b8759048e0d9203fc3130856111c013835901de08e403f869b00f2189c49288ff0eb20b940b492ab037638bc1ae407f804e1a843188369026601fc27e9411210a0bb439788ff2c82425a03fd2ab185a28041a582ef2c8e01fa1b4c1bb048e2a6ca8842398bfe08e21b2c68911921aa44a98955229a26541b2423984722c5c62143658f8a57dc6124359868e009c18e9509089a0c4c215841905ee0eac53081bb06d24f64bab93fd060218b43f2950b049627246148c2d23e601fe905865b00fd0c0618e842b2eae113464c8c97246221ac36e8a0b05de196c15442f783962aa2123d2ab185a01d40c288ff001a5052077c02701de58bc2298359038e4ebc076824708660c4c04b82e715e9091e1ac802701de091c1e280970625091e077962f004e03b4530959104321a7c22982490a9a3d5404b9647073a473413d836a847330d4aae8c12843306bc97b40ef804e03bc1ef854c81df009c10c93af01da03bc4254219804e5a0417b95910d3e114c0138c19275e086412382a32cfa1f044068a5b0471091e25c83c5042259f491791f884330bdcac88027275e03bc0768a6101ae1a7c2298c190bfe08641b583012c8e4734a7585a9048e42dc05b955486034ebc18086a12b221a7c2298c190c4e188440385e3259e4734745870b0ad20d9210cd5910d3e114c10c96472e420d6417b821903021a2401393af06021a7c2298c190bfe14ec46486a90a42255210cc0272b220f144018219049603521b2c9b918510bde01393af01de03b4530869f08a630641ac81c70866104417b861f06ca0dac2a083210fd2092cb0c83a32f060c4c523828c8c3f009c2a6821105450bde18e82f68a9b0d641894521910e12a6ab58c1088234ebc07780ed14c205bc069831307be12e431383c52b0653121e2d413137d0e76a758269004a024cac243918c4e02640e04359804e114ca9643038cda1aac4aa888715e100d6630955d1a61009e19482b9006a0e7401383071539009e19482b9006a1a841e2802715a60bfa013c39d006a251c01383910d1219b41818953229a2d4458695f706b22bb45a343c5806a0ca415c96af073a00d44a3802707220ca415c8d3d09b6254c8a6830516a260ac1e2439d87220e7401a877b15c10e7601a832905725abc1948391006a0fb428e82a5004e251c02f89d502fe175c2468fb90b0640b40a58981078a083c7f94391806a0ca418382b884f32e94030d55d17e100d60308035095228944e6802707220c0c4aa8995110e2a3c5468278872312a422d88b916be2c8c5bc868d11c90c0e34486aa80c300d419482b9060601841c881a115390e4622389ac80c300d422d924118be009c0d0866d161a1a34353895312aa453444380612bee2d221acc43d08822cfa181c03508b61a841c8406188b61e8435b4035804e0ca415c86a1006a01844ad8a5d144a29cc22389ad042624bca1d4061806a009c19482b90d4210cc920827f0d0a00e43c18a3b0606018454e899902de1e9431a905106325b440bf872b1f5e41340a4814b0f5a34da030c685006a10cc41287e304fe0ca415c83030f0628ec01c9241004e0b44350844708da0c244d6835902de1e94b8f839d0c6a05fc828904d1ffa3fac28f8faf0f5a1bc412984c100c238ea181d24102de317a109cd411072350a0edc4252eaa59820dbc05904a245a411640798f4a201c2a640398d961b34553403586520ae401c8455248200d42ff8735002e2d4c2ba87a30db60cca01ac03906520ae44ea848d205a130470f924108aa160c01382d120ae187c0ed8079062608dc2908adf07a209348048d4f101202040db903d1fe61c9c1098019082200d418141db86520ae422a80271186) (q (ReplayFast.packedGroup 6 0x3184645976d08e2224c3d2888706121b441db84a88a9b55acc0c888501ca45342a5d5f71a610cee077855906521a843d3831988960e34217868504fe0abc3c487832f6a1fd418c82e9246903be2ac842f06520cec2a580ef174a153413f876d149e2ec22a5c66d1136265c649433b88960ceca918683142251943b096f481df19b42b889850a961804007865701dd15c66269477199103be33693e701de26144498c8b0bfe181c4438c730f6a5ad22acc95b0ab215c4512868d061628143518ae88ae31564183895b128e1a3450693e7229a254c4498887065219b452289ef1032181c5048a27069629f22acca7312b61a34336899701ca36a4bcf8dac8a9b0da4336846f110e25545f885c315ee54d45d28a9917cd152e89e886e8a8b181c571454187f22a0229dc4172f1d14a63aa92f68a4319b46ad8ce13051139651282130cda1824272451f8c02539a0f2c5ff29cd01ce90294ad00e60792278c027167a1a8431a8c5f027e2dcc0948f6e89cb053429444b98ad61652259ca9b1381122e324855886672cc45ba8b7103be2c8a171c2e30f460cca242c441087a347209cc1390d91119e3038b4480ff0f4c03f41b7805a06da079c43d01e51066215841888231b5c33743ed8ce65d2a0d0c18703410f162ff870c87472a549d7438d880a19021c0c18707010ae619482b88537032414d435586520d521a2c18707d904f628e813c84cf131c1334169907e0e3207dc83901f5053e2788ad4826f20fc4b64037806e0d12030d55929dd00d609b80350d1a091c336814f0d02018403c8169091a18b40708955110e26541a583a318b10d2e316848d2d6a11bc08c80b7078a5884382831482d310440308c72806b091c208866d029e1a0401a8061174e2e5c4f5848d0c5a005c34486ab17461b4c0b44247848e1044336814f0d0200d4030846706960cec63f89af0472312c22082af18b90d2e336807917222e6c5cf8b97084244ec1a5978088cf053c336803500c21a24355895312aa45344438ba52bee3184b4882af11e1104626089d4878b18b4b10977f0aee1fc209bc6a10ace04da1d1c8a913390d2ea61895484330be48b18024829f01846458061029e086465e8c9c8433018410c814f0d1a091c21088190746221c1a589550676576c3428c7c822f10841d14061822e00d403043a38cce04a41d143aba9624fbc0e243a38d1a183c354439d92d21d0a1c8c16b22ed0dae3ec8d9a86cb18046da434f87b22a1a1a3cd032a0a36721a1ce292b750ad65dd8bb710fe2efa123c2373056086601a8061043104e60e58138843300d45d241dfa97e5a2c1a14161afbe2f7209bc0d3026d00d601a8ac2826f44f47904065aec2035201ac06525ee056c34f84572e564ebcb40833f2bba00d40e380790d420a7c09b81390cba0584151929905262b6cb0c84670f3905862bb865d026a125c2de8d1b23c65adc15a854a826f4bdc01a868108ae1a7c0e386a10c5a06ac09b8f632d0a198c2d285990ad24cf209bc06525ee06ac34f8457006a18b4aee93af2d020cfc34080790d420a8c2b48497156a119cb2392970f2616fa032c03500f21a8409b8065275d04de18792f7043256440ef80350d02115c34f81c702c605840ad97832c8e04e432e827514b604dc246850b275e03b417c4137ab221a7c0e380350d02058cb23978302c208640ad81390cba09d422b8a5b03be1a842b481370546147c4e58aff048e347a10cd591006a01e497b93af01da077c0b182692c8e125c10c4315ad6e478215ac03d1165086622b869f0d4208643168c190ad2403c3ad89b922c104e634086630a321b22032c13900ca18842ba869d02ca17d438f807301ea5dc428c80ad23c60a4a09cc6210aea1a740b285f508a648ac38f807301da04e2032c6210aea1a740b285f525c21cdc0e397670a2e07ecbb892570e3e1514ba883ff00c90a8625986aa84f3031c79042478cda1a2421c914515da326a09cc2332efd00d601a834f191500d609c80352bba08de6a9955d18d900d6333841b006a085c40c888711d62554563913b199100d609c8165275e199c11b8819110e255489d8c851032221c47589710cce37dc1d98485006908de06b9819029f01e462b413980f204dc34486012b76557c4aa88871032315a09bc181067e005a099c1330132071206ec04106d501e619480790bf6218419480dd0cda0ca403c885d06a903be497969081bb01e410b8ba481b357dc1234079804e01e406c8aef13a903660778137174a04dc06e834b026e03742b980d90866009ca098139063a0f4ca84807f05ee05ac1c88024827319b409b831481bb1a3433680dd087a24fa06ec13701ba31b209bc0ef022e036409b81392a6a301453c816f17cd04e609b80ef022e0364013813917960a846028a7917cd04e60778439124504de077811717ae0376184807881b3037409c866d004e036411b82b5029e005c2238137062908de09c982b2aba03641848d52827303bc13c40dd80f20c2406e4137846e21d206ec66d01ba1a34354895f11e6053c245813881bb03bc4f6955f174901e6013807901ba10cc09b83470d1a19b4aad831486970ad4649434780f201f40778ba501825ca4ab5414fb05631b209bc31d07a60d1a06ec0dd029e045e346955a81bb045c09b8c6d01ba0d2a09bc0d9022e03bc013866d172a) (ReplayFast.packedGroup 6 0x1cc4af192f7275e09841cc838b00be485414787652de903ee05986a10ace036c07b88fb1eb502ce01580db1a7a091c119402b81b600ac1c080b3042e03ec0808947002e074606d83a1030e55e4443888f12aa267c35681d1128a0f6c53689eb18e507466da89eb1af1040606d802b0166298c10b40fb805602cc10b80bf81b619b4abc888712aa44ec6d640b38166164401581870572345433580ef177902ce059805f002e0ac401540b3817e03ec059887f084e2fc207dc66b01b633746028443047236a206fc0a717dd02fe6048a7119bd02ce5d284ab189900ae07d805f016600ac05f866d002e1a2410b80db0d4210843558955110e2654b5a81d31032046405b8b810906206c373885516e502fe5be80b38056085c19480b301f500ae0158b350056040405f866b01bd04060158b8081bf036c42e8b0a817f2c342398b6c805703ec06f80bf01b6017c00b86890cd601842c8834308460d543508bb1197e337466786ab2f3625544ac876d110e2434a68834b016e32e4aa68607090200ac1858c1a817f03ec06f80db0cd6017c00b86890852040424186ab0eda254c4aa88c1110e2654a6881d122ea02dc08c87cd017e036c335885d177a602caf68bf111f62f2c1138b8c817f036c344866b0d5625544ca91750852221c0e894d1017202fc4a991d109061dcc3b7885d02361f445f888fb13ce129a080cc050cd603be06d885c81bf03ec02f801701be164433680ef19a203dc4cd866d0b221a2406d86ab12aa221c4f78cc106aa1a841a596c481bf03ec02f801704921a2406d80df0cda4d34355885d12a625645f988c123a221b44bd879f0f660402124c0db15f6301a117c0db006a2e0207dc2ad045e085c124825901b600d421482bb197a2c8406d8035095a2c743508b1f0d16029c073879f01f6254c44f876d23a221da15dc24904b20a4606d95f084b3036c01a8b7c8493036c01a822f042e2cac59b8291083e036cc0c955b2ad6035c3238689110a4ee45bc914b02ee2d2a117c259055a036c01a822f0cd60922156c0db006a2ccc59b87eb165d08ce06d823284b3036c01a883c8493036c01a89af16d908ce4e282da845f2afc59542139336037e07380e317e5036e109883f01be08cc06d86a114ba09244cc8433042e03545d6866d083636a43d187a512a2507c11780c30ab6222a109c0df0466036c3508a5d049226642199241042e03545d687a30f4a254411780c310461db412c958104260ab402f8ce084b308cc6a940df8466037c4a88259087a20fc20d8cad1b51096611986a114ba036c12492411ab6037c4a8866908661a340618259055a017c4a38ce1130a1a9c2c8895312aa115414c914d110e244c1c68a832bee161c68c42598d420a9454540df84661a8452e8d3d04b220fc06f42598d4208cc52e80db049210cc13f876d1a7a49043468259055b08cc63642598e9a293c65a816f19c10926688883f19d108ce22582332a5a009a119c23301b62ef4b58821684670924183823301b660640728d028493092434680db0b22096469e852519f1096606d859127ce224c443956b0465092606d891c8467036c62b422b8e5e0eb2109c6692ae6608c57b4203a11217247308fbd04b23eea0efc3b50a75068644480830349042e8a0846e81df1a24579881881b7036c077866d0216251c9d780d7034220fc4cb8c6c834303bc08593af01ae251cc0c8c9a8217036c3508a5d01de170c34481a102161a2406d86a114ba03bc21080d50f36115cac8869f065236a40ef8d3d086a0a644a88a1701ae49b20efc0ef0cda24a464d410b8d12170c06d86a114ba03bc08581a1907e14843418383164e31b2085c68901b61a8452e80ef0cda042c69e838312a21a0c4f783652e25042e06d80ef01aa1e6c64d956b110a230466e8d69052210ecbc540ef81b61a844cc8a5d01de34f44a8856701863c0c46c8f3901ca36a441f8d5281df037c41f8c6d28ee354a06fc66d1b525b2464d40db81de0e8c07780db0b0a068434f834101be042c4a3833f1652116c5988b5f16ea077c5b8410b81de036c2c2842f2b22035439881c70896170c15d40df81de036c2c281a10d3e0d04b4091f118be037c4a383331b21037e3448a4512aa33145b940db81b6037c1838a7281bf036c19d8213062e03bc06a87a32b221a84ab580c111162224443886d119e255406f80172bba0b5c512845b07721e2c3e6810b0dbe36b4452868b144e0becbb88a08821719b46e48da91aba2bdc50485ff0aea25e206fc33b065203bcac8869f0896170c34484e52c8e1d3415192970bfe1804303972b00162824513823311f1036e077959101aa1cc43cd869f038e112c506833b0426262406d8a7300be10b44a39647101a13943e4830b2e8a104c502971f04920adc73840db887e0c5c210956b01820a44442888b2296230445e864b1022204c94e82dd055a035c06d80df03e208ac9dc8203028e042a19dc0ef2d0247c451280170563182437c40ef81de0c1c07785591a7a0cec1588bb117ce27bc44291d112650cee2ac86a101de34f42b380f714663ce2158c55901de34f4350856706c503be2ac842f01de0cec5d2956b0182222c45e8c0517e21de45f3827f0eda0ac4532433b81de1564350833b0f4e003c34d83b71b4251dc64943b78d0a5ed43e6842f04fe1e0c28f854d190a))) (q (ReplayFast.packedGroup 6 0x254c4aa895f110e244c4798d4101c256d462140e19aa2352433680c30b0e54348c38d5881b3257c4798953229a57dc5ea95b5171500d6017802b01b601e422a9699004e01fc02f8299086202fc0778035005e00ac06d807908aa5a64013807f001e251c34480fb01c2036c4a9895f229a23cc232915101d2036207dc0db005600bc182807881df00d4017802b01b601e422a9699004e01fc4a3868900c200e407780b280730a642188455038e5934182869f2d321a143c780392c021fb4121838f0a8503be077843915d903be4aa88872b7a34a2030c0db005601e401a802f128e02cc06d8079001e009c18284552d3201fc4a38689053201843c7919b0072580414087ed0fc6092c07780d7048225d2030c0db00f2251c4a9895f229a23cc03095f72b6101864af88f312a6453406d95b100c219a4b5f8d2080c3036c03040ef92a6257c8a688f32c1256c201ac02f0056036c03c84552d32009c03f805f053210c401a80bf838e5934ac8839f01a900d606d802b00f2009c007802f08aa5a6403f8947006a02ce33680fa80ff10c41e982f700fe0c749ec9509042900d64a9914d06b22f5a015c02f2d6200d40158bbc806b029c007802b19d100be015802f006a164410b8add1809029e06d982a806b00ac10b800f17ae00be336802b01de1642015c02b001e00bc1e180db08ca23ac4439578805f036c5318947046d00ae06d80a7005600d45938b28805702fc20b80a7016600ac01780db086a286c0808b7d1b5219b489d895f11e625c45638d4119ba05140b194f88203029c059802f017e19b4015878f086a251c344841701b61a84355813702d2254c4aa895f0872474444388f308ca0f0423780b70526144428b810114f616da080ca1b275e091406b96190f362ac42af8cc8817f029c059802b005e003c06d86a116ae00d4336805f128e1e3c8cd86891aa61aac4aa88872d6a11bc08c80b70526155432e8519062a5dfc24b853102023512017c00f01b602fc0c08689022e00d40174117801e045c20b80bf030219b406d80fb12aa257c44388f3158e11941e095bd197e0c146174117817e0604344866d01b60a846a540b3814e0ca400780db0cda02cc08b8125006a2ca46fb92f709e205dc0bc41258056251c8cd87cd024a36d41b294e6824b251c34484170cda036c09b843b0d5625544af888711e611941e08819199e0c1461c4117801e02cc00780bf030219b407d8955110e2064ade8d8a8167036c5ab8d5b006a2064bc28946814f036c053812501b602ccc158c048167251c344866d082e036c09b86ab2f42290408b895e814f00ac059800f01b61a845ab8bd7006a19b43468435128e21743558cb512a625548a688872bee11bc68e80b7014e274a08bc8f308ca0f041828b8c8167003c06d80b3022e017c092c03530562c3208bc00f016600ac092818101b613c401a919b0f9a147cc158bf68167036c5ab80b301b62f5c6ad8ce1022d049600780bf0302259c07d895312be23cc092841712ce036cbd0953512ce036c23192a907f22f9c5fb8a8117e104964b3800f017e060407d895301b6352c5eb8d5b19c2354c2a0955682371a7c0e385752ece0aac28b851905ae165cb0c932d1b121ccc0fd410184d2119c68993b8817f036c54f40b380be00d2053c78f15620a4c50d96010cb20aa2030cd0d1a6100ae059869b0056018405383c301b60e84335834500be02fc0e392f702021a042ba97670a32165cac885e70b72495c08c87cd0e2904066fb8c8a817f02cc02f802b00c2029c1e1866b01b6066418040b38056036c0078a630301029e06d83a1068a003c6ad8a631ac227ac6a2861307b5018605f802b80c20404015800f01b6251c5ab86f709b50186030802b0202036c007805f03021bdc344866b0165018606d8101001e00ac02f818106861a24211866b0652356c53a80611a96354c053895512b2221c4ca890d2d6a074c1a5881d1036046409280b70172351457f876d0f9a1294638848109b2135c08d80fd000202342a28841073904060158b8101b6003c02f818106520404ac88dad0cda1fec89d895312aa47444988887103227bc6db8d9b06964ebc6bd80d70c0e2782080c10101b660ac6044101801e35b2015c22f01b600d45948b6d10fe2df2007c00f060e00ac06d86a100f200d409e81010b0a0d142b380d3167209e458c410181b601e4015810103a20a4462b413d81b601e4350813d01b600ac03c810103a2315c21382b483a3036c03c8d012aba3152080c0db00f23164aae8d048057003c1d1832901b600ac1c08101044e00ac06d83810466005c11c80db03a2268211cc0db0702074434680db060508ce06d8a630055089e183800e80570ca406d86a1005604f6b0f8101801e036c69e8319006a578c18483e681f71a24059c0db0d5500ae00783070056036c0598b0f161657c458040b380561a3406d802faab62ca2015c00f01b60c1c01a400f81f6085c00786a101f6085c05980db2c3d003e01580db0702003c07b842f04fe1e0c3b686852f6a1a6c69e8187027a578c31c8f470bae38fc18684c1091a160c2388ff3049a0f54143826d050a40b490b871302fe417c8048e87005e4ab447b8fb922ce0644a2996d281f700ac06d80fb0702298cabc8585001e221434d88ae81f70ca4015844b071a10bc07d86872b22) (q (ReplayFast.packedGroup 6 0x22dc42c887106c5047668a8991083a058ca678ce3087e341c3ea87cf0ce2344403f830320061f4c08e812711d223ac3b788c1110e074c68180b90f3e039c11482de86eb345420e807f01b50d9668389912e92223c4cf888711d63454688807f2bde12f44a2834519460c1462b43639a2237243ec8db486c318940de4359a5ee01bc9d7435583be21e41c3434b9c7a1e2a1a3c44f2ba607a40b68964868b0d0462343438242341a1a0cc390fb2307a19fc33f068249c461843418eee1dd4605433f9b32303c3be8c44834b048c30281a4865f0cbc39d433b8e424dca199cefb01fa39ca197c503009a456218ccc7d2be2366a016c02d20190c5e35985dc862b240c35c41998b160662181c41b232a2b1a180c3d114290bee6e092bd1b6d0bde41d8d9a85c30f1c6b442dd96ae20ec5c041919f8a3ab40c890cc85b70b6c72a8f4d04a23d2a16dc2db1ca6094c72842db84be2b5a16bcfe92c6646a474e42d38fee51a426a84cb22010b2eb029258858f0b1c20942bb89da4b9a15cc651281d065e0cb8c26856b10c42914055a57a015424f42b387623ab2158c3e900420faa156c37521950aae2e285c71fbd0aa67d98e8103123dca150c3c7077e34720cbc3c7077a30920c6c8cd031a06240cb8fae831b39f40c68e5e853b1dd447385c085271074b554291980a20ec604428fa56e4e7c52442818ca61d2a014c0292a2909fe34c8a430c9a159213cc41b071109ce34b840905320a744d3949284d31a643b8417382e638d456442678d2a18943b842618cfe434212ccdd30add07b61b79203096e0a6c00481ec84931e7c01c4247907635ea122c52f267e462201cc039126e498a121c43d27e2582a0d0c11f03425cda120c67b0c7508de34985b2843b05240ef82d311d2191c6e241e5ae0216ec47f410f8a5e0ba41778697088e524c183810f03ca19f405386b90eb208dc1eb82410372591c10e8e24846f1a5c33e86b9014e1d64223949308da100411b9647043a08ea11bc3a7035e15b20f2c10f0a5e0ba417a82ef088e524c18380d303ca18bc2b2875926961954120846d080208dc1d381af212d08deb23821d13b10796183810f0a5e0ba41778697088e524c35e86b90caa19ec12083ab046e079411d424188d60f5c20987c925d108de3cc879707563a2cb9395930481043e29787a305d20bbc34b844729260c1c8f894bb0c4a288c40187990d7a1ae432886550cfa1e5c2b2810f082611ac1d582370ad909061b0823980be323211bc09503ca4ffc388410f821e0e2c3ef81bc844f041489f81cc806b089c1848034844f089c18481f919bd08ce93083f7056508c633e86970896071ca9c968504c64d2c35c814f0aa5089e184830b189a089c3bb881506160c24118869908925a142978adb24f108c6113830917621ddc060867903b60fdca908cc8845f3a0478480fd1e7d089e1848cdc842f110c07188992d2108566028c090eea2f9a104ca6917321ddc5f441fb95122f920fac14b029a2f220f7c76d0caa10144148ddf1bc24d8c6f2410b818619dc08541e58a0215920e8c4fb0086127a0ccc4cf237a23d20c1d04d0b8e40ca0bbc5750cfe1a54319848711be198c3b1847f05ae09cc524873303e905c607184432a9e59ec94e400f801e0cba0b4c00f07e1058e007839682af003c30a4145801e186209ec00f16f504de0078dc2825f0ef40a4843d01c60b82092c01d14b9045e31485bc80ff33a403f8d148203311c621883b184d03ee302888081db03b41be40ef8d2e1af409786ba815b02b4ae240e989161732013c80b004d031631186950c2d024620d93752e91018e06080c31815016e22a949280731a3c2b58603094a173a016ce751fc63fd4146802d2016093480784f3243e03a2016c72700b600b412684c701de3ccc01c944111ee24048b3925110ca08c4981927301220b441b885c3030e018c14a93651f4d00e612680ef1e661c9c02d803922ce4944118930305a20dc426392730b86147407b900f0aca13f4808931f00065e0cb154039898e1bec02d802d10be227447b809113f2082c24480c5054a048c77e80391ecd03be26386fb00b600b407d848924a61474077885f113a024407e89f90416061c77e82a50246583c7b38045272103be393805b01dd03ee393805b11ee03be8b392510462039c2574039808a131c704928d065614747d394410072018c47b40e99fc6405437a81ef289e3bf49e08209113a03a480c87010ea2564c395901700061d743dc898a81d3513c77e8209114225cc37a8e7501d2132c80895ad22da16a428e87291b2a405c40a975281d34bc473a805b0e4e082444e916704620b4492886f505960dc499c927301fa061c0c1847b0b863ccc979938681c31f640f24023afca008c00140df8d2624d206dc43d08c623a4475914d132a5afc1a38dac81b3026c18940bf8a7e51ba05dcabb078a576441340b3801e35da053c62f0b5d01fe41d8d1080f31a44b634061801e02ea02fcc890eee1dd463b403984a2099a01ac00f19b100be21d96372d2100ae0078156804f05c42fb400f81b600bc22a802b00f25a6401384310532017c03f80bf01b6003c017802b00f21154b4c8027128e00d401c807f1a8201846b480a701be301a030c30501b100e601a802f0056036c03c84552d32009c03f800f128e018401c80b3060a) (ReplayFast.packedGroup 6 0x6b40dc81b30eb213bc27d8501057243d40c080232e2e4cc41e994cf022e57844b08079a0a601e47da429d87a20a7401581b903660fc415c83a10cfa4a821fac69700550fc60158697053a06e401586e30ac90f461e8829d0eb10f461e8829d03724b9c1ea43d1853a00ac0d681b907a253721eac3d52066413419d902487b73bbc7828f0703323bfa1eac3d506d20e3480f43d5a0620d0481143d18ca2263ca5a90f4878f0a5c79b43c589d2138c277887a877341342e48fb0853b00ac0dc86970c2e578403e829d1a9603fc6aa842923710a761d981b900560edc0c086970c2e578420d843d08ba23a4475914d110e57dcb5f95bd1b320a746c143b780560ec60d681b9074503fe06180e501fe219c434914d110e0eae556962487471a5435e92a509d2323a1d0c04309360e7e33d94f083bb194c0ee40a38d2a028ca70439d835a00ac34c81e908a6098c97f418383063ec20a2c4c10289008626c80208733134401043978e7e00821c7c4d300410e362678020811b02340104087810e0082042c08500410e2630580208703180c010437d899a00821bac4cb00410da6264802086cf131c0104341898a008219dc4c300410aae26a80208273188409c426185560d020a9c61d02a5009e34d8026800b13dc0024223830e088a076c0ed24f5017602e833a83a31c040e8406184c20182153ca0300c106a615f81a8846f0ef4153413b802a04ea051c67b0d2a028c2ba91590e6e16e4901800903a508760c081f9002d06462b086450ab9063e0c78190826f184401041319ad204dc6e4841d077a11040988da8826f04dc21983671ad104de6b48d11026e087466e4137826e016c3fd82371b510d9e09b85d1025e33721b2c1812a5e005a09cc5750d5e4b7c0af813885570aac7eb85cb2255008e0119460800b05a4315800484cb09949fd43419fa244242e4911086630cc44ff8b848663038c0728c14862b1a5418a432d80c63c22045c08b00410c6e931802084131e5c1b48f0903f708240fd40558d7e01520bec0692e0649f40be418d837a063218bc19705fe088a0cdd56d2405064e0908d5a831f064c0cd818e817702ec287802085c304846da42df85c2310a0c9ced10326399a169c65d0afa277c01242a1908651642989766853b2b1400340f1804203c48164297894a00820cbc197054223545ab4197832e2c52047c08f00410a4e28682d3004109fe03b93b2801f003c09e42798a1226e401042478bf200820e6c5d50c86174a0baca3f1b0d054e34a8575257a499c4fd41518186314a070c3d106cd02ce24b8174804300840a88c72804302cc07080211a8a54e406b9355028e14bc3cd91890ff6115c216830708da32e418583b3073230a41968d1e82a302cc0108d4503f235ec33c80e12a72035c4cb402181c2115c05995910ff6054433e80211af2091c5d68d3d140610546398ced0182054c5ad8279023e0f0c1fa8439039a347c4448aaf119e490c4104153a99e14a468f415181c2115c0598d6f02a235ec33f8383140631cc20d8ced2b7a222c44388bd11d6077c68f94cf16b628e41fb95271af105466b780e101aa1e6c20e8d791076220a070c0e11ade2f7405981531a8a14bc0fc879b1af610a445a8d7081c32f746b880e11a8a10f40a88d7b1a7a07ac639415181c22f746b88d4501ca1a4c3ff8d7881c302cc33e869703f235ec13f8b5b2a760544a6e86e319da35cc0708d7484ff02cc0fc8d7117ba09fcbb68ca11a3e47c400b427f816607e46bd8893110e57cc639889710da2f746b880e513e64552118c5db0c6d0086b58959101aa1cc43cd8d71038e02cc33e8697197258aca3f96052622039c3b487672af608c46a2843b0c7e09fcaeb976716b65e0c4cb89a918e60084676427f81665fac93492f684d31814090819f1b0d09260a683bd154108a675385c91cc507ce06180c118ed06360c6816883bb196435c4153887a35bc20d8cad1ae1054634b86c680f3171c81c4031a8b259aa003c6790d2210f441d841d101e090c3728463052646446b388e911d61dbc8a681f3110e0774a68815302a202ac0188007109e212403c80e5052e14541fe88730f7a0cc418d41fd8d32071c33f935508ea09a4a5086bb062e14cc13f41d5893a5ebc24d41d3a2d61c2c0fe859f0a2e12720b1c679053904768f88d428073345401c81d512c2047459e8d030852341c6c38885229a3284bb6849311f9047601c81d512c234540b181d30a5e1e6c6818429116a047467c4039932200e41ba8960807300e41b28b3c83ab00e459e8d151a0e058c3cc9355027e051c21481211b0e2214498959101aa07543fd88171ee61d8411488fd231a1a3c68142299446179c38397e283ab2cf4683813f02423de20e9cd030072258407281631a0e3ce492e816702863db42c6858f207e4084317849b024f19f49a5411d81ca341c338856319da34444cb8c5706160c1c1a0875901ee1cfc79e403982c61a646838d15023a114c8d3927b03d2340c47e80d7028e1a3c2b5812719f2232c01c8ced00e6129403f903c824f10a4338880f0186144c52f944d0bbe223c0ea40398d32232c67691e5007104760b186991a0e3454651811d2a7257749aa80d711fa051c0938cf91196344467682491a05049e08e81631a2a577447e953901ae340c683856b1a2a19c440785130d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x58ac50f883501ee084cb23961b1ea618940bc405d849a424c85890a12166205c3ed90ad256e134c1448e9c80a73fa424684af287e430c86283671d59004e168824d293240bc16893bd049a12ec1b796cf2406510c95b85030026002402983052df603441168f171e3e0ddc7e684e51dee135c4e9403b8e063fa438086ff0d961ba487990b521aa00ec105889d22ce133402e960505a2526488384bb256e11c202ec01d01aa448c07b805d1eb500b614387030e021bf437f874f049a15a42b2867d005a12b49de8a2d09ee09c427896cf288602147a88f4f1ca6205c04594dd170102163668333010a3a6c7528e991d46117c7444085810a022c07e83991e26424471890a320e23efc1fc85e9293a0dec85243338d9a3ff4702833307f25152278c4f11fed13de1389008895b28b43a784ad0d960dbc016827109e339cc1b38ff8895b00b438082711fed117e40b87da844b117c1cc8375203d06de1bc8002805b28b401640bd835e02f4a11402d805a1d3c2b484cd0aca19f4bed86b9256e135437e86ff277a1c0c38086e9044a0d94b238371143e581416893bd095a13c427b83671fce06dc81c44f79fca40a40dbc337036d13c67438e8309e239e2112c5690aca19f4bed86b9256e18948f885e709561c240458e5f06ee136a016c74f0ad2089426685650cfa5f6c35c92b7050e1c0c516802c89e30a5c40b8dac89df2f2c6a18d1d1a6202746a044e58b120e6473744db9a86347441d8d4089b3356c26bcdb7107636d226ac52f061258121dcc7250f720ee219dc33b21d63aec1ba90dc86770cec1cc836721fd0cee763833b1da1133e26790ee89a742841b390a689a317a4a6644cfa2060d9c76a44cd9492016cb02414d829a068a265c091191513263f985a1090f1b2c24380132405131e6d68bf1190a2b446a944c5993a1de46d64489891231f2261c54b1b411306a66939f295a469225ecfbd1cd609447e044afa20a3b5c1b390f0875b0ebc1d643918c4a0e42254d39f299a20da136c26d095d129625484a4895f1a544c6807121e912b6740902706ce40d2255ce87205a0d9c81e44a9afa236b2253c83b1b5912966cc8dab0efa320a249c29f21f512367f4967700763aea245c37d1cf5122633a8c9c890f1b3424a851a87a30f444194427884e39ea241c1211a1111fe73e83691cf111c688c90f307323b621f7ce7f08e239f21f3d72526ba186a1a3d00d20160d0480941a38712022c0d1429f871a0cec88740c78cee5794a5b80c682ab0a7c4228b3a827b04f40b4867d29ea04f40b493af01aa0bd40aa421da05e40841a09040839b2db409e800f26aa073410e807b03f22caa10ec13d001e4d540e6821d0d1e07e42978b0f0f3603041f741cd961a01ec33c80e5132e2ca2007c13d001e08720bfc263068d003e0078b6c824f05fc5ff84490d3258ea007c02b001e05a42b18126801f003c0e643c78cfa5faa007c5ff001e4e2c0b441cd828e0a5c1e3802b052e1e540e643c7805654e406b81cd8a5e46243cd87fb032224dc0e642958f82335a0aac6970cfa071c22b80d52b221cc469f86630f8e176c14a93110b021664b42855280f705a433e86970d76158c0b48d3d00f60c1c384807b02d219f434b86b900b64adc1e386bb207a387c1f3821d02fe0a5c0aa8fb887cf176c7658531090501ee1e381691a7a03dc4e283e700f614ba1f3c7091e8d01eea3f82730d2e19f435c844b231210b4974846d06161cc42f392f926f20f9c4eb807a878f1a5c0b4867d0d761ae48f88a1f255e18dc40283c7159e125412595c3138a37ba1e3d2af100a05a434b8a1f23e24e7c10e8d3d090e092c1e3842d117611ba1e3c9c501ee0f1c23f44878d2e287c8f8939f2c0a120e182846e88ff2c1c5b78b4d16d61a443ff446f814a11ba03dc0f7143a4adc6fe807b1c4d05565a18155160d11ee4f2954e88eb40cc3dd903c88e73b941c68ec488e30e3473b446f8eb21022233cd5301ca2f5a22fce79067639da22dc0a3007a5a7a1fcc0af07f1109e820838f20411026204842688a7591c3ad443f9e6e0df479e44279cee39fc1a08e78883f40a481c834120b50d761ae8142883b1e6c0c8441787aa01344934409881240941b3903288130df41c7901e87fb3c041be8f0687f314d428d43f18d2a5d9a1e2c6cb097503d604d80a280df03dc07a806f26a90eb68c283ac877305ec1bf89428703002424f435b8d260e042b58155052e117cb2442ad86b60ab486385cb21ad0ab62e382ac87634ff49d482cd23950e860aa96a111a5031e063877d0a590e763e087b685f304dc6ad41b3885a52aa0d6d1f118c1028e1ce802b0146045c0d981ad26aa0f5c0dc80a703ba14bc8c4824525d20c1c2bf80d305f2570c1b9439d80560ec408b429d8a5e1af4a7a8a0f0ca243d208bc02b03724e2c0dc94d50055028e01581ad0742028c97f839d2745028e1d08117053a00ac0d681b9036605847098f71209a0f140518bfd03060ee41d78002878b05845fb858d0b16416cbf39024876f263ca6e43a1876e00ac0d681b903020e8401184e90d790e860d692f703720f1414e802b03720e841f195e10d2e185c1f882088393072c0e482f887e310c434b8a9704e625dc1e8caab1069082606982088743060414e802b035a06e41e983f504821ae433f89610f3201e208bc29d0056) (q (ReplayFast.packedGroup 6 0x2543ac83d4800701540518541030e00a404c803f000601c47c38f851f124cdc1c68f8a80e3170c038900b03324042038c7592025000e2a080a3005200fc0df809923e2010402a85c3030e01c44c685f1266e05140e881b7000608ec6f888a3240e41342c5815680070cd40cc825d248e228c81b8ffd0792000a0dbc1d1204a408c52881b71fed07467b88f6f071a3da20a2c1451ef63e041c68f7e828b3f947f681991fd501c651680a30132150420b4029814213a428081d12066061c2e18541014601540d3835d12ba05ac0af8553014207241bb90df1f22051449e9219248e421c0148257213e01c4b80962d05da1974365826506e500a62e190df028a24ec4c38553074617cc873871707961b0c37482b90dd62004a4f822121c60de45498431069a0b340f1909f00520bf416943a3a3e6427c38d83cb0dd638cc8714377830e170c2a080a300aa069c1ae816b014240c43778199028a25044b794831f065c04bb587131f320f2cb6e87a904ba3e5c7198f7c86bb430486390c903323e1a008c01106b90ae637786ed21c907460508541074501562a9854100aa158c4b593fe80ab010c0e8870f0b2a01520e8c2351fce074411a80a3201907460e8823520660ddc0e885530a8208d402180a30b86061c378825d09e25a7c71b81bf09ea051415c894100e225bc271871b2df913c612e8541046a069c30082b927fe47c40358fab28423fe21bbc1d10a8208d40218187221213c47ca81a70c023f3c15c84f527fe02fc8b5806b1e3644341bb90a889e3150411a804301460464b4f84f521fd138e8558f8320e6491c90d8144879713c40a24235808601b427180a0819b0f2c4558234815f033406980af0be903fe07f8bd68c4334a46a58d8b1b3626ec67c461f8e5a034230ec5070449186e6c08dad1ac636a20e5c50f039646721d5c1511222246c8a6888f075503fe6a580ff1aa518665f386a517e10d262a980d1091a0d222fdc5750bf5185e18280f7212d18562a0852486ef00cc1bb8a4a87930de41e4461386161e5a2eec5dd0bae139c4fa461187ea12a2238c5530b3d0e7e3018575034e0e7a015c47100550e461c8802a8c1f479401544cd899a00aa305d1c9005518269de802a83830704015436186c200aa136c26d00550a7e14f802a86670ccc01543a3874600aa303d7bb0055180eb9d802a876f0edc01543b1876200aa300d0f500550e7e1cf802a8bf74ec401543f187e200aa14ec29d0055049e093802a8bf353d401543c7878e00aa037c06f005501ee03d802a800b001401540c5818a00aa0bec17d005517de8e5802a8beb4ea401541dd83ba00aa0a9c1530055177e54b802a862b0c5401541d583aa00aa197c32f005507f60fe802a85f70bec015428f851e00aa087c10f005505de0bb802a84cf099c015405580aa00aa2eed489005509ce139802a85730ae40154281850200aa120c2410055175ea6e802a848b091401540a7814e00aa097c12f005503b6076802a81df03bc015405b80b600aa2eaca4300551046208802a8ba7232c01545d18c6600aa2e7ca49005517363b8802a8b47168c01545cb8ba200aa1a9c35300550e561ca802a8b8b185c015401d803a00aa2e0cfe1005516febf5802a8b7b462401545bb905600aa16ac2d5005516be2d7802a8b7349ec01545038a0600aa2d9caa3005516968ac802a8b434d540154597afae00aa2cad7b700551646b7b802a8b1f575c015458da55e00aa2c3d5bf00551616a9e802a8aef52840154573a69600aa10dc21b005515c6a5d802a8ad357840154567a54200aa2b1d2bd00551586974802a8abf4ad4015455d8d7e00aa2add2a300551566942802a83f307e4015452f8a5e00aa2aad1d50055154e34a802a8a9b1ac4015454b8c3a00aa2a2c62b0055150e314802a8a831894015453b8c4600aa29ac67b005514b6317802a8a571a6401545298ac600aa292c6bd0055148e35d802a8a431ae4015451f8d6a00aa28dc6b30055145633f802a8a1f19f4015450d8056287c3b0888c8a17115422f450994b200aa27bc6cb093d13c690496fc8447088c29544e5a0223e9c2e3900c848f142c123436d88560db2171c45505c508961128e7d20620d9c81144d793a24f0a0cfc19f2e6d1356045810489a7022ca5244cfae52534225dc56b0c0a1b52257d4ab272a15ea256c345072e0d8a009c0130eb111ce155839921f908ae2398ede80270f64009848d04561d42249c339007112363ac80130eb511c6bf7918906210cee22f8759002611543ad833b105d117e3a380130eb10fe622b82a687cf030c0608c74838301a40e0437b811645fa1b4cfab1f620d047d4433b8e52526a199c67b0c5216ac2cc85a92a050a7e317862b2b0508b68c283e68427022c73a41c18cf6027c53b861d13d1063e39480d18eb2004c3a84085a04e41641a0903480bb017414f849306d2438a02ed0f7224e0d04885405381c6258201dc43d19cd00b63ba8d8a802700ac138824d0e9e0a1c016803b0dfa1bfc3818fe90e021354266805d0512133434b86fd0dfe4ef4381802d1fd20a1c380874f0d961ba4126848d00a65b3c9019443256e140c0c7870903822f6c194961b041620d444e960522ce004a029c4cd0d2e1bf437f93bd005a0a1c38187010e9e1b34365824d00a60cec25784cf113a205c8b380132c0a) (ReplayFast.packedGroup 6 0x70c0e2810d0286013424fc2470be216f224ec525062a51e41db418d831a03d40df449b8a6a175a0abcd411ad210e40ab41b79a96358c6b64139836e04e224cd4ad059b0b3473f904d06ea40ca245c5450a6a17e2243c5cd002d079e17e848d1dd1027e2959795013e079c00a817c8573152c15c439987323cd2241c0f711f6393a1a4c5750692083223fc5571ea511f60ba8d5a88ef476c48a447392fe31b2238caa10182322a237c0c118c1109e21c950687cf57cc5d24213a112084c15584bc87a30714021969e878b143c2a843b993ee147a1c0cc091b5a32b46cd437f984e2e346198907185d0d46296854107025b3c2134341a05e122c8204333802a002424f849b0d9e14c4b8e432f9c5a00da18fce131c160d041c78e0d0576373a165c34701e20de4165870885b314ac23e42b5856a3e1a165c18b06d10ad67c583411f090aa6b58898884cb09bc2bd88ba84ab0a5c0458e7884470b3473f42139cd239941c68e6a841b152c05d85290a960b4a050c5750a9614d42a989db12d60282105c30703dd07c6b99923707ba09920f7c2cb0a5d075669d91c10419066e75690c506fa433a0bdc17b1f3506660668636815702ac73d417b878a3e4a0acd11d20720df474140cd819a15142a1854b051e11ba0a0c08b011a2c52066c1410a9603342a28543039a02940458e7a828315142a580cd039a16a42a180a50a9a050429e8acf0eb200cc04581ee829f022c088ce871d064d8c73f40cd8b5616a42a28543014a152c0c080cd02d2210c0a783eb07d20ad4069808b0e8239e4725829707cd0336066812b0a9a16a42a28543014a152c29e8acf0eb200cc0f781111c3d053e2a28543014a05a41998223042505062a18564825715342cc85a90a6a499c30488252b461014005954b0cc50446080808f00ad0426203840f020f0fd41e840cd8a9615142a180ee81573db40ca900e810f047c2414059891e156a019d04300663a0402c8086806f146c2a69451009a16ac298814f0cc61b3c01b81110a821602043d03506fa416202cce810066016481a8375209d01662a6833a80af07343844037809a57e2019c0330c3e3a041c790588067015c019803723ea041c0ac90bb03e201640bd824d010e04ac12a94590282019cbc985a51f423c9c25b94ad1a264e7ca6687131fba3d840cc906106fe042405580cc82f705ec70a839f223505ee8fa90bb0a1e3854893911b0a62066c830817b295a0d942e48fdc82f71c9470a85c30aa6198c2f58fdd06fe05ec456887d121e4ca41a88fa125e244c20acc10700ae3854b67920f0012355c1f885310ac5041e019861f21f5015e70a90270e82154c08381d500160024901831f0d9612642cf832e806f00cc7608ee10e021cb401b8e41093900de3808e152d9e483c004849f07e214c476a40339c2a1cf402b8ec100663b7476a80371dce4bc472d820b0a1e14c40cd91f520c23a8c0ac85c30aa60a84331812b0bd61dfc736420b8e1611dc24e800b00121d0418f8470806f3b5470a803720c217bc0cd8737299a041c901800903a9066e287853109a100de0198edd1daa1cf470a87b9006e143c29891f51d4605642e185530542198c09585eb077239b20acc365295a172473640378e7a38544218e930e3a160c8fa812b006e396c3a08553020d00ce0ac85e50066514415483ee806705642a594591d261bc42f28e6d0bc641842ec85530b861cf470a85471c9a47d40198ea3025605ec455921904160ca41dc8ee725e6066a0acce150e820e7c76a4057a04e022c02b4107899212fa02bc2ab00ae445c08387411a2614fc7af80fd1e45041e1558057222e38542a982a12116097c08385350aea198c2988487093a002c004831e820f1c748fa90b9017e3c8c2a985c31c2a143c29886630bd217ac8308fd906fe05ec456887d265203f47cf8f5f009a13dc1b740579c2a0fbc1cf838105b2170c2a585e30bca51648308fd51fd259dc8fa80570de2097c858837f02f622ac456921910fa082c994815906523e740838a5285b338541f7839f070246148588d132f724adc9cf8f571faa418488f82d906fe2cd42608b48870315042a28587240a1b2c1c043ef82d215142a086e0873f146c2a68531073e198c2ec9205096e005470843c989f228aa1e2c37d1cb10e8e4c98d52873f14d42a68ac086f30de47b843999e6e0d0479e43799ed60d047b443778b3e20821b3c5530a6a4892169c3ef05a60e3c1559022845708ac239912d071e43e217ec2fd222643a41c78ece866b197c19a435d8b9e016ca3f434d85222f5a17ec2fd06820df476243358b361f0a17ecee506ce43f2144c28904390b4e1f7904d07324092166c47f05560df481842b98aa614d44f44265a2e6365212bc72b0b7908861fa850a83c7000c25185410aa6143c2e980290aea276c30181b70b7507462a0829c80ab1504280852480534e740148003094601520dbc55312ba17b40e540299456143c2eb40038aa61504001850f0a41000e01480030136025c2a0849d09360f141cf4199a1763d8416c912e828b026c02ac54107a900a600180290c2a026c2a083d5013652d4142814500a9055e6b48ce71b3105160d38541076d015604b85410aa606fc4ae85eb03960152038cbf71a6a5d3c6ce405581361592014c2890007150401480030a4900a602a854100da))) (q (ReplayFast.packedGroup 6 0x14b4002818103061e6c00281810a5a13940318023031a03fc1bf83bb078209741fa882d0ad2136c03f8fa3048204b4008972e809b01140098031009a143c02980a70a8a06e42a6801d00a2496cb2380b527fe01ac3ee833280a300c441680130f461cc4246854d037206d42a292e7063e0de402880f1068e001417782e9062634f4080823b11ae0b0c15f91e7010a041c20f881706723452028c50f012e024c05a964700a2203205ac7bf1b7254740e540a780aa0132031d057207a171c7dc405380b6004a026c565008b00c429285450a5a02c41e4804d273a0112026c2bb0a490116292852d0439004e00283110062004a01ac48d031e173a018c5410006175c25189f48027026c01a83d9075a00d404d801300620f640df8525000a060403e84e507aa5684978860900f20c3c137827b0af610341cd8fa3059e0cdc05b84cf1a2900d601880050302024c04d83f50a4214d42878a2b006a114c1d783d4806b173c909802280634bdc04d86070062026c2a28a2d006a173c02295c311f60e6201ac09b006228b42a6851b000a06e40da85450126025c01a96472f06496c1bc830f04f601342fe8df9106a0ffc02880f70fea0e64412841f00a6231a028c6d70afe09d401285190ac9013623083f30862042201ac0310a9a114401a8a1e808b581492d40358372024c04b809b000a0c3c13795c3074e0c8c4ba85648063026c15d82890a8a02c41e44005816a029c0268045000a06bc12281b3022d001602680050a5a0114018828f081100c6026852d00a1001605a80a7009a14b42a28187028a146c2a6815b006203443ac818f000a355c98082710dae00d429881bb04c649a44e186628063011405380312d020912018c04d0a8a14b40a283930aee02d403180310f32056c01980bf014e057c202803703765ee407b815c82bf01342a2852d028a0e4c2bb80b500c600c43cc815b006602fc053804508da52ac205803703764d4cbdc815c806310ac018415d82220ff407e843e82b7013429680b5014e01140d78043095e09120a2c04d0a8a14b40c380b1000a0f241f78340822f0994186410f86a20d0205ac3d7014e011412240a7816a111c026852d0a8a029c2cb8577085e54b4ab6846d022e161c1a08e450811029e168804d014e00d42a284472a5a1e6418380b50a5a05140da81b926464fbc0ad8345095a043c0608f0682b711640c3901920b63dd41e68fee828b01342a2852d008a0a3c086c79908120e4c019810d0267416c81c837d022104363cc8345011a044205ac2d1009a14b401a8758814f029c058c50f0ae5029e18380d31522013403bc52d0ac90136026852480c71004b9e404d809a0d8429781f90bf254eca928749141e28b4287842d0aca034c3cb809b09ea0c349f782d100c608ec19f4063849e018c7938f1d1e323c54be69498809b0134292856500ab143c2fc404d80aa01dc1498529048e013424583dd2a5a51ac496961a809b177c02696810b4213fc224858f02b601bc05396b104c5029e02a8077052614a412384a102861b3c0e2968728c501360ee805500ee0a4c2948247014e0f5ca9881b3295607140e1879701a64a6c201804d02ba086405a80f706120bb40e88e8b0659029e02a8077048e01142de96470bf212cc2ae4077814e01dc058818d0b7a0f7402291df07ea09045ed40b1808a09fc297406f81620b9c0374077814e01142d88055038a070c0868077010204cc0c281fd0892163cba2952d028610b40258e8b051a30bc60f8c471822543c61c4133888a0ea420094aa815b1b3cbc840558b7a02b4a9883d72d020154292848d0a5204cc0f7830b04fa00d43cb80d301ee0fd429785f92a7609043cd87e70cca0512099c3d703860e940e2953106120c1c20c81f109ae0d7c0e880d32e4e018c2c883451e5102b60229647048a0c2499740558a4a1cac9594045815a0114028c25701a1011624580ad0a8201141ee83e100aa369c23584690bbe177424e820b00a20e2cb5c830c80ab02b402283e107ba002c02a94af00a303142a085250bba034c279805080ab02b402283e1041501160568257008a02b42a08055038607140af953b0285011605681710ea61c0c2a08055038605ac0f28267018a135c0f881c50266011445f81d12e4e0d140318f2883a3421419f4171818a099c309830b0a8205c432885f882e303140698267015a150430a84e70a1248bc056861509e6150402a80c504ce577429785f92a761e6cae1866504fa00d40a2c22f03f626f40b880e32a0208e47a185891e6902b613680ad02d60742056c48b04da000c25183b7028a09b424d83b706c2000c0f185412bba170c0c383db015a034c16083072de608ec1988f3b1e6a3cf4377871907950f6e13683b706c222fc13681e30a82170c0c381d1227a069c1ed449b805209b21dbc1e3145613d430a436187c2028a136c49b07ba0f841b0940107ae099c2a085d70ae2194413683b71ce20d121dbc49b07c20f741b094010a82099c2b88799030e1494741905b20a63fbc155934509ba40e21b0c49b07ae0f841338541030e091c4c6849f06c215c4a6983b7200a3a0c81484b120b50ede24d83e107ba15c41338345093e0d8424d83d707c21504123898d07ba39c423494b10bbe0edca8d88d6893f150424f44bf8a82154c2fd84970271126ea9d849b0a82) (q (ReplayFast.packedGroup 6 0x1b6001801b006e004c013824d07a20f5200dc027052614a404682228007000c294801b09be019e28785668037000c00d85550cb214a428785228037006c03394bc80370934002801b00da4eda00dc003011e006c04285af0005023e001872d049a1d4c27584e10a521bf404940678006019c047872d130613ac2948092811f019c0018529011e13b4164809393ee1712047c0670036000c29480bb010b14ec0424067849a08d400d800309c2143c06580c90a72019c042c5b11ce1019e2a984b5138d013e28781f713065e5a023c4291ad9006e001824d0b5e137c29480150762145c32c85d52ee6156c02380ae802b0b0c160855a8007000c2878015273e154c29092b70b7900562978003849a000c95b805b0621000e027861f0006006c04291f5049a42046e98067062608ac69e82e3024a133422a91f103520054909401b80360216a66939f0109006e12680032102187c027801b004e0b4a00dc24d23e20fa2001c04f0c3e006c251824d000647d4738400380060292033c24d0621006e8fa824d25ce5334a56806700ee006c0c04077804e0662033c24d000a066468984ff000a073497391f505b652b410988fb098211da00dc2132112006c2e4838d05563b0a014c0a5014200a2027c24d263a143c027939f0aa6148c9098009273e154c126823523ea01dc2ca82a11ba6516c03385a480ef023c9cf404f849a08d48fa850f00ee14f40278e25073e422404794cd295a0d9400d82ab0452094c1018e96811f47d412682351c4a0e7c28785530a41013e03b8531049a1654387804f2802087c0668a1303ee1cdc047855307e21abc993408f849a033429e82350a1e344ca568365010a001427f822d039a023c1c48edb1cd20e5c0fa4085849a01e6b68831080ef093403b80790e1e51649fd80cd0b8101e68fa824d046a39c203bc24d046a47d46e582d680eb1a440728ca1108e225c32494fc80d70d141858c9c80c700140b483f503f201340318e87011602241208c31183a32f4615406382d2029451a82412dc223847bc404d8096018c0028169009a01ac1438525051630bc0448e7a80d7012c03580d318fa0304781406b917e018a026cd9900c614bc026830b060e01ac3d7802b0096410a035c04b208101366cc879701a631f406091ce8097366c031800502d201340448c2f0616012a026c42900c600140b483f5009a14840258535085a0c1c6c5952502420ecca5c80fb028e121c2d0829d090501366cd804d02d2018c2ff8429009610b4a92830b07660334617894d1b15018e6cc82f71a95012e069913d1b321e5c78487ab1e16129402582092b865b0a025c56501a644f46cc87971e121ebc78384fd0a561484b58830f1b3200140b4853501a6018c025913d1e09018e3cb8d8d03e6017c784404b81a614d43278797026e1814243913d1e121ebc78384e709e60c5477f922f0b123c3201bc1a70021009e0258037004e14b4031804b009a00dc29680270a8a150403b806b0a9a14541c992670a620cd4304406baf721022031d7b906810136026852d0aca018c01b806b074a1632035c54500f2013401380370a5a018c03a8531017e153428d854105520614ba081150cc5018e2a2852d00f2516403580050a82060403180370362009c1468e8b020240f414b8c3280f301ac03180270a5a1022035c04d0a9a14b419d404d816214b401a8063006e06c40d580270a5a151413c817b053e0132031c0370a5a5ee2029c6090c160a52028c401080e0b52026c19b0f32124c0ac4037806e012e2968034806f14b42a0828f0096009c2968545000a1024a2c8393006601341ca8051026604449b188171c263fb401b808d1ee206ec080833d07be3452028c70b0fde47341ae404d80a23a1a025c52d021e009e0d78010804712fc09a85530271006e84484bd0b923b8c85e8251211d001e008804d049a001c29683970eb2023473f4007800a01341268011038606f40038357289251cca00944700960f8c12386cb003647742c88bda8037140c0a1801b0afa009a003c0070046180432885d6804701340038615049a0044011923b1ce1008e0268007049a47c44c64007802201340028181000e39c42d88fa30306097c72f8e790b8e39f2003c011009a09343ac800709ce16c41934007809a09343ac8005030200440de811903860ecc7d180232e2e4cbc998837107a61c0437e80790a0e1824294805300fe1644100899112c2001c0314053810a06da028d05f06fa40f2026c01100a2024c2a085450a5a01340dd806b00a616141ca828f0955014e2a2879900a641aa026c5410099024e0288011038606f42b48119076600140428c2717ae354c6b683d9090a5324b12408588ca23ac443808501be5cdc6044085ae6e36b2035c3b3000a0f7c5c68c2701be30ca029c0051322258420d80da80a30044029883b00c615042a2852d051e00d42048341072a01446d6406387ea14842b4850f0522106c21e838080a70fd40088005184e2f5c6a98051038614842b483d907be14d42878621090a252403f4051800a15042a2852d051e060401a8297081240bc1c98474809b14b470f8e87209600dc81684ab071e5b3c82f404580763012018c0c32e525a3a009c2850145004600980110a562142008c045009a01f40188013012a072404d80990a5213a428080f5003a) (ReplayFast.packedGroup 6 0x55a022c0931a8500ee0228d6d00763022022c51d008a274c0b18d68808b1474022809d0c3101e628e861b00f202ec352847919b902ee1fa851d0c36372466f80c301d61f2c6048d6d08965a1478840798a3a186c05d8dc90ef232741838d6d007616d403c8c088177030c28e861b02c653bc4d18887193623ac05d83071ad102eeaf78305188502ce5358cbe812b089404a82d281530fd429a82410aca15ca015c3f506b2168427f81c7109a001421588c32d625494054830d251e00acb0a40b1816602c205ac3f50a1e17442d980b50a7a14c41bb40b5816a02cc0bb82b8816b02ec058c0b107ea02d412340bb806a0832059c3f525ce02cc00440b58952115418740b38a160c3a058c221061d02bec0295ec80b70fd422a85d100b61614294805508be4adc078407787ea16f440491f1088a143c2fc85730a5201dc25b845f117600242028054815716f4002850f038e16841e385730102179c093852900aa088400440a785720d22052c43b074102162ba808481470e8c5b640a18836092204fc54b0235003e002800e813714541c14011802206f204cc0270389025e28a981a810f145456c406b804e16fa02fcf7506960d0a016c05f065200b40438799000a04fc7ba836b018600c477780d306520a94035405f805a36da018c089006100b61948799000a04fc04b811f0132017c0169697009a030c3ba8ef3061630dcb7f8e5c805b0ca40168362813319e4a65888f133e222c48b8423103a01340a88d9c812f1f6409183290f320014067409589ce187a049c43919cd023e0908db6810b14ac0e580b2802b14a400a407981ae16e2036cc391a0e038464540698ad618142c94067883601b202ac5310a3615340138acf0462198a027c005039901261fa8a1e808714ac0e3870b0fc20e72020c0432eb900962b58673097604843608d6c80170a3c005401b804e15a2006c6c507d9002e00480270c6e16a40058181001a04ac00d8709069a052c01280bd029d00967d893631f69006e0138637030215340958709069a052c00d80330a7a1c1c8c187910a1a5e0c2e7401bab4202f47d9400d804e03ba005d04b004e18dc004854d1c3e2b3c2b2400987aa087401380770c6e002420492fb04f6002c10e840925f60d1c03b8027039a0c242a6837903160da40249423017a113cbb1400b804e2fe42d69723027500260788409043a1534013863725f6006c04f800b001a002401f8025009205f422793df106900961a381e90596113c92081788037087497d83470302009c31b80bd06d2006c0b4807b0e120c3c92082af02f1006e013814b03160d341bc924102762fe200ac015004e019a00ac01b049a000c056831106260bac1728015008210c4b26875715660092020c24d0109009612692931baa08f41f440158d9e143c00a93fb1b960afca0085510cc2593200dc24d000602b436783131ce24fec00d804f0029006e1268313000602b41888e71057e1b3c9fd82990a1e006c24894011c660c843af86610f622a0c46b819705e23c5a00dc0151ce1000e02a8069000601e400d82790a52102200dc079049a0334034801b004a14fc29e859500820c4c12695e9086202161f592aa8083093406680250a7a15dc776801b0a520cbc03b85950a9a14c4287804106da103c33185db0b790106012853d0aee14a412680cd00f201a4001810c804b01e40348041011e0094738824d27fa500415b83cf04b10096020808f088a006c042853b039a123c0348079000628dc12680cd01260bb4172823f047a0bbc13b85170ed6389c2b7854906e604fc0128323157a11ac05540938082006c042853b039a143c04980f70a56148a049c06909fe0224241408f8082021429d85610b790106020808580f201a4001834080f309343ac8529016101661708b7c8083093400d805907d20fac18e852906220c4c226804111c601a428786610eae1db46e785510582376a02cc0690a52093403c83110626010402c808f1ba60212047c50f1c92159a042c24d1d160bfca00405980f209341888313008201a4294801504b50106226852900d2000c17782ed047e08f4509829b130607dc02c848f019618740208205004901e6126831100f201a417982ef07ea15b203cc24d0036065c2948003218a093400d819700d201e40448085049a006c0cb852921a5021600d824d0622065c034852916da11fc17682f10566096c1fa88c480f314a4756406d885235aa034c01b049a00f405840418cc237442fa403d8a52029200dc003004e006c01e85290082141430e801505050106013803d0a52006c1268041009f372c2e0404180360934bc9403d803600f42459458807b000c00d8027049a1d641238041002600dcb4f401b809e006c126803d00d213ec3ac4069804e0014189806905920a042fb40698a1e009c1dc404f800601a400d8027009e09344f880270c3a1c04126932f000a01e2034d4350035013e00d803d849a14a43ac401b804e000c00d803d052614fc123403d8036009c002850f049a00f40098037002201a422d852903921564bba831106260b144ba8113241608ea00dc0030036004c11d806d000614a40138505091e006c0e48095040e00140f1818100260934188831305ca0bac1768975009e3fa439c808f04ba0214156408f800a078c0c0802704c2021608982c70b81)))) (q (q (ReplayFast.packedGroup 6 0x3c000802300362c32011c0010026006c5b6401381ca1a4c20d9152801f004c0078019a75e026c03240138026003e1fa80050b4207f40078007004a00dc01180190a52157c3cc803d0072411a01ec11f1ed900660fe800f004a00dcab78017089200641c48da91b5a340c0d095f118660c2c642402387ea1fe409f803f0abe008a01bc4ff085601bcae94025801e07f42d08005004a00ac002813f002a047c7bc402587ea001c2af81c10047022c74340158f32001409f8d1519c600e433c805e801f16840028169001e55bc055401387ea000401d8d4b1aa600545ab80270ba60114c0384570e8a117c00980370302002414b83d11ed640cc806827b079a3f9a00ac3f5000200ec6a593af1ada005406285c50a52157c0c085ff0326356c0128a311eda120497b876d0656153a00ac0011ada115c1fa808b1aa607a40a380150ae2064c17c819e802b00640c04011800e061c0008011002a007c6d68c9d181207ac22080771a85007e1fa850f2be232145d280e50b7a21342b985f91c3e3d1c398852906de20c4068805505f900566b695f118d900460038001002235b46a98bd708ce00541828c27000627cc04688692cde221c4ca84852e6e45d440281930f9a4f5a00acd5317ae1a4c65a89ab0a520dea008c30701ee23ec7a3400787ea000401d8d4b1b02001c5f380e5109a570c7a34007800200ec6a58d990632001c015830b00c5001e1fa842d09fe0c2c183817f00c500061fa84590076106c03c8007000236646d480111a82113cb40956f05b22df40c081470d1e005480195ef19ba310c00c85c50abe17fc6da84b902ea29bc688401980e60a5c81e401587ea2df447588ed110e020cb9b95f30db2046402c8c9b1a220c042af82df0345004601d80011b32001c9d780d700f2106c21c801116fa118c477804510da01f4081401187ea10e422c83bd2266386447588ed1b6a020c1a9855f029a0602000c01908b2001c9d780d7038e01e420d803b0cf2227c05c80b7002a0044552913d02d234a497b8457300e10e40a3818108c61f4c6b388eb11de1db43b787cd110e21b4b9b8103023201f40008099004657b467c8853003e0e1a011cd2908b230bc1f1826b2c2a460465f4011802a01e4003803d2e6e0464008813c802b0fd403c8459000e4ebc06b889f0032106c01d8187004600f4b9b95d5002a23bc436810313e6022c0c48195018a14a42af8fad03022ffc2388c3903c20c14b1d40238cf234bc44f80b7227a34a467c8439077a44cc3e98d67188223ac3b687cd0112221c0578c2e8033001c0e3807908b200ecb4086792be2006408c97370606221c447803d197e23ac4cf848902d20c1418b84648033001cb40841b275e035c03c80230032040c434886d110e23bc00a973680475a0409e401980f219e401d8089011634bc00c831919f20c04617401987ea01e433c8d2f2be200f42af95d500d9005608c95f1038e400c2328463002a008c0ca8b3500322ca2011c3f5086e07a4af8801502da040c4348995252a45d43e683b30046023c7434023804605cc651408f989a315c06e82bc802b10e400a8c6080230fd400393af01ae106c01385d32d0200440b28d1303c2011422f807d0026105c08182a310da16dcbc6403d80f2001c9d780d7113e02dcaf8841b1116221c447886d11d6267c081900308ca118ca14807d0eda011421c8437007a023c5948c61011603b4248855a811f008c00a403d9ec62cd41e285290115008e0e3801985fe0c1429b401588b2065c18285b6800f01e420d8459007600646c08da917e2131c33c843d30621f4c47488eb0eda453444394d1002a090c0ec8181028e0d4c0038d9d1b0e2db200ac0b717e236a451983051866000c0568015072e417a00ac3f50b8a156c27c801480330fd403c841b08b200ec047809d00462f9c47d86792be22e94049843909de0c145c68003011a1b3c3eb803d05de206c00c860d133d024e03c841b011e0274af88ba50cf2008c47d803b17ce118c6b388eb110e534407e803d87ea11641828b8d000602b40498cf5007a174c00381611cfe4d7c809403d87d2403c01e8e7481270fd436783050f9a0a643eb880505de4f5c192801912c2197c1e982b0811f581c602402387ea01e420d8459007602745f3889f2be202dc05c8ba5011e01f4000808d171a185c294808b161a009c00380950a7a00cc3b7802309de11441c8845f0931008e0a3867913ce116421c84631ace23ac3e688872e6e0464af68961177a008c42983870302007e3fe801e811b01f400a808c811f57c45d2845902063104434886d07664a54443899511de2ef4b9b917508c610c408c87cd087253fc2774079883636b403c9607181101e61fa841b00f2350c228803b1b361164b4092f72ade2e040a3818102aa023c03e82691b6e157c22f804101e1023e20d8dad00f2350cab7815508b20604b408b8104aa0fd422c841b00f2350cab78181275e035cb408b8125ee00ec6cd855f0a52023c6db8e7b1eda19cc25d8089027e48fc4cb8d2f03aa311c1088fe880f30fd46d6803b1b3610e423188e911d623bc8a6888710da5db460493af01ae040c03e804517025d24045855f1b6d01161fa8457004e174c3a2845f059900ee28e807902d2001430d803b2d02024c0228d6c8127147403c8169000a186c01d96810d4a) (q (ReplayFast.packedGroup 6 0x1a3c20d8039294a00bc3cf80a506b61e144a5807d07660dfc39184112d29001e47d85b50186001c5eb4029977a340c67485e119f1005e339801702e9008eac887fb0006354c5ab8d5b18da1a3c23e8673002f5a244cb40119a7a025c0088d4a802b150c2d740118eda007a001c02d002e0044002801516fa47c400180331809000e00a800123e23504297879b0b7a200c6e484291b5222d4bb6804d1126000c4438c432be60c2c64d401b8a4e013200ac02923e2006c00a8bf0803700a48f88005004600541528c09161a0f9c01b80c11116031400d4015800a02ac0158571002a05a2011c02923e200140118b81181200ce055802b0ae20052011d1f1006600a406b80e709fe008c5d84033885200040148527009a0314019808b020621a44438d87015615c45fb4033800a02ac5864029800a0004014803301ca1a4c02c8c9d165206b4293844100aa013202cc03300b207ac220811c80b303948c7403380b200a40028b6d190a36b466480330b7a47c43fd8d310cf20304b3081db0882052444283fb11a20e1418483bf1865016601481d7000a24e402d80c500b232148c78dac80b3110c0eb89390d26545c2698b28806732143bb8dac8053075c002800100b20b4449c80f70616017402d80c50eb200a401987af0282395202dc001009a03ac6d6877500b5017602c876d00b61e343c38a2280b70004379804c80b30c2c02e805900b60014001816901125d3c1838cc880bb1b3c36e8a2280b70c1c60d405980b6016400085bd23e2200c6a180030eea013202dc00100b216f48f888031a620eac001804c80b347c45424055818a134a01fc001094e354a01ec30519bd00460168001002e47c426d801100ce35a402a803d009a0d34a0f9807110e1c24475803e80ab00048f884db1ad210e46e480c500aa0d34c0380d52b22115c3848731077a2e8464d81ed012236d42a580a7010a180a02ac0010a1e47c426d81310bae2df2008c02d0002005c8f884db00b2143c062803500aa106c21c883b1b5a01741a6976d03d60394349974f112e453464e84d300fa023442c88e9002204040ef845d004e01fc1d98567041e016c01983050a7a26c4123405b804e00043d587af00b6064202ec02d0002005c8f884db087203140e398071702169c04884d905f6152c1b38531014d01560008059018a47c426d8d6d0cf201543b687ab0f5e1ddc40b8c6d04e60174c03959105ba200c045834b0006133c03f8c27016e10c4b1a405d9aa6000401a84db069a119c242976d0d265d3c44b84d310b21c240c8802700b70dd47ae95c3225101566a9800100b2031401a850f23e2015401381e3300e159c019834d0a7a12140f5824718da1e343c3878080ab35b433c8d530002016406291f109b60b740458055069a1a4c2b888a700e10156062803501aa5644401873100aa035c4cb8c6d130600cc17a8b4e80ab56440e380c50a1e4ee402a85ed0102159c76585330a62017202cc00123e2136c02680591ada1dd4214801f1aa50166000804d083656f42da84391076221c06b838111d6559c01f8b8080770004026804510761312016c51503f20604016803a808b354c6b48d4b0ef231b201fc41b084d00b60168d3d00ca0114016803f00ab253cac84045818a34f428a802d00d62d5c636808b084a0304113811902a6064a01fc5150ace00b4b7180c500d600fc01a809f07f256449dc839516e60f9409f8b3d02f2020409482b4807f34f4016841b2dc600fc060846f08e6027c21c84ca807f03140458105044e21b408c812111de054c2138d34805b00b46d48d69180a10f401e8d3d03d6326a01ecd691b525afc44988872b7a3662016c515005a00ee2b985f90a76159201cd13d006e1214a908d81190a354c6988ab72a6633241da85cb0866340a01bcbf117ce1de45d2402d9a7a03148f8802d011600dc5eb8ba514aa2f2cba188ef10da03040824037818a022c0c391f11a7a1214b378c851aa6028c6989743029204bc4768cc9010605bc0ce811f1a0500b669e91f1006e00e40168b6d1aa634c40bb8d9d196e0c3c443816f11d6077c6814039a3e234f45868bd7179605dc5fb8cb7061e221c0b788eb03be2ef201bcd3d006e00b40608ba4806f0304642402da3e212140628d3d01ca59bcb12807d112e453442c88e9003a009c5ab8b292ba2545c0bc816f1669007601a8d3d0a2a159c05a8395061e091c00e84a30839009621280c1046607aa00ac02d0029008e1838ba4803f507ca5b8150802719e44078121147a14440098068803721b426a4013890217d2008cb6d013a2e02007c3f503a5001e65a800701c6110c31e400790c632d2000c00f0002001c0098bd7000a2c340fc801080270004007801300360394349801f0ad23d1c07b85cb003a016c20a879b24da352a00fc1f90025006e009800103f2354a009c007001e004401d800100262d5c6a583f50a1e009c2904013800e003c0088005170205a403d801e800f00040078da91ad23014072800516fa004c003850f0b7a15cc2fc8e1f1e8e1fec29492b700aa059cbca808b03cd004e00081f91ad1000622c801b0002004cc1888e911d64534443964f2e9206042b88d9c8003006c00780010836008c44388eb08ca118c1e18437054e2ef2011c3f50ad2106c22c9749283e2fdc5f385710abe002e01a800a8037) (ReplayFast.packedGroup 5 0x3c1a6800b009a004445a8cad0f3601242424011800e106c023400b8a1e003c00185c30bf215cc294800a801f000c014868f0002001c2e181c701aa564422b87fb0e62005c6b48dc900ce19e400e80570032003c00a801109b20d8c050817509b6051c18e93b911b6035c4cb8c9a801f000400380171b9200a4026800f0a26031c64d401d802e35a4000800708ae009c03593ad0a4a143c06b85b50095005e000800708ae035400185c3002e015c03593ad0a1e003cbb0401781aa56443988457038e00a40c380190056005400b8273003a009200bc0070002061c01480190056005426c95910ff6000c34785790046005c41d8c9c8057001c007803a8053001c01f8da8804b000400380030b86015c03f842109b220640068889110e26443ec808311d628e40d2843b007a040200ec0030b86167200cc0030b86055401a800900820952008c0070002019c6d480030b86143c03580572b22055406a800d09b2005401a82970012022c02180411d99003e000800701aa1e6c22b8003009a003c6d480670d1e5a9c936400f8002001c02682732b22000c2e1803f001e58acbc18ac900fe042c21080e70166007a007c003000e000413980d52b221cc422b81c70b86003c26d880d2c8e1f24566841300fe1054003803f0002013406195910ff6007c3ba83551ad9003e0008007009a09ccb408ac9060a05a403f8101023e00c2003c01900221744028800f1a7a025c21a89b517ce1db4003400f803200445eb8c05004a145400185c3174a00dc00e800f179608dc58680270ace02d41ca80b0803b14542948572801f16345578609101211442e880030b8600d4308800900a6125c0074011804a145400185c30022354c07c81cf1a622db4024821b08a21634013879b190a20142b382171992092c043801d0b5e0abc30883950011007600880251aa6000c6d480f91a6216344028049043632143cd82171992092c0438515039e2db401385671b0215940798ae501b230cc0ff834e80230094210801d1a7a025c008876d2d7e0eac8a688e90436077c694401d81ca00740018691227a011421e94a8803b00746b4881f19350076072801d18da545c0f58997196a121433982af1ab500760728025000610f4b5f81cf03d659bc44b8b2900fa216401385af003900960148d3d003200945de8ba5248210cc5fb85cb0ce623ec4cb4025805234f40018691004a32146819241086636742e5867308f63322012c0291a7a009462b84330b960c3a012c02503d61db421e860b19d100a600c80290c161db421992410032000c03082a70fc6172c2d1843711f6001c6c08d4b1b322f9c6c58cbf1a52))) (q (ReplayFast.packedGroup 3 0x4600080070a5e1e6c2de87fb009a000c007868f0b86013c27f85a10152035c0a394db123e24844438857231a53bc6db400f8016001c0008bf11b5a13fc06b801b00ee02aa005c0030b86001c02780010d22052c0058da91b5a10a42de852f0ff605d46ce800f110a222c8a688bd2b5e286426183f7199220141258011009a549c1838c848023001c2de80030b86005424a8035299a0022007c0030b86001c027842902961a442de87fb02ea3674a7795f31b02321400a8307011645fc664400b8006170c003804f0d2200040728ca1112e2164005831b29b601342d785ff0b7a1fec03a400b8c1e001e00080070052) (q (ReplayFast.packedGroup 2 0xe2414b94cd00121204010890b23a224c407440018016001460484290006170c003804f0b7a1fec297844b0002003c34780150a522fdcaea800d02ea22144448961028e11dc49583cf2e5e380400940058006170c003804f0002143c00780050ae614a400c400180220004026800f0016302410a8429003d) (ReplayFast.packedGroup 0 0x381f90006170c003804f001e1a3c2de852f0ff61e6c00080350116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37502 : (runProg 6 (evenMask 217) (s37502,get4 s37502 0) p37502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h14 h16 h40 h60 h72 h80 h88 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3023 u60 60),(R (R Z7418 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z894,Z4296,Z894,Z894⟩,⟨(R u93 Z1485 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R (R Z6234 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨(R u8 Z147 8),Z3433,Z7516,(R u8 Z147 8)⟩,⟨Z1030,(R Z4558 u103 103),Z1030,Z1030⟩,⟨Z1712,(R Z5483 u103 103),Z1712,Z1712⟩,⟨(R u109 Z2360 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3641,(R Z7770 u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1193,Z4922,Z1193,Z1193⟩,⟨Z1863,(R (R Z5628 u103 103) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z562,Z3843,Z562,Z562⟩,⟨Z1381,(R (R Z5054 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2133,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨Z2759,Z7209,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3205 u125 125) u128 128),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4357 u60 60) u124 124),Z933,Z933⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5354,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2272,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2272,Z2272⟩⟩,⟨⟨(R Z190 u72 72),Z3491,(R Z7589 u40 40),(R Z190 u72 72)⟩,⟨(R u93 Z1083 93),(R Z4607 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨Z2435,Z6812,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z472 14),Z3683,(R (R Z7811 u40 40) u128 128),(R u14 Z472 14)⟩,⟨(R u93 Z1287 93),Z4959,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1941,(R Z5672 u103 103),Z1941,Z1941⟩,⟨(R u49 Z2588 49),(R (R Z7015 u40 40) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3881,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨Z2171,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2171,Z2171⟩,⟨(R Z2809 u63 63),Z7278,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z64 65)⟩,⟨Z981,Z4426,Z981,Z981⟩,⟨(R u29 Z1565 29),Z5410,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2300 45),Z6546,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3536,Z7688,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u88 Z1133 88),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z509,Z3730,Z509,Z509⟩,⟨Z1329,Z4992,Z1329,Z1329⟩,⟨Z1964,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1964,Z1964⟩,⟨(R Z2649 u60 60),(R (R Z7078 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z615,Z4115,Z615,Z615⟩,⟨Z1424,Z5249,Z1424,Z1424⟩,⟨Z2188,(R (R Z5860 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z7326,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R Z7481 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1009,(R (R Z4503 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1629 u16 16),(R (R Z5451 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2326 109),Z6765,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z307 8),Z3591,Z7735,(R u8 Z307 8)⟩,⟨(R Z1172 u24 24),(R Z4693 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6869,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z543,Z3765,Z543,Z543⟩,⟨Z1352,Z5024,Z1352,Z1352⟩,⟨(R Z2002 u40 40),(R (R Z5740 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z767,Z4236,Z767,Z767⟩,⟨Z1456,Z5279,Z1456,Z1456⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨Z2978,(R (R Z7398 u16 16) u80 80),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3043 127),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z19 65)⟩,⟨Z906,Z4326,Z906,Z906⟩,⟨(R u93 Z1490 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2249,(R (R Z6307 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u8 Z158 8),Z3454,Z7546,(R u8 Z158 8)⟩,⟨(R u88 Z1034 88),(R (R Z4578 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1736,(R Z5490 u120 120),Z1736,Z1736⟩,⟨(R u45 Z2383 45),Z6793,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3651,Z7776,(R u1 Z408 1)⟩,⟨(R u88 Z1232 88),Z4931,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1867,Z5636,Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,⟨Z1385,(R Z5200 u103 103),Z1385,Z1385⟩,⟨Z2150,(R Z5798 u120 120),Z2150,Z2150⟩,⟨Z2777,Z7241,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3209 u125 125),(R (R Z7450 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z953,Z4362,Z953,Z953⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5379 u60 60) u124 124),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2279,Z6366,Z2279,Z2279⟩⟩,⟨⟨Z194,Z3498,Z7598,Z194⟩,⟨Z1102,(R (R Z4611 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1783,Z5525,Z1783,Z1783⟩,⟨(R Z2458 u16 16),(R Z6817 u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u14 Z478 14),Z3708,Z7819,(R u14 Z478 14)⟩,⟨Z1307,(R (R Z4963 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z1946 u40 40),(R (R Z5677 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2602 113),Z7028,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨Z2176,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2176,Z2176⟩,⟨Z2841,(R (R Z7297 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z68 65)⟩,⟨Z986,Z4444,Z986,Z986⟩,⟨(R u93 Z1582 93),Z5424,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),Z6630,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z283,Z3543,Z7699,Z283⟩,⟨(R u88 Z1137 88),Z4651,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1826,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2505 49),Z6849,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z518,Z3737,Z518,Z518⟩,⟨Z1337,(R (R Z4999 u60 60) u124 124),Z1337,Z1337⟩,⟨Z1969,(R Z5721 u120 120),Z1969,Z1969⟩,⟨(R Z2653 u60 60),Z7082,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4206,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1437 u60 60),(R Z5254 u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2199,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7351,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R (R Z7486 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1018,Z4520,Z1018,Z1018⟩,⟨(R u88 Z1637 88),Z5459,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2331 45),Z6772,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z316,Z3614,(R Z7740 u128 128),Z316⟩,⟨(R u88 Z1178 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1851,(R (R Z5605 u60 60) u124 124),Z1851,Z1851⟩,⟨Z2522,(R Z6883 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z547,Z3793,Z547,Z547⟩,⟨Z1356,(R Z5030 u103 103),Z1356,Z1356⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2720 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4242 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1464 u124 124),Z5283,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨Z2990,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7437 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z923,Z4336,Z923,Z923⟩,⟨(R u93 Z1496 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,(R (R Z6322 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z165,Z3460,Z7578,Z165⟩,⟨(R u29 Z1044 29),(R Z4591 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,(R Z5495 u120 120),Z1751,Z1751⟩,⟨(R u45 Z2395 45),Z6800,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3671,Z7785,(R u65 Z441 65)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z4940,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1871,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1871,Z1871⟩,⟨Z2574,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨Z2157,(R (R Z5804 u60 60) u124 124),Z2157,Z2157⟩,⟨(R Z2781 u120 120),Z7248,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7454 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z959,Z4396,Z959,Z959⟩,⟨(R u93 Z1531 93),Z5388,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2289 u124 124),Z6410,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R Z7607 u40 40),(R u65 Z232 65)⟩,⟨(R Z1118 u24 24),(R Z4624 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨Z2466,Z6833,Z2466,Z2466⟩⟩,⟨⟨Z495,Z3716,Z7834,Z495⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨Z1951,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2612 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z601,(R Z4092 u103 103),Z601,Z601⟩,⟨Z1412,(R (R Z5232 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2180,(R (R Z5844 u60 60) u124 124),Z2180,Z2180⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R Z7301 u16 16) u80 80),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R (R Z7470 u16 16) u80 80),Z87⟩,⟨Z992,(R (R Z4459 u60 60) u124 124),Z992,Z992⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5434,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2314 109),Z6734,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3572,(R Z7707 u40 40),(R Z296 u72 72)⟩,⟨Z1148,(R (R Z4663 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1833,Z5570,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6856 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z525,Z3756,Z525,Z525⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨Z1974,(R (R Z5728 u103 103) u120 120),Z1974,Z1974⟩,⟨(R (R Z2675 u120 120) u124 124),Z7104,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4218,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1441,Z5261,Z1441,Z1441⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨Z2953,Z7364,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,Z7491,(R u65 Z126 65)⟩,⟨(R u88 Z1022 88),(R Z4539 u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2335 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3618,(R Z7745 u40 40),(R Z347 u72 72)⟩,⟨(R u88 Z1182 88),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1855,Z5618,Z1855,Z1855⟩,⟨(R u49 Z2526 49),Z6907,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z554,Z3800,Z554,Z554⟩,⟨Z1360,Z5036,Z1360,Z1360⟩,⟨(R u45 Z2095 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2744,(R (R Z7196 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1470 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R (R Z7409 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3180,(R (R Z7441 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z929,Z4352,Z929,Z929⟩,⟨(R u29 Z1502 29),Z5335,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2267 u60 60),(R (R Z6338 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z182,Z3465,Z7583,Z182⟩,⟨(R u93 Z1070 93),Z4599,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5501,Z1759,Z1759⟩,⟨(R u109 Z2412 109),Z6807,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z459,Z3677,(R (R Z7802 u40 40) u128 128),Z459⟩,⟨(R u29 Z1261 29),Z4953,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z1906 109),(R Z5655 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6996,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z581,Z3876,Z581,Z581⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2164,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2164,Z2164⟩,⟨(R Z2786 u120 120),Z7261,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3278,(R (R Z7458 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z969,(R (R Z4410 u60 60) u124 124),Z969,Z969⟩,⟨(R u29 Z1554 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z6426,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3527,Z7613,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u88 Z1124 88),(R (R Z4634 u103 103) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1813 u103 103),(R (R Z5548 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6839,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z505,Z3724,Z505,Z505⟩,⟨Z1323,Z4982,Z1323,Z1323⟩,⟨Z1957,(R (R Z5695 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2616 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z611,(R (R Z4110 u60 60) u124 124),Z611,Z611⟩,⟨Z1416,Z5242,Z1416,Z1416⟩,⟨Z2184,(R Z5853 u120 120),Z2184,Z2184⟩,⟨(R u49 Z2895 49),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R (R Z7474 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z999,Z4488,Z999,Z999⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u109 Z2319 109),(R Z6756 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3581,Z7718,(R u8 Z302 8)⟩,⟨Z1167,(R (R Z4682 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z1840 u40 40),(R (R Z5578 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2513 113),(R (R Z6862 u40 40) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z536,Z3761,Z536,Z536⟩,⟨Z1348,Z5010,Z1348,Z1348⟩,⟨(R Z1998 u40 40),(R Z5734 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7148 u40 40),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4223 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨Z2965,Z7378,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3422,Z7496,(R u65 Z130 65)⟩,⟨(R u88 Z1026 88),(R (R Z4543 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3633,(R Z7753 u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨Z1187,(R (R Z4722 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1859,(R (R Z5622 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z558,Z3827,Z558,Z558⟩,⟨Z1369,Z5045,Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2750,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4260,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1476 29),Z5298,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,(R (R Z6174 u16 16) u80 80),Z2239,Z2239⟩,⟨(R Z2998 u124 124),(R (R Z7414 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3037 127),(R (R Z7419 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z900,(R (R Z4302 u60 60) u124 124),Z900,Z900⟩,⟨(R u93 Z1486 93),Z5305,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,(R (R Z6294 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨(R u8 Z148 8),Z3434,Z7517,(R u8 Z148 8)⟩,⟨Z1031,(R Z4560 u103 103),Z1031,Z1031⟩,⟨Z1729,(R (R Z5484 u103 103) u120 120),Z1729,Z1729⟩,⟨(R u109 Z2361 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3642,(R Z7771 u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1200,Z4923,Z1200,Z1200⟩,⟨Z1864,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z563,Z3847,Z563,Z563⟩,⟨Z1382,Z5193,Z1382,Z1382⟩,⟨Z2136,(R Z5794 u103 103),Z2136,Z2136⟩,⟨Z2768,Z7218,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u125 125) u128 128),(R (R Z7446 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4358 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1507 29),(R Z5355 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2273,Z6350,Z2273,Z2273⟩⟩,⟨⟨Z191,Z3493,Z7594,Z191⟩,⟨Z1091,(R Z4608 u120 120),Z1091,Z1091⟩,⟨Z1765,(R (R Z5518 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2441,Z6813,Z2441,Z2441⟩⟩,⟨⟨Z475,Z3684,(R (R Z7814 u40 40) u128 128),Z475⟩,⟨(R u93 Z1292 93),Z4960,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1942,Z5673,Z1942,Z1942⟩,⟨(R u49 Z2589 49),Z7017,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3946,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1404,(R Z5218 u120 120),Z1404,Z1404⟩,⟨Z2173,(R (R Z5828 u103 103) u120 120),Z2173,Z2173⟩,⟨(R u127 Z2828 127),(R (R Z7293 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z65 65)⟩,⟨Z983,Z4428,Z983,Z983⟩,⟨(R u29 Z1567 29),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2302 45),Z6574,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3538,(R Z7689 u40 40),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u88 Z1134 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1820,(R Z5560 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z6846,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3732,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1330,(R Z4994 u103 103),Z1330,Z1330⟩,⟨Z1966,(R (R Z5705 u60 60) u124 124),Z1966,Z1966⟩,⟨(R Z2650 u60 60),(R (R Z7079 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4190,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1425,(R Z5250 u103 103),Z1425,Z1425⟩,⟨Z2189,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7344,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z103 1)⟩,⟨(R Z1015 u24 24),Z4506,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5455,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6766,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z308 8),Z3595,Z7736,(R u8 Z308 8)⟩,⟨(R Z1173 u24 24),(R Z4695 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1848,(R (R Z5595 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z6872,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z544,Z3767,Z544,Z544⟩,⟨Z1353,(R Z5025 u120 120),Z1353,Z1353⟩,⟨Z2067,(R Z5743 u120 120),Z2067,Z2067⟩,⟨(R u113 Z2713 113),(R Z7169 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z768,(R Z4238 u120 120),Z768,Z768⟩,⟨(R Z1461 u124 124),Z5280,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨Z2979,(R (R Z7400 u16 16) u80 80),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3044 127),(R (R Z7434 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z907,Z4327,Z907,Z907⟩,⟨(R u93 Z1491 93),Z5318,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,(R (R Z6310 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨(R u8 Z159 8),Z3455,Z7547,(R u8 Z159 8)⟩,⟨Z1035,(R (R Z4579 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1737,(R (R Z5491 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u45 Z2384 45),Z6795,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z429 u13 13),Z3652,Z7777,(R Z429 u13 13)⟩,⟨(R u88 Z1238 88),(R Z4933 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1868,(R (R Z5640 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2556 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z568,Z3855,Z568,Z568⟩,⟨Z1388,(R Z5204 u120 120),Z1388,Z1388⟩,⟨Z2151,(R (R Z5799 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2778,Z7242,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3254 127),(R (R Z7451 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z954,Z4364,Z954,Z954⟩,⟨(R u93 Z1527 93),Z5383,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2281,Z6374,Z2281,Z2281⟩⟩,⟨⟨(R u1 Z195 1),Z3500,Z7599,(R u1 Z195 1)⟩,⟨Z1114,(R (R Z4612 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1784,Z5526,Z1784,Z1784⟩,⟨(R (R Z2459 u16 16) u40 40),Z6829,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z483,Z3710,Z7821,Z483⟩,⟨Z1309,Z4964,Z1309,Z1309⟩,⟨(R Z1947 u40 40),Z5678,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2603 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z595,Z4080,Z595,Z595⟩,⟨Z1409,Z5229,Z1409,Z1409⟩,⟨Z2177,(R (R Z5833 u103 103) u120 120),Z2177,Z2177⟩,⟨Z2842,(R (R Z7298 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),(R u65 Z69 65)⟩,⟨Z988,Z4447,Z988,Z988⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5425,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2307 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z292,Z3559,Z7703,Z292⟩,⟨Z1139,Z4656,Z1139,Z1139⟩,⟨Z1827,(R Z5564 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z519,Z3738,Z519,Z519⟩,⟨Z1341,Z5000,Z1341,Z1341⟩,⟨Z1971,(R (R Z5722 u60 60) u124 124),Z1971,Z1971⟩,⟨(R Z2654 u60 60),Z7089,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4210,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1438 u60 60),(R (R Z5255 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨(R Z2942 u125 125),(R Z7352 u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z117 65)⟩,⟨Z1019,(R Z4522 u103 103),Z1019,Z1019⟩,⟨(R u88 Z1643 88),(R Z5460 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2332 45),Z6773,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z320,Z3615,(R Z7741 u40 40),Z320⟩,⟨(R u88 Z1179 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,Z5611,Z1852,Z1852⟩,⟨(R u49 Z2523 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z548,Z3794,Z548,Z548⟩,⟨Z1357,(R (R Z5032 u103 103) u120 120),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R Z5748 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2731 u125 125),(R (R Z7193 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4243 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1465 u124 124),(R Z5286 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2230,(R Z6070 u40 40),Z2230,Z2230⟩,⟨Z2991,(R (R Z7404 u16 16) u80 80),Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7438 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z924,(R Z4338 u103 103),Z924,Z924⟩,⟨(R (R u93 Z1499 93) u125 125),Z5325,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2260,(R (R Z6326 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z175,Z3462,(R Z7580 u40 40),Z175⟩,⟨(R u29 Z1056 29),(R Z4592 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1753,(R (R Z5496 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u45 Z2397 45),Z6801,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3672,(R Z7786 u128 128),(R u65 Z446 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z4942,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u45 Z1873 45),(R Z5648 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,Z6961,Z2575,Z2575⟩⟩,⟨⟨Z575,Z3868,Z575,Z575⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨Z2158,(R Z5807 u120 120),Z2158,Z2158⟩,⟨(R Z2782 u120 120),(R Z7257 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7455 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z960,Z4402,Z960,Z960⟩,⟨(R u93 Z1533 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2290,Z6414,Z2290,Z2290⟩⟩,⟨⟨(R u65 Z233 65),Z3510,(R Z7609 u40 40),(R u65 Z233 65)⟩,⟨(R Z1119 u24 24),(R Z4627 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1791,(R Z5534 u103 103),Z1791,Z1791⟩,⟨Z2472,Z6834,Z2472,Z2472⟩⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,⟨Z1318,(R Z4975 u120 120),Z1318,Z1318⟩,⟨Z1953,(R Z5685 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2613 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,⟨Z1413,Z5233,Z1413,Z1413⟩,⟨Z2181,Z5845,Z2181,Z2181⟩,⟨(R (R Z2864 u24 24) u40 40),(R (R Z7302 u16 16) u80 80),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R (R Z7471 u16 16) u80 80),Z88⟩,⟨Z993,(R (R Z4460 u60 60) u124 124),Z993,Z993⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2315 109),Z6735,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3574,(R Z7708 u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨Z1160,(R (R Z4664 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1834,(R Z5573 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2510 113),(R Z6857 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z530,Z3758,Z530,Z530⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨Z1975,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1975,Z1975⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7120 u40 40),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4219,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1442,Z5263,Z1442,Z1442⟩,⟨Z2213,Z5978,Z2213,Z2213⟩,⟨Z2956,(R Z7370 u40 40),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3401,Z7492,(R u65 Z127 65)⟩,⟨Z1023,(R Z4540 u120 120),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6780 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3619,(R (R Z7747 u40 40) u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1183 88),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1856,Z5619,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6914,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z555,Z3813,Z555,Z555⟩,⟨Z1362,(R (R Z5039 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2096 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2745,(R (R Z7197 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1472 29),(R Z5290 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,Z6126,Z2236,Z2236⟩,⟨(R Z2995 u124 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3181,(R (R Z7442 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z930,(R Z4354 u120 120),Z930,Z930⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5337 u60 60) u124 124),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2268 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z187,Z3467,Z7585,Z187⟩,⟨(R u93 Z1076 93),Z4602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1760,Z1760⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6808,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u14 Z465 14),Z3679,(R Z7803 u40 40),(R u14 Z465 14)⟩,⟨Z1278,Z4954,Z1278,Z1278⟩,⟨(R Z1920 u103 103),Z5658,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),Z7002,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z585,Z3877,Z585,Z585⟩,⟨Z1400,(R Z5214 u103 103),Z1400,Z1400⟩,⟨Z2165,(R (R Z5814 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2787,(R Z7266 u40 40),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3279,(R (R Z7459 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z971,(R (R Z4411 u60 60) u124 124),Z971,Z971⟩,⟨(R u29 Z1555 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z6510,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u8 Z251 8),Z3528,Z7618,(R u8 Z251 8)⟩,⟨(R u88 Z1125 88),(R (R Z4635 u103 103) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1814 u103 103),Z5553,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6840 u40 40),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z3725,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1325,Z4985,Z1325,Z1325⟩,⟨Z1961,(R Z5698 u120 120),Z1961,Z1961⟩,⟨(R u113 Z2617 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4111 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,(R Z5243 u120 120),Z1418,Z1418⟩,⟨Z2185,(R (R Z5854 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u49 Z2902 49),Z7307,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R (R Z7476 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1003,Z4496,Z1003,Z1003⟩,⟨Z1613,Z5445,Z1613,Z1613⟩,⟨(R u109 Z2321 109),Z6759,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3582,(R Z7722 u128 128),(R u8 Z303 8)⟩,⟨(R Z1169 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1844 u40 40),Z5579,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z539,Z3762,Z539,Z539⟩,⟨Z1349,(R (R Z5018 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z1999 u40 40),(R (R Z5735 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7151 u40 40) u128 128),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4227,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1450,Z5272,Z1450,Z1450⟩,⟨Z2218,(R Z5998 u40 40),Z2218,Z2218⟩,⟨(R Z2969 u60 60),(R Z7382 u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨Z139,Z3424,Z7498,Z139⟩,⟨(R u88 Z1027 88),(R (R Z4544 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2356 109),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3635,Z7754,(R Z352 u103 103)⟩,⟨Z1190,(R (R Z4723 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1860,Z5623,Z1860,Z1860⟩,⟨(R u49 Z2532 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,⟨Z1370,(R (R Z5048 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2121 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2753,Z7205,Z2753,Z2753⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5299 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z6178,Z2240,Z2240⟩,⟨Z2999,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3038 127),(R (R Z7420 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z901,(R (R Z4304 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1487 93),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2246,(R (R Z6298 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨(R u8 Z154 8),Z3451,Z7519,(R u8 Z154 8)⟩,⟨(R u88 Z1032 88),Z4567,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1733,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2363 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3644,(R Z7773 u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1228 88),Z4926,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1865,(R Z5630 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2553 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z564,Z3848,Z564,Z564⟩,⟨Z1383,Z5194,Z1383,Z1383⟩,⟨Z2144,Z5796,Z2144,Z2144⟩,⟨Z2769,Z7238,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3207 u125 125) u128 128),(R (R Z7447 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z936,(R (R Z4359 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5360 u60 60) u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2275,Z6358,Z2275,Z2275⟩⟩,⟨⟨(R Z192 u72 72),Z3495,Z7595,(R Z192 u72 72)⟩,⟨Z1095,(R (R Z4609 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1770,Z5523,Z1770,Z1770⟩,⟨(R Z2456 u40 40),Z6815,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u14 Z476 14),Z3688,(R (R Z7816 u40 40) u128 128),(R u14 Z476 14)⟩,⟨(R u93 Z1293 93),Z4961,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R u49 Z2590 49),(R Z7021 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4070,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1406,(R (R Z5219 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2174,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2174,Z2174⟩,⟨(R u127 Z2831 127),(R (R Z7294 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z66 65)⟩,⟨Z984,(R Z4439 u103 103),Z984,Z984⟩,⟨(R u93 Z1580 93),(R Z5413 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3540,(R Z7697 u40 40),(R u8 Z263 8)⟩,⟨(R u88 Z1135 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1821,(R Z5561 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2494 49),(R Z6847 u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3733,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1335,Z4995,Z1335,Z1335⟩,⟨Z1967,(R (R Z5714 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2651,(R (R Z7080 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z617 u80 80),Z4194,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨Z2197,(R Z5864 u120 120),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z7345 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R (R Z7484 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u88 Z1016 88),Z4518,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5457,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2329,Z6769,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z309 8),Z3596,Z7738,(R u8 Z309 8)⟩,⟨(R u88 Z1175 88),(R Z4696 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1849,Z5602,Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6873 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z545,Z3773,Z545,Z545⟩,⟨Z1354,(R (R Z5026 u60 60) u124 124),Z1354,Z1354⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5744 u60 60) u124 124),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2714 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4240 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5281 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2224,(R Z6026 u128 128),Z2224,Z2224⟩,⟨Z2982,(R (R Z7401 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3049 u124 124),(R (R Z7435 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z908,Z4328,Z908,Z908⟩,⟨(R u93 Z1493 93),Z5321,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,(R (R Z6314 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨(R u8 Z160 8),Z3456,Z7552,(R u8 Z160 8)⟩,⟨Z1039,(R (R Z4580 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨(R u45 Z2386 45),Z6796,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3656,Z7779,(R u65 Z434 65)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z4934 u60 60) u124 124),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1869,(R Z5643 u120 120),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z569,Z3857,Z569,Z569⟩,⟨Z1389,(R (R Z5205 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨Z2779,Z7245,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3255 127),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z38 1)⟩,⟨Z957,Z4370,Z957,Z957⟩,⟨(R u93 Z1528 93),Z5385,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2283,Z6378,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z221 65),Z3503,(R Z7605 u40 40),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z4615,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1787,Z5527,Z1787,Z1787⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z6831 u40 40),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z488,Z3712,(R Z7822 u128 128),Z488⟩,⟨Z1315,Z4968,Z1315,Z1315⟩,⟨(R Z1948 u40 40),(R Z5681 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,⟨Z1410,Z5230,Z1410,Z1410⟩,⟨Z2178,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2178,Z2178⟩,⟨Z2845,(R (R (R Z7299 u16 16) u40 40) u80 80),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,(R (R Z7468 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z989,Z4452,Z989,Z989⟩,⟨(R u93 Z1590 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6726,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3564,(R Z7705 u40 40),(R (R Z294 u72 72) u78 78)⟩,⟨Z1140,(R Z4660 u120 120),Z1140,Z1140⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z522,Z3739,Z522,Z522⟩,⟨Z1342,(R Z5004 u103 103),Z1342,Z1342⟩,⟨Z1972,(R Z5726 u103 103),Z1972,Z1972⟩,⟨Z2664,Z7101,Z2664,Z2664⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4211,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1439 u60 60),Z5258,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨Z2946,(R Z7354 u40 40),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z118 65)⟩,⟨(R u88 Z1020 88),(R Z4523 u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5461 u60 60) u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6774,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z340,Z3616,(R Z7742 u40 40),Z340⟩,⟨(R u88 Z1180 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,(R (R Z5614 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6887,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z550,Z3797,Z550,Z550⟩,⟨Z1358,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2089 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2734,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z776,(R (R Z4244 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1468 29),(R Z5287 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨Z2992,(R (R Z7405 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R (R Z7439 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z926,Z4344,Z926,Z926⟩,⟨Z1500,(R Z5332 u103 103),Z1500,Z1500⟩,⟨(R Z2265 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z176,Z3463,Z7581,Z176⟩,⟨(R u29 Z1057 29),Z4595,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,(R Z5499 u120 120),Z1755,Z1755⟩,⟨(R u109 Z2409 109),Z6803,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3674,(R Z7797 u40 40),(R u65 Z447 65)⟩,⟨Z1254,(R (R Z4949 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1894,(R (R Z5650 u60 60) u124 124),Z1894,Z1894⟩,⟨(R u49 Z2576 49),Z6966,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,⟨Z1394,Z5211,Z1394,Z1394⟩,⟨Z2159,(R (R Z5808 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2783 u120 120),Z7258,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7456 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z962,Z4404,Z962,Z962⟩,⟨(R u93 Z1535 93),(R Z5395 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2291 u124 124),(R Z6418 u40 40),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z244,Z3517,(R (R Z7611 u40 40) u128 128),Z244⟩,⟨(R Z1121 u24 24),(R Z4631 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1800,(R (R Z5539 u60 60) u124 124),Z1800,Z1800⟩,⟨(R Z2482 u128 128),Z6836,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨Z1321,(R (R Z4976 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1954,(R (R Z5690 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u113 Z2614 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z606,Z4099,Z606,Z606⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨Z2182,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2182,Z2182⟩,⟨(R (R Z2865 u24 24) u40 40),(R (R Z7304 u16 16) u80 80),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R (R Z7472 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z997,Z4463,Z997,Z997⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5439 u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2317 109),Z6742,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3575,(R (R Z7711 u40 40) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1165,Z4666,Z1165,Z1165⟩,⟨Z1838,(R (R Z5574 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2511 113),(R Z6858 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z531,Z3759,Z531,Z531⟩,⟨Z1346,(R Z5008 u120 120),Z1346,Z1346⟩,⟨Z1976,(R Z5730 u103 103),Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R Z7145 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4220,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1444,(R Z5264 u120 120),Z1444,Z1444⟩,⟨Z2214,Z5986,Z2214,Z2214⟩,⟨Z2963,(R Z7372 u40 40),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3410,Z7494,(R u65 Z128 65)⟩,⟨Z1024,(R (R Z4541 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2337 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3620,Z7748,(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1184 88),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1857,Z5620,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z556,Z3818,Z556,Z556⟩,⟨Z1365,(R Z5043 u120 120),Z1365,Z1365⟩,⟨(R u109 Z2110 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2748,(R (R Z7199 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5294 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,(R Z6138 u40 40),Z2237,Z2237⟩,⟨(R Z2996 u124 124),(R (R Z7412 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3182,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z29 65)⟩,⟨Z931,(R Z4355 u120 120),Z931,Z931⟩,⟨(R u29 Z1504 29),Z5343,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2269,(R (R Z6343 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨(R Z188 u72 72),Z3488,(R Z7587 u128 128),(R Z188 u72 72)⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R (R Z5506 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u109 Z2421 109),(R Z6810 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u14 Z466 14),Z3680,(R Z7805 u40 40),(R u14 Z466 14)⟩,⟨(R u93 Z1281 93),Z4957,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1924,(R (R Z5660 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z7004,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3878,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,Z5215,Z1401,Z1401⟩,⟨Z2166,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2166,Z2166⟩,⟨Z2793,(R Z7267 u40 40),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3280,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z62 65)⟩,⟨Z979,(R (R Z4412 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1556 29),(R Z5408 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z6534,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z257,Z3531,Z7621,Z257⟩,⟨Z1128,(R (R Z4636 u103 103) u120 120),Z1128,Z1128⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R (R Z2486 u80 80) u128 128),Z6841,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z3726,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(R (R Z4988 u60 60) u124 124),Z1327,Z1327⟩,⟨Z1962,(R (R Z5699 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2628,(R (R Z7076 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4112 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,(R (R Z5244 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2186,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2186,Z2186⟩,⟨(R u49 Z2913 49),Z7314,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R (R Z7477 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1004,(R Z4498 u120 120),Z1004,Z1004⟩,⟨(R (R Z1627 u16 16) u24 24),Z5448,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2322 109),Z6761,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z305 8),Z3585,(R Z7733 u40 40),(R u8 Z305 8)⟩,⟨(R Z1170 u24 24),(R (R Z4684 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1845,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z6864,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z541,Z3763,Z541,Z541⟩,⟨Z1350,(R Z5021 u103 103),Z1350,Z1350⟩,⟨(R Z2000 u40 40),Z5738,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u49 Z2682 49),Z7152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4231,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1451,(R (R Z5274 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z7383,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z141,Z3427,Z7512,Z141⟩,⟨(R u88 Z1028 88),Z4548,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3637,(R Z7758 u128 128),(R u8 Z354 8)⟩,⟨Z1191,(R (R Z4724 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1861,(R Z5626 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,⟨Z1377,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1377,Z1377⟩,⟨(R u109 Z2122 109),(R Z5789 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2754,Z7206,Z2754,Z2754⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4275,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5300 u60 60) u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z3019,(R (R Z7416 u16 16) u80 80),Z3019,Z3019⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3042 127),(R (R Z7421 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z905,Z4322,Z905,Z905⟩,⟨(R u93 Z1489 93),(R Z5308 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2247,(R (R Z6306 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z157,Z3452,Z7522,Z157⟩,⟨(R u88 Z1033 88),(R Z4576 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨Z2382,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2382,Z2382⟩⟩,⟨⟨Z406,Z3649,(R (R Z7775 u40 40) u128 128),Z406⟩,⟨(R u88 Z1229 88),(R Z4929 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1866,(R (R Z5635 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z3850,Z565,Z565⟩,⟨Z1384,Z5197,Z1384,Z1384⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨Z2770,Z7239,Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3208 u125 125) u128 128),(R (R Z7448 u16 16) u80 80),Z35⟩,⟨Z941,(R (R Z4360 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1509 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2277,Z6362,Z2277,Z2277⟩⟩,⟨⟨(R Z193 u72 72),Z3496,(R Z7597 u40 40),(R Z193 u72 72)⟩,⟨Z1101,(R (R Z4610 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1782,(R Z5524 u103 103),Z1782,Z1782⟩,⟨(R (R Z2457 u16 16) u40 40),Z6816,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u14 Z477 14),Z3707,Z7818,(R u14 Z477 14)⟩,⟨Z1304,(R Z4962 u120 120),Z1304,Z1304⟩,⟨(R Z1945 u40 40),Z5675,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2591 49),Z7022,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,⟨Z1407,Z5220,Z1407,Z1407⟩,⟨Z2175,(R Z5830 u103 103),Z2175,Z2175⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7296 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z67 65)⟩,⟨Z985,Z4442,Z985,Z985⟩,⟨(R u93 Z1581 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2304 45),(R Z6606 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3542,Z7698,(R u14 Z267 14)⟩,⟨(R u88 Z1136 88),(R Z4644 u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1822,(R (R Z5562 u103 103) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R Z6848 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,⟨Z1336,(R Z4998 u120 120),Z1336,Z1336⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨(R Z2652 u60 60),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4198,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1430,Z5253,Z1430,Z1430⟩,⟨Z2198,(R (R Z5866 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7346,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u65 Z115 65)⟩,⟨Z1017,Z4519,Z1017,Z1017⟩,⟨(R (R Z1632 u16 16) u24 24),Z5458,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2330 45),(R Z6771 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3613,Z7739,(R u8 Z310 8)⟩,⟨(R u88 Z1177 88),(R (R Z4697 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1850,Z5603,Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6875,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z546,Z3774,Z546,Z546⟩,⟨Z1355,Z5027,Z1355,Z1355⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5745,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2719 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4241 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5282 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2225,(R (R Z6042 u16 16) u80 80),Z2225,Z2225⟩,⟨Z2989,(R (R Z7402 u16 16) u80 80),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3115 29) 45),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z22 65)⟩,⟨Z920,Z4330,Z920,Z920⟩,⟨(R u93 Z1494 93),(R Z5323 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2255,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z161,Z3458,Z7555,Z161⟩,⟨Z1042,Z4584,Z1042,Z1042⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨(R u45 Z2393 45),Z6799,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,Z7782,(R u65 Z440 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4935,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1870,(R (R Z5644 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z3861,Z573,Z573⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨Z2156,(R Z5803 u120 120),Z2156,Z2156⟩,⟨Z2780,(R Z7247 u128 128),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z39 1)⟩,⟨Z958,Z4378,Z958,Z958⟩,⟨(R u93 Z1530 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2286,Z6406,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7606 u40 40),(R u65 Z227 65)⟩,⟨(R Z1117 u24 24),Z4616,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1788,(R (R Z5529 u60 60) u124 124),Z1788,Z1788⟩,⟨(R (R Z2461 u16 16) u40 40),Z6832,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z489,Z3715,Z7833,Z489⟩,⟨Z1316,(R Z4971 u103 103),Z1316,Z1316⟩,⟨(R Z1950 u40 40),(R Z5682 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2605 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z600,(R Z4091 u103 103),Z600,Z600⟩,⟨Z1411,(R Z5231 u120 120),Z1411,Z1411⟩,⟨Z2179,(R (R Z5840 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2851,(R (R Z7300 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R (R Z7469 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z991,(R (R Z4458 u60 60) u124 124),Z991,Z991⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3566,(R Z7706 u40 40),(R (R Z295 u72 72) u78 78)⟩,⟨Z1146,(R (R Z4662 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1832,(R (R Z5569 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2508 113),(R Z6855 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z524,Z3741,Z524,Z524⟩,⟨Z1343,Z5005,Z1343,Z1343⟩,⟨Z1973,(R Z5727 u103 103),Z1973,Z1973⟩,⟨Z2670,Z7102,Z2670,Z2670⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4216,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1440,(R Z5260 u103 103),Z1440,Z1440⟩,⟨Z2211,(R (R Z5970 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2952,Z7363,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,Z7490,(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z4528,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R u45 Z2334 45),Z6776,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z343,Z3617,(R Z7743 u40 40),Z343⟩,⟨(R u88 Z1181 88),Z4702,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,(R Z5617 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2525 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z551,Z3799,Z551,Z551⟩,⟨Z1359,(R Z5034 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2090 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2736,(R (R Z7195 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,(R (R Z6110 u16 16) u80 80),Z2232,Z2232⟩,⟨(R Z2993 u124 124),(R (R Z7408 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3169,(R (R Z7440 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z927,Z4350,Z927,Z927⟩,⟨(R u29 Z1501 29),Z5333,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2266 u60 60),(R (R Z6334 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z181,Z3464,Z7582,Z181⟩,⟨Z1065,Z4596,Z1065,Z1065⟩,⟨Z1756,(R (R Z5500 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6804,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z455,Z3675,(R Z7798 u40 40),Z455⟩,⟨(R u29 Z1255 29),Z4952,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),(R Z6984 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,⟨Z1395,Z5212,Z1395,Z1395⟩,⟨Z2161,Z5809,Z2161,Z2161⟩,⟨(R Z2784 u120 120),Z7260,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3263 u125 125) 127),(R (R Z7457 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z967,(R Z4406 u120 120),Z967,Z967⟩,⟨Z1553,(R Z5399 u120 120),Z1553,Z1553⟩,⟨(R Z2292 u124 124),Z6422,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z247,Z3524,Z7612,Z247⟩,⟨(R u88 Z1122 88),(R Z4632 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1812 u103 103),Z5546,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),(R Z6838 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨Z1956,(R Z5694 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2615 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z607,Z4104,Z607,Z607⟩,⟨Z1415,(R Z5239 u103 103),Z1415,Z1415⟩,⟨Z2183,(R (R Z5850 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2893,(R (R Z7305 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨Z998,Z4470,Z998,Z998⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5440 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2318 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z300,Z3577,Z7716,Z300⟩,⟨Z1166,Z4667,Z1166,Z1166⟩,⟨(R Z1839 u40 40),(R Z5577 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2512 113),(R Z6860 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z533,Z3760,Z533,Z533⟩,⟨Z1347,(R (R Z5009 u60 60) u124 124),Z1347,Z1347⟩,⟨Z1996,Z5732,Z1996,Z1996⟩,⟨(R Z2678 u124 124),(R Z7147 u40 40),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z724,(R Z4222 u103 103),Z724,Z724⟩,⟨Z1445,(R (R Z5265 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨Z2964,Z7377,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,Z7495,(R u65 Z129 65)⟩,⟨Z1025,(R (R Z4542 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3632,Z7749,(R (R Z350 u72 72) u103 103)⟩,⟨Z1186,(R Z4716 u120 120),Z1186,Z1186⟩,⟨Z1858,(R Z5621 u120 120),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6924 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,⟨Z1368,(R (R Z5044 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2115 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2749,(R (R Z7200 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4258,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨Z2997,(R (R Z7413 u16 16) u80 80),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3183,(R (R Z7444 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z932,(R Z4356 u120 120),Z932,Z932⟩,⟨(R u29 Z1505 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2270,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2270,Z2270⟩⟩,⟨⟨(R Z189 u72 72),Z3489,Z7588,(R Z189 u72 72)⟩,⟨(R u93 Z1082 93),(R Z4606 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6811,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u14 Z471 14),Z3682,(R Z7808 u40 40),(R u14 Z471 14)⟩,⟨(R u93 Z1286 93),(R Z4958 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1931,(R (R Z5669 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2587 49),(R Z7009 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3879,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1402,Z5216,Z1402,Z1402⟩,⟨Z2170,(R (R Z5824 u103 103) u120 120),Z2170,Z2170⟩,⟨Z2797,Z7273,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3284,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u65 Z63 65)⟩,⟨Z980,Z4422,Z980,Z980⟩,⟨(R u29 Z1564 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2299 45),Z6542,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3533,(R Z7622 u128 128),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u88 Z1132 88),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1817 u103 103),(R (R Z5556 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6842,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z3729,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1328,Z4991,Z1328,Z1328⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨Z2647,(R (R Z7077 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z614 u80 80),Z4114,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,Z5245,Z1421,Z1421⟩,⟨Z2187,(R Z5858 u120 120),Z2187,Z2187⟩,⟨Z2916,Z7322,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u1 Z101 1)⟩,⟨Z1005,(R (R Z4502 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1628 u24 24),Z5449,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2324 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z306 8),Z3589,Z7734,(R u8 Z306 8)⟩,⟨(R Z1171 u24 24),Z4687,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1846,(R (R Z5584 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R Z6868 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z542,Z3764,Z542,Z542⟩,⟨Z1351,Z5023,Z1351,Z1351⟩,⟨(R Z2001 u40 40),(R Z5739 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2694 49),Z7153,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4234,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1453,(R Z5277 u103 103),Z1453,Z1453⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨(R Z2972 u60 60),Z7386,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3430,Z7515,(R u8 Z146 8)⟩,⟨Z1029,Z4556,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2358 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3639,(R Z7769 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1192,Z4921,Z1192,Z1192⟩,⟨Z1862,(R Z5627 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z561,Z3841,Z561,Z561⟩,⟨Z1380,(R Z5052 u120 120),Z1380,Z1380⟩,⟨(R u109 Z2128 109),(R Z5790 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2757,Z7208,Z2757,Z2757⟩⟩,⟨⟨Z883,Z4288,Z883,Z883⟩,⟨(R u93 Z1484 93),(R Z5303 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7417 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37502 ok37502)
