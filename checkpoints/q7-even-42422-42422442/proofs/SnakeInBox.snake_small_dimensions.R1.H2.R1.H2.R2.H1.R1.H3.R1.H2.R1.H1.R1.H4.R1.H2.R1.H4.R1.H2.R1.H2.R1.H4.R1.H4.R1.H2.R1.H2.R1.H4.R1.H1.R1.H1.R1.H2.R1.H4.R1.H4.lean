import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s21970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 639585919246123016) (lf 127005338443943) (lf 127005338443943)) (lf 64327135158293) (lf 16577880247)) (node (node (lf 9740205152083120300036) (lf 7084324422609508073488) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 385069) (lf 828743700665794580) (lf 385069) (lf 385069)) (lf 104576584825608356753915930) (lf 3227907)) (node (node (lf 11745222795) (lf 116559910174766) (lf 11745222795) (lf 11745222795)) (node (lf 1581229) (lf 8560262135479863541828) (lf 1581229) (lf 1581229)) (lf 1892581) (lf 3506491)) (node (node (lf 1286173) (lf 7379481342685233922078) (lf 1286173) (lf 1286173)) (lf 12101460473106039078920) (lf 7315497005) (lf 3252619))) (node (node (node (lf 1335435) (lf 810742501865848876) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 7969876220142187741192) (lf 3825541157) (lf 3825541157)) (lf 134704470204565) (lf 16577798329)) (node (node (lf 2885787659) (lf 100066027552796) (lf 2885787659) (lf 2885787659)) (node (lf 532497) (lf 8560036937906308562980) (lf 532497) (lf 532497)) (lf 8389369933) (lf 3260681)) (node (node (lf 9731956873) (lf 112162400469046) (lf 9731956873) (lf 9731956873)) (node (lf 4228243487) (lf 140753326932048) (lf 4228243487) (lf 4228243487)) (lf 7315693605) (lf 3244363)) (node (node (lf 122056462221454) (lf 7084369471799921393704) (lf 122056462221454) (lf 122056462221454)) (lf 13758980235) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 10000343173) (lf 963875879145463872) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 1153049057083326472) (lf 828755251310133384) (lf 828755251310133384)) (lf 14967054551) (lf 1153055660596461752)) (node (node (lf 112709673787531) (lf 112160789856286) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638441930775) (lf 1098968476817162276) (lf 34638441930775) (lf 34638441930775)) (lf 6510338079) (lf 3277079)) (node (node (lf 10182981046450943836164) (lf 123158724870216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97926681079912863791333380) (lf 7047274535) (lf 3391835)) (node (node (lf 303139) (lf 7822284272944942678060) (lf 303139) (lf 303139)) (lf 130305886822541) (lf 1657385143260479568) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (node (lf 129753983254668) (lf 1062926485121794060) (lf 129753983254668) (lf 129753983254668)) (lf 1549287205854937160) (lf 140754603065566)) (node (node (lf 25840603766799) (lf 95669054717996) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 140748629082150) (lf 1515577) (lf 1515577)) (lf 1585320401457315920) (lf 3326245)) (node (node (lf 10256632915856606773254) (lf 139654889193596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1646727) (lf 15638257833) (lf 3457381)) (node (node (lf 125906229469349) (lf 7379562419573154644020) (lf 125906229469349) (lf 125906229469349)) (lf 53331750395921) (lf 16443662549) (lf 12886237248)))) (node (node (node (node (lf 155655) (lf 774704902311346204) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 6789140484234552836104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 64327135043605) (lf 16577781975)) (node (node (lf 92918464454789) (lf 7379481334988652527632) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461201) (lf 1153040261795479572) (lf 4362461201) (lf 4362461201)) (lf 1827027) (lf 3318163)) (node (node (lf 11745353871) (lf 139649654702126) (lf 11745353871) (lf 11745353871)) (node (lf 1482909) (lf 1153051260133146692) (lf 1482909) (lf 1482909)) (lf 1925351) (lf 3440961)) (node (node (lf 10537312397) (lf 9371810767442782191646) (lf 10537312397) (lf 10537312397)) (lf 15638143177) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 872488965) (lf 1135001675037114412) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 972852292208951304) (lf 57727112224777) (lf 57727112224777)) (lf 9002984002601856041108) (lf 17248985273)) (node (node (lf 111060205011083) (lf 116558702215196) (lf 111060205011083) (lf 111060205011083)) (node (lf 64325255864371) (lf 7969822192339821985828) (lf 64325255864371) (lf 64325255864371)) (lf 15101305037) (lf 3195149)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (node (lf 4362592313) (lf 8781695132953935151192) (lf 4362592313) (lf 4362592313)) (lf 107598678076773038304034852) (lf 3457357)) (node (node (lf 12953313425) (lf 7822320299542938452008) (lf 12953313425) (lf 12953313425)) (lf 44535388872717) (lf 17114718439) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 1144024264971190339) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 639588118269378572) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16577650899) (lf 1711436586065756252)) (node (node (lf 112709673787525) (lf 138549069316126) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633258007) (lf 1153040262869221412) (lf 65424633258007) (lf 65424633258007)) (lf 15101321431) (lf 3473693)) (node (node (lf 117108525670533) (lf 117661435084876) (lf 117108525670533) (lf 117108525670533)) (lf 125907840344261) (lf 13208400242012188368934) (lf 3318163)) (node (node (lf 1351843) (lf 8265105209906579554348) (lf 1351843) (lf 1351843)) (lf 1062970472097464460) (lf 16443662547) (lf 11544059948))) (node (node (node (lf 11208351879) (lf 112159850332176) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 738668409583337486) (lf 7449468967) (lf 7449468967)) (lf 119311441764553) (lf 17249067233)) (node (node (lf 9961448974183116652550) (lf 109962706092076) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953542185) (lf 7969876246530466807864) (lf 35737953542185) (lf 35737953542185)) (lf 1153045214564942040) (lf 3260711)) (node (node (lf 118208171532435) (lf 7379472334386467536924) (lf 118208171532435) (lf 118208171532435)) (lf 1646665) (lf 15638012073) (lf 3260777)) (node (node (lf 8412526040113556504708) (lf 9298059838636526469184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436416017) (lf 16443547861) (lf 13690830883)))) (node (node (node (node (lf 1106053) (lf 1134992876326379548) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 6789149491433807593480) (lf 31338833174565) (lf 31338833174565)) (lf 117112149942421) (lf 9372058511608756486326)) (node (node (lf 756683911430455428) (lf 7527172381168909221904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020234769) (lf 1153022669743390742) (lf 3020234769) (lf 3020234769)) (lf 1810525) (lf 3416479)) (node (node (lf 44531361898509) (lf 112162266251316) (lf 44531361898509) (lf 44531361898509)) (node (lf 2072733) (lf 1071975465952673872) (lf 2072733) (lf 2072733)) (lf 1925283) (lf 3178821)) (node (node (lf 1810589) (lf 7379472340983537303592) (lf 1810589) (lf 1810589)) (lf 128106595131529) (lf 1135037413930598572) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1135002771931029550) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 1107960283043332104) (lf 101716168335525) (lf 101716168335525)) (lf 48934106587159) (lf 17248887001)) (node (node (lf 42334217707533) (lf 139648446742556) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 7969876235535350530084) (lf 64325255864357) (lf 64325255864357)) (lf 16980353237) (lf 3211535)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (node (lf 17248559289) (lf 1153052360986968152) (lf 17248559289) (lf 17248559289)) (lf 16443613413) (lf 3359063)) (node (node (lf 15100780689) (lf 7084333445201925619756) (lf 15100780689) (lf 15100780689)) (lf 100344237589254090412032012) (lf 7449976913) (lf 819744752043212816))) (node (node (node (lf 1105927) (lf 1135024762163740739) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 8560027917512914272268) (lf 7315234859) (lf 7315234859)) (lf 135804653068439) (lf 1153060609204256988)) (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 9076843009546522525732) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 3408159)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 117111747289221) (lf 15638257831) (lf 3473761)) (node (node (lf 55528894275589) (lf 8265006131814288850990) (lf 55528894275589) (lf 55528894275589)) (lf 1663119) (lf 68727329415221) (lf 11677491246))) (node (node (node (lf 1368199) (lf 138548129792016) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 1062927584633421838) (lf 131403384938639) (lf 131403384938639)) (lf 123709622493385) (lf 17249050817)) (node (node (lf 9731956875) (lf 123156845821996) (lf 9731956875) (lf 9731956875)) (node (lf 101717107974313) (lf 1153040264211398712) (lf 101717107974313) (lf 101717107974313)) (lf 827427) (lf 3195179)) (node (node (lf 118209782210711) (lf 7822284264148849655836) (lf 118209782210711) (lf 118209782210711)) (lf 57730333745221) (lf 15906726091) (lf 3457393)) (node (node (lf 30239321546759) (lf 9298122889031309770816) (lf 30239321546759) (lf 30239321546759)) (lf 14430150867) (lf 2023543) (lf 14227767363)))) (node (node (node (node (lf 1138823) (lf 963857187447791646) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 1153012773199069192) (lf 2751782921) (lf 2751782921)) (lf 134704738771093) (lf 17249001705)) (node (node (lf 900812294115631238) (lf 92369446043676) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 368657) (lf 1153055655092715542) (lf 368657) (lf 368657)) (lf 6510321693) (lf 3547567)) (node (node (lf 1140957193) (lf 138550545711156) (lf 1140957193) (lf 1140957193)) (node (lf 8523358271) (lf 1071984262045827152) (lf 8523358271) (lf 8523358271)) (lf 7852597349) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 8264916056523206393896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5167996939) (lf 8523735147) (lf 3506557))) (node (node (node (lf 4630683653) (lf 954863182198366262) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 1153040260990173192) (lf 128105521160359) (lf 128105521160359)) (lf 12618104422856315822162) (lf 1153056760913526968)) (node (node (lf 81000834017446539126980612) (lf 98966650126366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 972867685371740196) (lf 134702591025301) (lf 134702591025301)) (lf 16980353181) (lf 3195157)) (node (node (lf 46731190509587) (lf 139650862661696) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 1153055660864077932) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3277145)) (node (node (lf 123155906789520) (lf 7896026213243641315372) (lf 123155906789520) (lf 123155906789520)) (lf 130305886871749) (lf 7315726417) (lf 963849490866397200))) (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 1153022669072302092) (lf 11611185293) (lf 11611185293)) (lf 53332287348821) (lf 14093884496544365527102)) (node (node (lf 7527046286980976582794) (lf 117659019165736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135252279746726) (lf 8560118003799113007142) (lf 135252279746726) (lf 135252279746726)) (lf 17114587295) (lf 3178789)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 1026937276696404100) (lf 16577781927) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 9371864819434403758126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 130856783528078) (lf 13724936101522781798452) (lf 12214255651))) (node (node (node (lf 9740205138888510980100) (lf 6346436645261274316816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130853629116558) (lf 738671708118220820) (lf 130853629116558) (lf 130853629116558)) (lf 1008925627905638600) (lf 3162371)) (node (node (lf 10671497359) (lf 100067235512366) (lf 10671497359) (lf 10671497359)) (node (lf 12416622761) (lf 972885277557784644) (lf 12416622761) (lf 12416622761)) (lf 942147) (lf 3277113)) (node (node (lf 963870385950048390) (lf 9371864809538799108124) (lf 963870385950048390) (lf 963870385950048390)) (lf 48933703852041) (lf 8389501035) (lf 3228021)) (node (node (lf 88859811120682653817520134) (lf 17180876880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14430134419) (lf 13798700558169410289718) (lf 15033172035))))) (node (node (node (node (node (lf 90117) (lf 17046683715) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 1153002877594271752) (lf 100617059360903) (lf 100617059360903)) (lf 64327403610181) (lf 17114783975)) (node (node (lf 92918464454791) (lf 7379472327789397770256) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461225) (lf 1153022669609173012) (lf 4362461225) (lf 4362461225)) (lf 1827037) (lf 3260675)) (node (node (lf 96217938911367) (lf 117659421818926) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581213) (lf 9002983993249698086980) (lf 1581213) (lf 1581213)) (lf 1925349) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 9371765731446508404766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14564270277) (lf 68726792233005) (lf 3277175))) (node (node (node (lf 1335443) (lf 918828892922937388) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 8560172030501967134728) (lf 2751766537) (lf 2751766537)) (lf 9003002018649834406084) (lf 16577667257)) (node (node (lf 5033287691) (lf 105563585773596) (lf 5033287691) (lf 5033287691)) (node (lf 3691421747) (lf 1153012775078117412) (lf 3691421747) (lf 3691421747)) (lf 6241755165) (lf 3293449)) (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (node (lf 8523341871) (lf 140753461166160) (lf 8523341871) (lf 8523341871)) (lf 7852564549) (lf 3342667)) (node (node (lf 10671595665) (lf 7379517376979811090472) (lf 10671595665) (lf 10671595665)) (lf 1925323) (lf 17114718443) (lf 3441023))) (node (node (node (lf 11074084997) (lf 1135012667535679552) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 1153051256106614792) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16577667287) (lf 1024123)) (node (node (lf 112710479093899) (lf 116558836432926) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1107975676206120996) (lf 31339772698647) (lf 31339772698647)) (lf 8523604055) (lf 3326231)) (node (node (lf 10182981059645083369476) (lf 138551887888456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 97926681115941660810297348) (lf 7986864231) (lf 3473755)) (node (node (lf 319523) (lf 8265006130714777223212) (lf 319523) (lf 319523)) (lf 1062970472097464516) (lf 7986913395) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 140746884251660) (lf 1433647) (lf 1433647)) (lf 1549291054346977352) (lf 140204243271902)) (node (node (lf 25840603750411) (lf 98967589650476) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558581) (lf 8560262118987189125158) (lf 35737953558581) (lf 35737953558581)) (lf 1585320401323098192) (lf 3162407)) (node (node (lf 10256777044238822162438) (lf 9371657643955939688476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1892567) (lf 128108608430249) (lf 3424615)) (node (node (lf 125906229502117) (lf 9298023804341949300790) (lf 125906229502117) (lf 125906229502117)) (lf 5436448785) (lf 16443662517) (lf 12885450816)))) (node (node (node (node (lf 548871) (lf 900805692213452828) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 738665111048454152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 102762974726248130400632852) (lf 16577781943)) (node (node (lf 110510650499205) (lf 7527055287578597376016) (lf 110510650499205) (lf 110510650499205)) (node (lf 532527) (lf 738672807629848598) (lf 532527) (lf 532527)) (lf 1827019) (lf 3326211)) (node (node (lf 6420178585566483398790) (lf 100067638165556) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2072757) (lf 1153055658179723332) (lf 2072757) (lf 2072757)) (lf 1990887) (lf 3506497)) (node (node (lf 1286293) (lf 9372080983420424912926) (lf 1286293) (lf 1286293)) (lf 14564270217) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 1409359877) (lf 900815587818102830) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 1044909887320621064) (lf 3825541129) (lf 3825541129)) (lf 9003002017000365523092) (lf 16443580633)) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8560118002699601379364) (lf 64324987412517) (lf 64324987412517)) (lf 16980386013) (lf 3244301)) (node (node (lf 5570224147) (lf 139650191573046) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028280) (lf 9076843038133824847960) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733) (lf 3490125)) (node (node (lf 15100797073) (lf 7896107275837910876200) (lf 15100797073) (lf 15100797073)) (lf 59928820162573) (lf 16040911023) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 1135019264605519939) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 8707529812508821061644) (lf 3154485291) (lf 3154485291)) (lf 14430134423) (lf 1711436586065690716)) (node (node (lf 112710479126669) (lf 139648580960286) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633159703) (lf 8707908128071660404772) (lf 65424633159703) (lf 65424633159703)) (lf 1843423) (lf 3490077)) (node (node (lf 810733704834072708) (lf 123158993305676) (lf 810733704834072708) (lf 810733704834072708)) (lf 112713432342661) (lf 16040927463) (lf 3375457)) (node (node (lf 1368227) (lf 7379508373079091216430) (lf 1368227) (lf 1368227)) (lf 8707854107422429315212) (lf 16577880275) (lf 11543273516))) (node (node (node (lf 1171591) (lf 116557896908816) (lf 1171591) (lf 1171591)) (node (lf 7449468943) (lf 8560027918612425900046) (lf 7449468943) (lf 7449468943)) (lf 14564384981) (lf 17249067201)) (node (node (lf 9961448981879765196806) (lf 112161729380396) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1405154423445291048) (lf 1153029269094957112) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 843877) (lf 3309863)) (node (node (lf 118209782145171) (lf 7084369465202851627036) (lf 118209782145171) (lf 118209782145171)) (lf 48933703852101) (lf 1049465172316979368) (lf 3309929)) (node (node (lf 1368103) (lf 9298077853035035983936) (lf 1368103) (lf 1368103)) (lf 6510223377) (lf 16443547829) (lf 13691543628)))) (node (node (node (node (lf 1138821) (lf 1144000075715338268) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 747672310303211528) (lf 22542605918217) (lf 22542605918217)) (lf 134704470319253) (lf 17249001717)) (node (node (lf 900799099506311300) (lf 7822320286348798918672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 368681) (lf 1153029266813255702) (lf 368681) (lf 368681)) (lf 6510321749) (lf 3449251)) (node (node (lf 1140973577) (lf 116560312827956) (lf 1140973577) (lf 1140973577)) (node (lf 4362592311) (lf 1108004263508508752) (lf 4362592311) (lf 4362592311)) (lf 1089999768121016482) (lf 3195205)) (node (node (lf 10537312397) (lf 7527046293573482151976) (lf 10537312397) (lf 10537312397)) (lf 128107668906121) (lf 1135037413930401964) (lf 3416479))) (node (node (node (lf 2483134469) (lf 918833285130903604) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 140746615816200) (lf 92919941079177) (lf 92919941079177)) (lf 52232775720983) (lf 17248886969)) (node (node (lf 24740957888517) (lf 92369580261406) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864341) (lf 8560172045895129923620) (lf 64325255864341) (lf 64325255864341)) (lf 14832803997) (lf 3244303)) (node (node (lf 115458788458643) (lf 117660629778496) (lf 115458788458643) (lf 115458788458643)) (node (lf 565315) (lf 1153055659521900632) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3424599)) (node (node (lf 15101075613) (lf 7379481350381815316524) (lf 15101075613) (lf 15101075613)) (lf 100344827885064449117683724) (lf 909421) (lf 864770297789153296))) (node (node (node (lf 1006706695) (lf 1144031961552699459) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 8707601870102859120652) (lf 3020201997) (lf 3020201997)) (lf 16577650839) (lf 2089087)) (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 1153049058962374692) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3440927)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1026937276964864197) (lf 1958119) (lf 3490145)) (node (node (lf 88255274414894044227608610) (lf 9371810776238875213870) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1958111) (lf 68727329300533) (lf 12080021539))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (node (lf 11745411214) (lf 140747018469390) (lf 11745411214) (lf 11745411214)) (lf 15101272277) (lf 141304224555201)) (node (node (lf 96216999387271) (lf 138550008840236) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 1153051259327840312) (lf 12416639157) (lf 12416639157)) (lf 942183) (lf 3424567)) (node (node (lf 819742003734659206) (lf 7896071240443822080028) (lf 819742003734659206) (lf 819742003734659206)) (lf 48933166948361) (lf 16040943819) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 9298122893429356281928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16309199059) (lf 69826975260759) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 1144001175226966046) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 8560117987306438590472) (lf 7046766631) (lf 7046766631)) (lf 134705007206597) (lf 17249001689)) (node (node (lf 900812294115631236) (lf 94568469331996) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362412049) (lf 6789149506826970382372) (lf 4362412049) (lf 4362412049)) (lf 6241820749) (lf 3383707)) (node (node (lf 5435957261) (lf 139650057355316) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 1108013059601662032) (lf 4228309039) (lf 4228309039)) (lf 7047258181) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 7084333443002902364200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12175328511995280900106) (lf 8523735143) (lf 3539325))) (node (node (node (lf 4630814725) (lf 963870381587324982) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 8707908112678497615880) (lf 128104447402121) (lf 128104447402121)) (lf 12617996333166656897046) (lf 1153056760913395896)) (node (node (lf 81000834017453136398098442) (lf 100066161770526) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16443154597) (lf 1044925280483409956) (lf 16443154597) (lf 16443154597)) (lf 1826911) (lf 3277077)) (node (node (lf 29139004465157) (lf 112163608428616) (lf 29139004465157) (lf 29139004465157)) (lf 55530505150469) (lf 9003074085041038983332) (lf 3293529)) (node (node (lf 123158188507292) (lf 8264961094718503436332) (lf 123158188507292) (lf 123158188507292)) (lf 112713566560397) (lf 893033) (lf 1134986279256612880))) (node (node (node (lf 2617368583) (lf 92368640737296) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 8707745985290935238668) (lf 15906218149) (lf 15906218149)) (lf 53332287348809) (lf 141304358953199)) (node (node (lf 7527046286980775231620) (lf 123156577386536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135252279746710) (lf 1153022670817132582) (lf 135252279746710) (lf 135252279746710)) (lf 1843297) (lf 3195173)) (node (node (lf 47830836371475) (lf 139652339056726) (lf 47830836371475) (lf 47830836371475)) (lf 1026937276964839556) (lf 1892519) (lf 3195235)) (node (node (lf 99517413531813) (lf 9298113871936450363438) (lf 99517413531813) (lf 99517413531813)) (lf 5436448841) (lf 13724936101522781667380) (lf 12215148598))) (node (node (node (lf 79791760605864921497911300) (lf 7084306408210998558736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 8560027921910960783380) (lf 3154485289) (lf 3154485289)) (lf 778333) (lf 3187075)) (node (node (lf 11745239183) (lf 105564793733166) (lf 11745239183) (lf 11745239183)) (node (lf 12953526441) (lf 1044942872669454404) (lf 12953526441) (lf 12953526441)) (lf 942115) (lf 3309881)) (node (node (lf 963870386419851398) (lf 9298113862040845713436) (lf 963870386419851398) (lf 963870386419851398)) (lf 57729796874249) (lf 8389501029) (lf 3277173)) (node (node (lf 88859811120685952352403462) (lf 5239505895649074839560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16309182611) (lf 13798732086115580952630) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 711654507528044572) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1153003977105915912) (lf 127005875364007) (lf 127005875364007)) (lf 48933972254741) (lf 17114783959)) (node (node (lf 110510650499207) (lf 8264916043329066860560) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154452497) (lf 1098959680724140052) (lf 3154452497) (lf 3154452497)) (lf 1810643) (lf 3285391)) (node (node (lf 10671480967) (lf 123156980039726) (lf 10671480967) (lf 10671480967)) (node (lf 2072769) (lf 1153040265016705092) (lf 2072769) (lf 2072769)) (lf 1990885) (lf 3375425)) (node (node (lf 1279072873654468628) (lf 7896071241543333707806) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 15638012101) (lf 139104127639757) (lf 3309943))) (node (node (node (lf 729663413244969092) (lf 954857689941966892) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046766629) (lf 9076680864566774104072) (lf 7046766629) (lf 7046766629)) (lf 8117540287063797563540) (lf 17248985321)) (node (node (lf 9597722763) (lf 109961632350236) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 7231952429390097743908) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3326217)) (node (node (lf 79724123619464) (lf 117659958689846) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523341855) (lf 140753863868496) (lf 8523341855) (lf 8523341855)) (lf 7852564517) (lf 3375437)) (node (node (lf 12953313437) (lf 7379562412976084877352) (lf 12953313437) (lf 12953313437)) (lf 1663115) (lf 140203773485231) (lf 3506559))) (node (node (node (lf 13221568645) (lf 963880277192015939) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1153052355618258952) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564384919) (lf 1040507)) (node (node (lf 112711552835723) (lf 117658348077086) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 140748494864420) (lf 65424767508519) (lf 65424767508519)) (lf 6376054815) (lf 3375389)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 97926681115943859833552900) (lf 7449927719) (lf 3490139)) (node (node (lf 352291) (lf 7896107278036934131756) (lf 352291) (lf 352291)) (lf 990904631520952460) (lf 7986896979) (lf 11275624488))) (node (node (node (lf 1122439) (lf 105562780467216) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 8707836057283482812428) (lf 7449468971) (lf 7449468971)) (lf 1549291054346960968) (lf 17249067261)) (node (node (lf 25840603750407) (lf 100067101294636) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772813353) (lf 1153040263003439142) (lf 31339772813353) (lf 31339772813353)) (lf 17248821469) (lf 3211559)) (node (node (lf 10256777044239291965446) (lf 7379454319987958022172) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1761415) (lf 15638241481) (lf 3178857)) (node (node (lf 8412490009117514285188) (lf 7527172407557188288576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510223433) (lf 16980549861) (lf 13423108168)))) (node (node (node (node (lf 548875) (lf 918820090991370268) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 8560027915313891016712) (lf 1384489) (lf 1384489)) (lf 119311307530437) (lf 16577650871)) (node (node (lf 110512261111941) (lf 9297942718657935556624) (lf 110512261111941) (lf 110512261111941)) (node (lf 385041) (lf 8560027923010472411158) (lf 385041) (lf 385041)) (lf 1728715) (lf 3350935)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (node (lf 1417373) (lf 1044953867785797712) (lf 1417373) (lf 1417373)) (lf 1892515) (lf 3522881)) (node (node (lf 14832345237) (lf 6420241649148895789096) (lf 14832345237) (lf 14832345237)) (lf 15638012041) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 2483101701) (lf 918829986596020270) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 1062924286098538504) (lf 7046897705) (lf 7046897705)) (lf 9003002018649834291348) (lf 16443580601)) (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 1153022670682914852) (lf 64324987412501) (lf 64324987412501)) (lf 15101304989) (lf 3326221)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 1153049062452035672) (lf 1581241) (lf 1581241)) (lf 15638241477) (lf 3211601)) (node (node (lf 15101075615) (lf 9298059825442386935848) (lf 15101075615) (lf 15101075615)) (lf 59928551661581) (lf 17114718383) (lf 702640711203520528))) (node (node (node (lf 13221666949) (lf 1144026463994478659) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 6789140486433576091660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16577716439) (lf 17249050869)) (node (node (lf 112711552868493) (lf 94569274638376) (lf 112711552868493) (lf 112711552868493)) (node (lf 93694038668630720082395158) (lf 8781695104366632828964) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17114603743) (lf 3522845)) (node (node (lf 954848892909928580) (lf 138552156323916) (lf 954848892909928580) (lf 954848892909928580)) (lf 117111478853765) (lf 16577798375) (lf 3408225)) (node (node (lf 1351717) (lf 7896026214343152943150) (lf 1351717) (lf 1351717)) (lf 1062970472097415308) (lf 135256306770130) (lf 11677319203))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1153022669206519822) (lf 25841409253391) (lf 25841409253391)) (lf 15101272279) (lf 141304358772929)) (node (node (lf 9961448981879698046982) (lf 116559775957036) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1405158271937331240) (lf 1098979471933440056) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 942181) (lf 3326247)) (node (node (lf 100615985488007) (lf 9297978754052024352796) (lf 100615985488007) (lf 100615985488007)) (lf 57729796874309) (lf 7449976939) (lf 3342697)) (node (node (lf 30239724216359) (lf 7896161332227578953792) (lf 30239724216359) (lf 30239724216359)) (lf 12396644407632368042000) (lf 16443416757) (lf 13690830915)))) (node (node (node (node (lf 1204357) (lf 900806791725080606) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 7969741112153366380552) (lf 57727112241189) (lf 57727112241189)) (lf 134704738771141) (lf 16577896681)) (node (node (lf 7379454313395251101828) (lf 9298059812248247402512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362444817) (lf 140747555340310) (lf 4362444817) (lf 4362444817)) (lf 6510321741) (lf 3482023)) (node (node (lf 44531361898505) (lf 117659824472116) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362592303) (lf 140751984590928) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 3227973)) (node (node (lf 1302559) (lf 7822194198753371848744) (lf 1302559) (lf 1302559)) (lf 1044953874296242312) (lf 1135037413527748780) (lf 3441021))) (node (node (node (lf 4630618117) (lf 963869282075697204) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 8560262102494514708488) (lf 128104447402149) (lf 128104447402149)) (lf 65426915254295) (lf 17248755897)) (node (node (lf 42333143932933) (lf 94568603549726) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987297813) (lf 8781532974780047196196) (lf 64324987297813) (lf 64324987297813)) (lf 16980353229) (lf 3260687)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 8781713156148537688168) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3539287)) (node (node (lf 15101075601) (lf 8264925065921484406828) (lf 15101075601) (lf 15101075601)) (lf 100344827939109294114947084) (lf 909417) (lf 900799095143686160))) (node (node (node (lf 1543577607) (lf 1144052852273938499) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 1153011673955860492) (lf 7315234853) (lf 7315234853)) (lf 9076798002144061571222) (lf 14093884496544902529118)) (node (node (lf 6346382602072256233604) (lf 109962437656616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 1153051257985663012) (lf 135801968320663) (lf 135801968320663)) (lf 2089183) (lf 3490079)) (node (node (lf 954862087519248516) (lf 138552693194836) (lf 954862087519248516) (lf 954862087519248516)) (lf 954875284611965060) (lf 16040911015) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 9298059828740921819182) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1826959) (lf 68727329169461) (lf 12080930868))) (node (node (node (lf 40134926016521) (lf 6420169578360718196752) (lf 40134926016521) (lf 40134926016521)) (node (lf 15973343398) (lf 1153040261392826382) (lf 15973343398) (lf 15973343398)) (lf 14564368585) (lf 17248821441)) (node (node (lf 9731956871) (lf 139649520484396) (lf 9731956871) (lf 9731956871)) (node (lf 12953526455) (lf 1153052358839484472) (lf 12953526455) (lf 12953526455)) (lf 843843) (lf 3178809)) (node (node (lf 963857191810515078) (lf 9298023790048298139676) (lf 963857191810515078) (lf 963857191810515078)) (lf 57729259970569) (lf 130857723322570) (lf 3178869)) (node (node (lf 88859811120685952419553314) (lf 140747555692566) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 14295916691) (lf 69826975031351) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 810740295393411107) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 1153022668803866632) (lf 31338833174537) (lf 31338833174537)) (lf 121510330671253) (lf 17249001657)) (node (node (lf 1138699) (lf 95667980976156) (lf 1138699) (lf 1138699)) (node (lf 532521) (lf 747687703466000420) (lf 532521) (lf 532521)) (lf 8389369941) (lf 3178761)) (node (node (lf 5435957257) (lf 105565330604086) (lf 5435957257) (lf 5435957257)) (node (lf 4228309023) (lf 140753058463824) (lf 4228309023) (lf 4228309023)) (lf 7852630117) (lf 3408201)) (node (node (lf 10671546511) (lf 7379508369780556333096) (lf 10671546511) (lf 10671546511)) (lf 1679563) (lf 8523735087) (lf 3359103))) (node (node (node (lf 78582687194285503361908741) (lf 918839882200670272) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128104447385737) (lf 8781695088973470040072) (lf 128104447385737) (lf 128104447385737)) (lf 12618104422856315822102) (lf 1108019664322756792)) (node (node (lf 81000834017453136398098436) (lf 105563719991326) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1098979476296204436) (lf 1062939679261327396) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338135) (lf 3162391)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (lf 97926681115943860034904130) (lf 7449944167) (lf 3342681)) (node (node (lf 123158188507280) (lf 7379562415175108132908) (lf 123158188507280) (lf 123158188507280)) (lf 130306960629957) (lf 893009) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 94567664025616) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 972854491232206860) (lf 130303739076749) (lf 130303739076749)) (lf 53332287332425) (lf 1153061708850118878)) (node (node (lf 7527046286980976582788) (lf 138549740404776) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107986675685179542) (lf 1153029267886997542) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1585320401457348696) (lf 3260709)) (node (node (lf 47830836371463) (lf 138553498501216) (lf 47830836371463) (lf 47830836371463)) (lf 1761481) (lf 1908841) (lf 3228003)) (node (node (lf 95119098552453) (lf 7379517383576880857140) (lf 95119098552453) (lf 95119098552453)) (lf 44535388905489) (lf 13724904574675183108148) (lf 12214362166))) (node (node (node (lf 9740205152082650513412) (lf 8264898028930557345808) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362461229) (lf 8707601874500905631764) (lf 4362461229) (lf 4362461229)) (lf 761931) (lf 3195139)) (node (node (lf 96217938911371) (lf 109962840309806) (lf 96217938911371) (lf 96217938911371)) (node (lf 11585104751532353863706) (lf 1107993268392165444) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 548899) (lf 3359035)) (node (node (lf 237595) (lf 9371900838335818137628) (lf 237595) (lf 237595)) (lf 57730333745161) (lf 8389501005) (lf 3309941)) (node (node (lf 100617059377319) (lf 630578719991365640) (lf 100617059377319) (lf 100617059377319)) (lf 1089988771796639890) (lf 17114783987) (lf 16912449603))))) (node (node (node (node (node (lf 548869) (lf 774708756574732316) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 6125057697579801018376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 64327403610133) (lf 17114783927)) (node (node (lf 110512261111943) (lf 7084333429808762830864) (lf 110512261111943) (lf 110512261111943)) (node (lf 385065) (lf 140747421122580) (lf 385065) (lf 385065)) (lf 1810635) (lf 3293443)) (node (node (lf 11745222791) (lf 138550143057966) (lf 11745222791) (lf 11745222791)) (node (lf 1482925) (lf 9076843027138708570180) (lf 1482925) (lf 1482925)) (lf 1876131) (lf 3408193)) (node (node (lf 1279072873654468620) (lf 9298023791147809767454) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 13490495625) (lf 130307900154029) (lf 3342711))) (node (node (node (lf 1089541) (lf 954857684640227372) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1153029265873731592) (lf 31338833158153) (lf 31338833158153)) (lf 9003002018649834406036) (lf 17248985305)) (node (node (lf 13624254603) (lf 112160655638556) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 828752496758816804) (lf 31339638579221) (lf 31339638579221)) (lf 15101305045) (lf 3178765)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 8707908156658962727000) (lf 1581121) (lf 1581121)) (lf 6778560549) (lf 3391821)) (node (node (lf 15100797085) (lf 7527172394363048755240) (lf 15100797085) (lf 15100797085)) (lf 1679437) (lf 16040943791) (lf 3539327))) (node (node (node (lf 10000375941) (lf 1135017065582231619) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 1153055654153191432) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 135804250415255) (lf 2072701)) (node (node (lf 95117487743109) (lf 123155906297886) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508503) (lf 8560262117887677497380) (lf 65424767508503) (lf 65424767508503)) (lf 8523603999) (lf 3391773)) (node (node (lf 117110136283283) (lf 116561923440716) (lf 117110136283283) (lf 117110136283283)) (lf 117111747322053) (lf 7986798631) (lf 3539291)) (node (node (lf 417827) (lf 9371900847131911159852) (lf 417827) (lf 417827)) (lf 1062962225558880396) (lf 16577896691) (lf 11543085091))) (node (node (node (lf 10134610055) (lf 109960827043856) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 6789140487533087719438) (lf 3154436111) (lf 3154436111)) (lf 123709622509781) (lf 141304359002337)) (node (node (lf 9961376916589078724614) (lf 105564659515436) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737953558569) (lf 1153051258119880742) (lf 35737953558569) (lf 35737953558569)) (lf 17248821465) (lf 3227943)) (node (node (lf 100615985488019) (lf 7084324429206577840156) (lf 100615985488019) (lf 100615985488019)) (lf 126458200129670) (lf 15638241449) (lf 3211625)) (node (node (lf 8412526037914533249156) (lf 7822320312737077985344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 53331750363153) (lf 16980549845) (lf 13422362691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888547205148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1153011673687425032) (lf 2751782949) (lf 2751782949)) (lf 134704470319301) (lf 140204310192311)) (node (node (lf 110512261177481) (lf 7379508356586416799760) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362444841) (lf 1153011674626949142) (lf 4362444841) (lf 4362444841)) (lf 122060556353738) (lf 3375365)) (node (node (lf 1140973581) (lf 109963242962996) (lf 1140973581) (lf 1140973581)) (node (lf 2072749) (lf 1062968266563715152) (lf 2072749) (lf 2072749)) (lf 1990891) (lf 3547567)) (node (node (lf 1286285) (lf 7084324435803647606824) (lf 1286285) (lf 1286285)) (lf 119310502109321) (lf 1135037413930598604) (lf 3375485))) (node (node (node (lf 4630585349) (lf 963865983540813870) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 1071931485487497224) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 16443449529)) (node (node (lf 42333143965709) (lf 138548935098396) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 882795692287361060) (lf 31339638464533) (lf 31339638464533)) (lf 14832804045) (lf 3162383)) (node (node (lf 14161191059) (lf 112163071557696) (lf 14161191059) (lf 14161191059)) (node (lf 2105537) (lf 1153051261475323992) (lf 2105537) (lf 2105537)) (lf 15638241445) (lf 3424597)) (node (node (lf 12953297041) (lf 9371846801737359360040) (lf 12953297041) (lf 12953297041)) (lf 100344827939109294114947140) (lf 1144045712696983726) (lf 774708755769425936))) (node (node (node (lf 13221798021) (lf 1135023662652096579) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 738667310071709708) (lf 1417261) (lf 1417261)) (lf 14967038103) (lf 17249050861)) (node (node (lf 112710479093893) (lf 95668786282536) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 9003056033251550101540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827031) (lf 3359007)) (node (node (lf 954862087519248530) (lf 139651667968076) (lf 954862087519248530) (lf 954862087519248530)) (lf 125908377247941) (lf 1908967) (lf 3440993)) (node (node (lf 29140078370853) (lf 9371765740242601426990) (lf 29140078370853) (lf 29140078370853)) (lf 1958091) (lf 2007157) (lf 11678277678))) (node (node (node (lf 1237127) (lf 123154966773776) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 1044913185855504398) (lf 61026049777679) (lf 61026049777679)) (lf 14564384969) (lf 17249050849)) (node (node (lf 96216999387275) (lf 117659287601196) (lf 96216999387275) (lf 96216999387275)) (node (lf 1405158271937314856) (lf 140749837041720) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 827459) (lf 3162411)) (node (node (lf 118208171532423) (lf 7379562406379015110684) (lf 118208171532423) (lf 118208171532423)) (lf 44535120437257) (lf 16040960235) (lf 3285391)) (node (node (lf 56628003282983) (lf 9298113881832055013440) (lf 56628003282983) (lf 56628003282983)) (lf 5839167571) (lf 9298262528114529304756) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 918821190502998046) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 8560036922513145774088) (lf 3825541159) (lf 3825541159)) (lf 119311307415701) (lf 16577896633)) (node (node (lf 900812293645844612) (lf 86871887822876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532525) (lf 1153040261929697302) (lf 532525) (lf 532525)) (lf 8389402717) (lf 3514795)) (node (node (lf 5435957263) (lf 123157382692916) (lf 5435957263) (lf 5435957263)) (node (lf 4362592287) (lf 1062977062656868432) (lf 4362592287) (lf 4362592287)) (lf 7315726437) (lf 3260741)) (node (node (lf 52228882882575) (lf 7895981175048344272936) (lf 52228882882575) (lf 52228882882575)) (lf 1663051) (lf 1957999) (lf 3473789))) (node (node (node (lf 2483200005) (lf 918834384642531382) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 9076770936559321677832) (lf 101716168335497) (lf 101716168335497)) (lf 65426781003799) (lf 15638143161)) (node (node (lf 42334217805837) (lf 95668115193886) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622741) (lf 1153029267752779812) (lf 12416622741) (lf 12416622741)) (lf 14832738461) (lf 3326223)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (node (lf 680003) (lf 1153051262549065832) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3211609)) (node (node (lf 105563720745104) (lf 7084360466799689891884) (lf 105563720745104) (lf 105563720745104)) (lf 100344827939109294114897932) (lf 909393) (lf 918813493921603600))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 8707691942095406694412) (lf 7315234829) (lf 7315234829)) (lf 1777753) (lf 14093884496544902398014)) (node (node (lf 7526974222789667537028) (lf 112161460944936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167352037526) (lf 9076870031144286797860) (lf 101167352037526) (lf 101167352037526)) (lf 1826975) (lf 3522847)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 1026932878649892996) (lf 2023655) (lf 3539297)) (node (node (lf 88255274414891845003001860) (lf 9298077843139431333934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1958031) (lf 13724936101522781798484) (lf 12080144436))) (node (node (node (lf 9740061023700435124228) (lf 7379409277394614468624) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15973343374) (lf 6789140490831622602772) (lf 15973343374) (lf 15973343374)) (lf 15101272265) (lf 1157564759124213952)) (node (node (lf 96217938927759) (lf 98967723868206) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639145) (lf 1153055657374416952) (lf 12416639145) (lf 12416639145)) (lf 876611) (lf 3211577)) (node (node (lf 963870386419851410) (lf 9298077833243826683932) (lf 963870386419851410) (lf 963870386419851410)) (lf 57730333810761) (lf 1941613) (lf 3195253)) (node (node (lf 88859811084653856798556166) (lf 90168208523300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16309215443) (lf 13798732086116386258998) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 810740296400142376) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 882780299124572168) (lf 57728185999399) (lf 57728185999399)) (lf 134705007206549) (lf 16577798361)) (node (node (lf 1006739467) (lf 98966515908636) (lf 1006739467) (lf 1006739467)) (node (lf 335889) (lf 7969741127546529169444) (lf 335889) (lf 335889)) (lf 6241820701) (lf 3211529)) (node (node (lf 9731956877) (lf 109963377180726) (lf 9731956877) (lf 9731956877)) (node (lf 8523341879) (lf 1071986461069115472) (lf 8523341879) (lf 8523341879)) (lf 7315693637) (lf 3457353)) (node (node (lf 14966579351) (lf 7822230227550390878248) (lf 14966579351) (lf 14966579351)) (lf 15772262603) (lf 69826438324271) (lf 3383707))) (node (node (node (lf 9463472261) (lf 954868679756505152) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 9076842994153359736840) (lf 128105521160329) (lf 128105521160329)) (lf 14564384979) (lf 1153056760108089528)) (node (node (lf 95117487743115) (lf 109961766567966) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 1071946878650286116) (lf 1499191) (lf 1499191)) (lf 8523620447) (lf 3211543)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 97926090784102505085681668) (lf 7986815079) (lf 3359067)) (node (node (lf 123158188490896) (lf 7527136367765052981292) (lf 123158188490896) (lf 123158188490896)) (lf 121509793800333) (lf 860241) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 95667175669776) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 1044912086343876620) (lf 15906218125) (lf 15906218125)) (lf 1549291054346977364) (lf 140754603131102)) (node (node (lf 1171471) (lf 139649252048936) (lf 1171471) (lf 1171471)) (node (lf 135252212498582) (lf 1044926379995037734) (lf 135252212498582) (lf 135252212498582)) (lf 1585320401457348688) (lf 3309861)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 1892553) (lf 13282128667113555558440) (lf 3309923)) (node (node (lf 99517145063557) (lf 7822239241346715402292) (lf 99517145063557) (lf 99517145063557)) (lf 6510223437) (lf 13724936101521842143284) (lf 12885426211))) (node (node (node (lf 9740205152083120300038) (lf 6715389541134645952528) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154485265) (lf 8781388850795878055956) (lf 3154485265) (lf 3154485265)) (lf 778315) (lf 3219847)) (node (node (lf 10671480971) (lf 112161863598126) (lf 10671480971) (lf 10671480971)) (node (lf 1581237) (lf 140750642348100) (lf 1581237) (lf 1581237)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 253979) (lf 7379472335485979164702) (lf 253979) (lf 253979)) (lf 12101532535098593321028) (lf 8389500973) (lf 3162487)) (node (node (lf 96218610196615) (lf 1152998479547695112) (lf 96218610196615) (lf 96218610196615)) (lf 1744981) (lf 16577880279) (lf 17046683683))))))
set_option maxRecDepth 524288 in
private def p21970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22fc0fe88fd0b660c841458abf158a24b41e7866b0cea123c4a289410922131c5da43ad805e0eb40408bdd97ba1c4a1d6c333005e0d0c1a0840501020ffc1d68a790d46293c0968749008e1bec17582a502a7064c0a945fb857e312455c805500fe1a7c35286a30d3a1e3438187490f161c4c39e87870df61af41768c4f158610d4230846302ca124c260831718a22b122fbc5fb09e617da628c9f70c4a2b042e185f90bee150c5da4c4f8a9e1834626c61506ce2b041c28aaf189700bc6184c498a9e0e241b3844508862a2c561805500fe1a94351869d0e061d243c587870dd61bec35e8c49153a070c2a382cb03f131262a7838906ce110c56184451516072c62482bf058e05ec11c8aa69893311c31b8aa6988f153c1c48367088a2a2c02a8443158610fc220842f05da05940b18327032a04a453c8c470bf2150c55f83cf091e2b14273818d0375311e2e1862b158131160e182c317c32f8403f4c4384ce07da620cac3187f18645624c158b8617e25e3c2c305662f1c60a4b4780222d1a61ec541058630545ed814c98771e2c34e807c987318745624c378c6a2b1261ac48b0785114628785ae829b145c2af40a7805629e4096802f155e307c013810d03120534208841d068e035c053848f08a2067a619c26903ed30c61998523185f100c1a14bd7870e2f5a616c4bf06322ed2615c3f108a930a62e385370a2530762028342882b049c0948a79031a05321c7c537082a0e3a3b5c77f184e2b043b5836906fa0dd455c8aaf168f10545a3476b8efe1af429f8c1d0bf213b42af876b0e921a8c02a8163000a01f260ec0550a7e10bc21a8ab900e2156c1b3838318422abc3b5802f1839309e29f85c30a3217e42178435157201c42ad836706d20e0c610838b155e1d9c3b58a0b06661e343a48055005e1c4c3518341068601ec1d38409021a044c08c8a7914d2293c0238c2583122fba611cc2506a60e7424783bd184530962998c238b762af2610c3690706157c28d8aae983f00b40148a4e833f067c6004c1d80fa306e3a486a29833155c0328366982f016404f800e982b070c5b64c138dce30463c086b2981f11141b34173802a00440b94c0d838608740fb8bdf00f92db62a0805d03f116560e18129058607e40b186e90ede1b020bdc07116d905de0bd801b02ed164e096814a8a0716542818592981714e40f44c098822123a603c56f0b5d301605280d4980722f445c82e311753006096817497ff140428185ae97fb14cc1e0859497f70fec2474a718a662d72537ca710b7629ba5fcc0a502151e4617e87910f1d2fde2ac820a97eb129c254835a97e70b3c3d186f38f121bca5f8c40712252fbe05280d697db0fcc2e64beb8f1a1dda5f4c2c503f12f9e026842697cb1b743bdc76f0ef52f8e0e585550a252f860fc8bdf8e1a1a725eec78d0d3d2f6e386876497b31e2c34e472f8f121cba1c7c38f17af01141ac4bd58a26172c2474bd3809a0d623c8c79f0df907660e08b6503b11a463c8869117a31d3426e4bcf86660d020eac1c103a92f36436886302be21625e5c5c9091d2f2628d83710abd2f1e17586e30f161bd206ec12d0299036606c801301b92f16257834707892f0e2fe8bc18cd6197a5dfc5830c9511f63a987550e150ede2668bbe87670ecc23e83b6977f19b43304bbd82fa13742038184977713542d18660829f053c00a81548137026c0088098977301341aa4bb7801e19fe33f867c976b137c32c8bb396761d2a5b0c00b00022d825d8c52d06a52ebe29782350ad52eb60e582d104720822399c08108c21ccc3504bab88860d9a5d4c40f174f106c24746858aa2082233dc6f50df219ec342877f0ed22e962fc84ed0abd2e8e24784ad837a12b40db4b91801600045c84ba1895e0f225ccc19d1732042a5cfc04d084205425cec6db0ded2e6e1598ac09733007c0ba4b97825a05e25cac76f0df12e4e29983bd06a51df6257848e8d731e3435c46898d121df25b1c539009e0d5a004c405001200045b146db8f1a1b6a370c42f08c11a3634686e09723146c2af8b5f06852d8e2308b630e6e1e3405786b902812d862308b6106851cce3b787388d9f1ccc3674b8f89522df25c2cb850d9d2e362cb82768d371b3c34d874b09bd2e2e10585550ab2198a5c4c1cb04152e1e0968172970316b45c04b858f3e1d2a0a4c149170705140124b81821209da5bfc4af08492df61ce83c496f72da426f4b7989aa16b43304b778396156c1054b758e2a1aae3c086aa96e71dbc35d4b7189520f125b7c78d0e252db62ad82088e631d2c3cf873096d71b1c3a64b6996861d32399c79f0f1d1a4e349873296cf232c49c81a511612d9638c87490dbd2d8e0058001067e11845b0c7130f1a1cda5afc7130f1a1d9a444c2a1051622225aec56f0b21104e209848e8ee31a5c3cc46958d2a1dc25adcb3b0f1d2d263218b4896b32d341954b578e0e1b1e3c986c68ddf19ec377824c96ab04d42e7842696a712942bf864a96a305f42528184969f0a5c1508882969b2d0c3834b4b87fa123a5a4c4a50c912d1e29b83588e1b1e2c37146998d321c323acc67b0eb213fa5a2c3f1084d2d0e3c9879096831c1459fc79f0d9d2cf63d286d58eaa1b5259dc79f0f391b2e3ce879f0e091a5e34b86ca89c705f424c818489c305fc2608317033111ee271847b09c1) (ReplayFast.packedGroup 6 0x14745274685840e18b607d809a83f71e7c37e82fc82cb1b043b786a080132aec004805100e201bc032806b153a2a2c5058a6903861a1431b86210c5a2ae45618ac10596151c21a85c30bf21e0c3c3876f0e061ba435086c303f6058c0b2800501c201e2342c07100d629a40328a0b00de014454e8aa7043a2a2c16184098386044c133800117be07ca0b5c40708c102660e182191885025626584e880e729e45538ac1057a0acc204899e80132aec0398a0b02d604341c68009047e026a004c54f071a0d9c217810d154e0024607845315722b0c04c8093047601140208a9d155e29e4104854706663142004caa70a9e0e341b3842f021a2a2c62f8ab90012083411d8a9d01261f9c104805d008a01045578a7909e213ac2ca4009954e043404a8685008a010401f8aaf14f2293c0048c4e98bf2a9c2a7838d06ce10bc5d58ac318ae29e404d820d04762a7402e85470b29315e0208092981b15a40494685857e0b0c342416b80e6282c55d8733071a05ac04b804118aa30325d3c1cb02f505ae553854f071a0d9c2b3823b153a082462b8c0f08a62ae4561854702d6010404981c3024604845278a69013e099c02d81fb182603a20b5c4531586112c267842f14f2219c3f287e7181a247c0448c5102d62abc0128bd7074a2e9a62bc23b18ae247a62dc6e10b8617e462d86ec98af183416e4685953a072c3424c5380820242216c913085310a4242842c98a3101401c84610e6e1cec3c687490e261e141a184ed0bf11a26013804500822abc53c8523056610241a186890bb9313e0948405188f058c23086c30e061cf2606ca79154e2b0415e82b3121d2fe601f81230121147601f8123012513c601c840502520d0c0b1871100ff1e2c35e4073957601fc03984f10c5a2b0428e8523157a2abc6278c6a89e331ac553822b0682153c03984f109d62fe454e805700fa1a8c3a486eb0dc207e456182090c2a0d9c56083850a462aba5fcc0730396317c05283d507a2318c6304be989e213ac16181f880e71ccc6288072975b0e741ec46e183862fa21a0cc65183d082616282c318a62b0a039c73300e60464527811314d202945538c3f15861b84131854f18ca2fe454e81cb04122eb415f832705da1bdc37c878d0ede1c4c350807d00aa2a2c6078ab906820f541e88c63155d2fe602b854718192eb6553854f00e630fc0e58209057e072c08c8a4f18ca044c5348bad1516015403e869f0d4a1a8c34e878d0e061d243c587130f0e1bec35e8c4718ad2eb608c8a4f022629a4086819d031e06da370cc3f15862a9c08c8a4f022629a40868bf9033a2a2c02a82c718ca01f435187490df60a8417640738e662b140398241039615842b485670232293c0898a69014a18c43128ab915821b841e883d50e6e318c3c68bad155d31ae08c8a4e98d329e4633c12902c506260c481b6981f153c6074c658a9e009c017802b155e29e4296838506ae0d641df83bb06ce10445e94c0f8712303a631c52d00960e141ab8359077e00941fa848e98bf044c5344c57814a153c55c8341155e012c1c2802506ce0f541fc8454989f14ac025838507820d5a624c119149e00bc0158aaf14f230961e0832897c30efc1dd848e97a7133c2474bad8e260d0601783330232293c1a08343074e10141948a78975715341c48baa8653011c0868113184a29a203fcabb00fe312427884eb187e2b0c1948a9d189e015c1628be0865330fc28a8329175a2a9a194c551187e315c55e8c5f1572000435286a30e061d2439e87870df62b0c2a881cb0a2a0ca415f8bd28653154428a83290ad60e14630cac5155e18942918ac098bf0e2431583671582133c21f846b0a462abc5d88b930772123a62ec5fd0a25315e28e8c5680ff2aec624807e97bb0e142b54bad8c5a2b0431b8ab90aa22eb45458bdd155e0e141b385fb099e30ac49e4bdd80aa2f7262dc7030f0d1d6e3c6875b09fd1c660e582088d131a2438c4bdd805e30c45ee807898a308ac5534c498456313a617c63115890eb600281628473007c06d407f95760eb42958c4915723144553862d158208e454e805700fe1a7c352878d0e061c4c39e8c2e84731884561854f175a08e4545843511b231661ae88d498a3312455c852b00021a7c35286a30f1a1c0c3a487130e7a1bac6288a9d0386015c6178ac10c2a2fa45614c2f8a9e1b841c28aaf066600bc61746e186ce17ec3704c5198922ae400086a50e061cf42a7852b039631445e9c2090ad20d9c2178bd308c1315e5608c558c4a2b122fdc3ff0bf50ca619482ec98a3312455c8c3f1586000435187490df61a9438187870e7a1a7c3c687130a9e14ac15f82ed065215ac1c28aaf005e2b1419983430806189456043298a9e15a41b38329085e2b142fb846108c612fc2498c50989b2afc1eb8a6897d3151c5f4400180fe00040404c4185a608221d6cabb075a2a74627805718922ae42a7807f0d3e1a8c3c687490e261bac62082c3058a2a2c5618453189931060e181f90a8e3102629c45315150eb61d68c4f954e1cce3198ac4875b072c55e8c491572153c1d6817b0ace15a41b3842f0e660004013802f00fe2abc35283590e060ffc39e84608e671ccc5e9c3ff158a189456085fb8806101c5578bd314f10eb66248ab90a9e27dc15f85fb15160eb4557838506ce05c4227844b11aa)) (q (ReplayFast.packedGroup 6 0x146456082b9173d097e0e5877682d7277c004837d045e05ac54e854101321bb437187030f161db422f4099813200220b5c1cb02f60b4c561843511b102060538009141601441be8457045e157412280710ab60d9c1ca816b15160b4412f87030d4a2e5c53c802b17260202204c02b00f9097e204800882d701c40e5800906fa08bc02a816b14f2097c237c6a50e0610263b68c39158614fc0a6c55f0a3205320b5c05500120df4117802b00fa1a94381873d18722b0c21a816b029b2b043148ac4814f0024505805106fa115c2ae8aa7049211bc1ca814d009a17ec545806f025a029c02b8053153a29a40e5855b040e0b160808024814f04b40378009045e029c561864d153a0b1420486e98b6a3132326c04d0396156c103802504c60274080825f14d21a740898c42814f01bc004822f15762a743268001014e01f2326c0090d461d2437580998b6a026462645fb809a00241be822f00aa193454e81cb02f601c42fd82bf1586097c5ec876a8c9b0154004837d045e150461e8c45157a04646128a4e8bf7155c004822f039605ec0388207057e098c12f86a30d3a1d243c586fb0d5e16d41768abf158a09c42d38a690b760a840748abd013e14cc3278a4f0782163a12fc04d001208bc000807d0226307c53480a507aa009409786e8829b00242ae805108ae11bc1ca8a0b154e09241be8a790bf601bc0a6805700a62a7453481cb0ab6081c138861a829b01bc0158009045e01f435286a30d3a1c0c3a4878b0eda1bac37d86af0b6a2afc2a983d714d2044c04c8a9d039605ec1038abb057e098c56182eb01d214fc56282b3013e05345608a4f157a193412f8bfc8bf7282c53c802b00121574028845708de0e54553824906fa08bc54580550f8a236403e84350d462b0c3a486eb0df616d45d58abf07ae29a408985fb153a150462245fb8aae05ec10382bf0b4e0bac6148b9a88df014450580090aba0924117837d11a9014655c8c3700a101ce0e18c3280a32ae43998a0b001208bc028846f088210fc23588d506ea308c557405195721ccc5058009045e014453c85fb08ea0e0c557862700e517ee5a385fb169701bc1b34b47969600222fdc02b154e00241178a8b00aa17ec1ba8aaf168e0d9c5a5c5530c3716d455f45fb801208bc03e86a30e921bac2da8bab157e105e2a9836680a32ae43998a0b001208bc3e284170bf6014402b805500a62a745458a690ab6081c0848c008bf70e0c557802f00120da4117807d0bf6186a20bc00911aa0dd45578417009a2ee41ac84790a0a1404254836700360e742658b4a97570024038806b153a02645344b47801201c45a38a9d178e2b024efc05713be072c54e4b9380de04340898a69033a2e640bb82d107ae09d22fdc6a50e061db42fd4abb83960b540bd45fb801208bc2fd49df80ae015454e8a8b0eef0b440bd40998a820262313c6271589186e561861b158915662ac8c408e6700242ae8c3704910ca602681cb022604645348a4f00d202941948025077e0eec0978bd28dd304645278be1065117ee004853f184116562d6866288bf1a7403e80011892053455e400995761ccc004442d80de303a210c6e30f161a7403b420b87aa123a0fac06f08a60d9a0a7c11300ed0026553814f153a085c0a78a9d187e2b0c2a38aa71576153c0048369041601941b38209085e070c56286251582170c2fc87830ede1ba40fa4269895e109a10ecac1154e29e415e84290566277a0fac1f903ea016c1348c4c8417053c54e8aa700120da455d8a0b00ae0874216801100de2a2c1618c3f1586151c6178ab9086a0dcc1058595155e2b0453c852d08420d62216ca0b029e2a745538abb0a9e00241b48367085e08242678c551582082c5618bab0892183455c8373155e14b41a08a79057a0acc4854341809a0d641ab841d18c9082e10e80570a8e316a0a7caa7157600241b4807118c2053c11d8c551582082c53c82bd0566317c5608ab9155e100c216420b80e21aca0a7cc6115722aec2a7800906d201c41b3842f03962a9c4fb8a0b06820dcc557852d18aa2b042fd8c3f1586170c0a7859707ae0f3c534822b00a6044c03b869f0d4a1a8c34e878d0e061d243c587770e7a1e1c37d86af08be2e4c074826304160afc2fc85f709d6125c2eb4b9380120da455d854f00e20d9c26781cb013a027c63145f78bee30b4176499f897e2ed20a7cc3f1586282c62a8abb18c22ae40048373155e14b41b4854f00e20d9c2678aa7029e0b1c545844b17ce2aec5538c611416315461f814f0a9e00241b4807106ce2b0c1638a8b0896133c3318abf0c762ae41b98aaf07a2123c6348b93133d31a625884a7065e19da0a7cac3157e150c56085c315762ae40048373155e14b4038854f06d20d9c21785f90f0e1c0c361814f07e2112c1ac8a8b009a0154634414f95862afc2a18abb0a9e00241b4807106ce10bc56085c30bf21dfc3c586f515720dcc557852d099e2f9c55d807100120da42a78367099e0f44247822b05d60a941598a79031a10740a74c5598aa2aea631cc63149d2f9e1ec8487073a0d5c5f38bb098db0a241764c6b864e06da61fcc3f157531961ce848e98c330bc55d4c5f808a025a621c0e90dcf1e2c35746b38082025a350c26703ee1b9c3c086b30d8203a404f86a0933f16cc55e46fd8242024a360c10f0d43) (q (ReplayFast.packedGroup 6 0xafc028800500c205e40bb8015025a065453c819d06521c4410681ed0f160244357810d01f229a40f880ea800b2a2c004800500b21ba2002c00b00a20b4c03180050ab60da41b384cf03162ae421f816302aa2aba0b1c00900162a9c028818b157211bc5618a8b058e14fc169855b00c600141b48367085e0ccc15b804118ae1acc086820d068629a428e8a4f013e00d417685f9184e13ec5608419071e0b040b1438f85a6156c028806306ce10fc26781cb1516049c20a8025074a123a176c7830efe1dbc3c586b50dea03a414582ec856f00240058aa700a2062c55c846f15862a2c163853f05a6156c031800506d20d9c2178a790252058c36187030f0e17e42e1855883170b4c2ad805100c6002c002836906ce133c004855d08ae0dc4557804502c2024c0c582b7024618f452784cf08920d042998abd04ae098430688e4856f2b0455380090aba29e415e82b31216183431e418b85a60144031800b000a0da40048371155e156c1b384cf154e2a2c1638ac3089205520bdc48707b10586022853717ae0d5c20d840f18c905560288045001216ec2da8abd157e14cc1e78bd70efa0d5a005c05105a6018c0e58a8b0012082411b8ac30a7e002c55c81550ab605ec1c58207057e1acc04b809b06ce098c3168a79004e011401f810d085e29a40948aaf149e027c19980e90d621adc3c687030cfa1e1c0c58c1682ab01440058ab905a608dc03181cb15160164534855b07161a12005c0091516058402c8a6905a6014411b81cb00c6156c103817b057e002c1048ac3086a18b41b48387056e2abc53c851b16c201041ff8154856f002429f805106d20e1c6288aae82c30b4c0288237039605ec15f820915862a2c21a816106d20e1c5578c4f14f2010415b42d395162a741a18a690012017402882d3070e2abc28d83690a82070c10d8267057207da1a1c34300110b4e00482d30dd10d0e1eb861a85a7002410d805100ba01942a081c30d4105860b0805100ca0024359809714f2011455783330a360dc427842c1982e19fc35f416182c201420cbc243012d062e27d85f8800b0b4c55c8a8b00a200245538005153a070c2a0821f05862db437687030e7a1db45e4855f155e14541c38bd707fe11840b0c42f086a306456140a7808a0e1c04b400580122a9c11682d315722a2c02880050a7e10d4163867b014e0bac38182a50d86319c0b18a79024e01040a883ff08c21ce439d876f0e921da43c28ba4800b0024553822d0ab60b4c55c8a8b00a20194561800506ce181422684490c1a25145bb891f0582058407d8ac50c3629a454589f70b2e0f3c0d0848f117e12440cb8bb509ca25020b0c0510012219c04986c1008a01045348aaf14f209c4194853d157d00161698ab9154e2b0c004822d03962a2c0288387000a023c0bd860d0c02181c46c88df08662b1430983430c36072c2ad805100ca081c004855d13ee165c2d386550a261e742dd853b0f3e193c3c788dd0316192c2528898800b00240288387155e2a9c2ad8065158a184c5608161174e2ddc04680050a7a2afc32d827106ba0f4c1e786110342172c247832f0959001613182d31572100c004851b066608b40e58a8b00a201941948bc914f21d9c3b28769000a1e343c5876f0e261abc39c8c31067a11840018035074e057c52780ed14d204240808bef1706230a0b0c0090a360ccc116855b00a2019415f8607000a157c2da84f30b762afc55e856f0d1216bc0fe8090800b0b4c55c8403001208b454587670eca1da43c6878b0ede1c4c35e86f90e7230c41768465000a0c9c26d846302c1067601c819c85a730dc004805108de2b0c29f838f15162a9c1698a9d00a211bc56182c7001214fc1c7822d0abe1d943c5877f184e15663138ac088df0e2c2218c1888c706540de445f825a117a1c7c0510012146428d8ac1071e2aba104c063046e082222fc2d502f110761d083c888130e741e44343954e29e456082bd05662342194c03917922d7c0ce42d3843e1b8415ccbdb0abd0ade15b818b02aa052c1ff8127188d055615b818b02a908260e58558833b0ccc28d8c1c82d72f2c247813107f9059620e8c08814f14fc053414d86660d0a04cc3cf091d02060e181f880fb01b40e582d517ed01465058051010201f404c40a78eda1e1c5d24099801208bc1be8c5880fb02645058051010200242ae824500fa2a2c2258453089e0024561853f06fa08bc05387030d4a0004086811314d2067456283d106622e8a053c0090eda053203ec00906fa08bc02a80a70002102403e816514f1029e004837d045e11ba04cca0b00a20204217800906fa08bc2ae89f7154e092404c8a8b08a62b0c0b58ba7153a015c10486e10dda1c0c053416b801210bc55380991516114c561853f06fa08bc4fb82bf0cf60bb405387030d4a0a8400040a78a7e19ec39e878708c2118c2da84930bed0266004837d045e015404c8a9d038615041048c3d188a07e455e86e3189230ea04cc055085e00241be822f039605ec15f809914f2029c000807d02cb0ca40178aae814f0afc004842f06fa08bc4fb86a50d461c0c3a4873d0f0e1bec23084630b6a124c2fb860d1585026602a840902ca319a040c009141601441be822f014e02044ef816b1516097c54e854101321bb437187030f161db434e840914f204b45e4855f155e) (ReplayFast.packedGroup 6 0x2f3a096c0d70016018c2ad814109f60e1c62985f7000a045c06b819f04ed0236244848d07b1002e27d808f011a035c0318387000a002c075c5bf09fd002e002800b0b2a045c2ad800501d616fc5468bcd10da07f42e18607180e1242075c5bf151a2b345e6826b03fa217a005c005022e156c00280eb079e0f4c0c885bf033e04b40bc81fd0ab612442b78ad30b5e002c334886e833f2acc53d840510d610a42f485e117c615bc248400b90da18f422c800b082621aa0c8c55b07a60f3c16a807d02f216b409886110b8e123c320832f032213940df40eb839600140cf84ad01d609dc5c440eb841a07f416a80eb0a7a14fc56b40eb81d609ac42f44ff87160e3456340d781ae13ae00284fb071a13fa06bc4fb000a035c1c685bf15410ae628f809f006a095c05c8b75179d035e00284fb01ae0da41c68065070e2fe408b85bf04ce016c5598a51013e00d41d480e90d622dbc15c8bcf017213ac14984808bf7136c0dd4547873a0f0a030c06101210b2e255865082a307e436240eb94fe054455a40d789f615a427d80050bee0da45358aa1070e2acc1c58ac70486023c06b8a8d01d6045c02d820d03ee1204372800316de30c456782cb0c2e2b42165c2cb05ee218a06bcaa10486021c047808d07160e1c06b80eb8a8e2b4430e8ad281af29ac550811700b608340758481032a027c0ba80d714a1109625483c281af2acc563801f025a04c453d840510d6109425784b301ad0cfe1ce8bc4801303a4004833e8bf30a744964147828e04ca27dc54109f517de2df80048b872b1c21a8ad089f7019427d459589ae06820fbc26703ed003e5ca800e832f065c074455f808a156629683568903099c24040eb822e03aa237c46f1556086c54d41979822065a2a8c425091a0f122a4c53308111506032845e8a5313640d0451b874202a228cc52b0ad513fe2df8a6a89f713ec002419f825a067c01283a507b113ee20b84f081d7016c13381f7182603aa278c5bf095b16dc56644918b7e16f4565448181d2304c0fb446f845a085c55044658aaa0502231cb73001d11862ad836688bf153c1b3444f89322ef2033c067173111260e58b8a868b01745f441d38c862efa0c2c17d0309066e0bf819a838307040e941d78382075a0c3c17d030d060e0be8182867b0ccc19e433f86660cfa0f9c333068906660bf81988387070c0f941f7838607da219c6450cad107e3218b528837190c32444198c86192a20ac6450cb1103e38786d687371c3c36641f58eaa07d21c7c7550ea50d0e3aa872a82d71c0c0b543298e061ab217ec7030d49062e3a4818a84bf1dcc12f42ed8ee61ca2169c7730e3d0ade3c482b683e31e4c0f841e58f260792160c7930e4d07e63cf81f883d31e040f4419d8f1a067215cc78d0d5106363c5818c856f1d8c2a4425f8ec214a2126c75f09fd087e3ae84fe843b1d1c24042078e8612020fcc73f090107d63a2848083e31d0424041ed8e460e6a0f4c7210735079e38082fc83cb1bfc17e419d8de2093201ec68f0079003e341800e832f1a04007418d8cf2003a0c5c687001d05ae345800e82c7143c2c841618392302a0aac551175d05060e58206824f07240f440ed8392079a073c1c903c9027626a859480a3155c0fa403980e22dda005c18d083e0372004c6e70e2100160028051007202745538009045a002400580050072156c0fa8ac30a7e01440308367088a2ae4227844b085e072c0738aaf06e22f24194876914f21dbc020812d0e72009423083a507fe123c0c680dc81cf002c002855b03ea01440308367089e111404e80090aba058431e403980122a742a0800b000a0144076842f088a112c229844f15722b0c0b58aa702c600e453483d1091e049c557837111aa0ca417c8a79008204b407341278016055201cc05b00a2001400485410016018401c82bf02aa2abc1b88bc906521d9453c878b170e1abc13386c1032a03aa01cc039001215040e18051024e05040fc416b800a111455c8009153a150402880610aba0b8410f8197008a01045578a7902a30dc4194414186e21bb4557870302c21e1c60a8ac081db002c028800500c22d1c1b3403980a2002428c851b15820584557400b80a20014030800906d20e2c1c38ab9155e00e454e81cb028201040968025013a2a9c1ae83a50016300422f84d7158614fc0c58b9107fe100c06e8ac1031a05aa073c5930966054204ec23704bd002e028800500c205040208039153a072c0968025013a002c0048387155e146c1b4835d1802117c0bc819501fe2b0c1688a690a7e2a9c0c5855f0eca1da43c5876f0d5e1be40768c6d01cd062e1168008828301441c58ab900722a742ad800b00120e1c557836914f210140ce87130f1a1cdc230842f02822ae45578a79080a001402880090a7e14f45618abf041201f416a85ad043a171c308414180120014194820d04be08b4553403986d201441c38aaf00121504005851b000a00e4020812d02c6049c5c883ff01ba0c240a841278a82070c15c81f880730da40048051070e2abc2a0838b157229e410d83288017002c54e800500a20afc5d3838b06d2023c5628061070e2abc55c800906ba05e4093812d14f200e4202819d0e261c5c3c6876f0e6e1aec232814109b6060419781be82c7086c004400b80a20e1c557838b15720da41ae80090a82)))) (q (q (ReplayFast.packedGroup 6 0x1dfe190877e951b2b6c50c822715452a2e34b872294ff018c38c477f8b3a1dfc59e86a094f7181c3934a7988062baa535c10d037929a63068a5182e20b6a527c4a107561062505c10d037d196e257865a80d3136403441e18c1e198a096c5eb03c20af2034c069025a1dba4fbc5690c81277e3b687a6933f1d044c4cb3d0331171e3a085c703312366242848d07951e4e18c87928f3f1a8434486f28f3b165c3cac0df03211dfe263877e8f271e3c3cd878d858e1db23c2c6070f091e0e0f185eb057903fe08280fe858b0c840cd4107820e0b12224c4a508920612081c1030f051e2e5708a9505862bba224c771169103fe07f802480d301f422480690a5104b6096844900da06823c4c4b708111e1e05587228f0b135432f478381fa00923c0c49d08311d9625783470eca108a38fc4a50e3e1d8a3bfc0e103351dde025835a8ee7007c0bc476f89b2198a3b4c4af0ed11d8623a8760813b181c04e476d8d320caa3b5c0d308111da61a385468ecf057c26281988ecb12341e1468b8afa1a2a3b1c4a5015914ee1a4853a8ec30d1c214475f883e12943b880ac840b144c305820505b1182e300860b0a25076e0ed82488a3f133c1ec4037806e147a3aec645133d054e01b815288430864210414f80ae053a33fc3230cfd15261ce8548857300ec15c41f780b607da377c1c50ddd06760e2819c83d30cd40f441ed866a07b23a0c4c70e81185e18f86168eab132c5d6475389961cca301c4d50c051d2625484088d071274341453d8a9e14f23a3c37318951cf626b873c833f013c0cf446180e211820b0c04f02c11d161928b3f1676131c3a081990be2055c22a4743892a0f7c26f46e189461b82135c4c70f1e2cfc59d819b04d61a823a0c32508651cfe0fe82d68c2f130c30b42c7898e2cfc59d8199058e10ca384c4a30e111cf608481a08e7712fc26e45498a920f1239cc4bd0932137239bc1710b291cce25484e888c7027c01884628e5f130432284df133e1d2c2cb8b3f04ee037c0cd472d873a12d42c683c88e571374394cbb308651c9e26c865e8e4712940c346038b52180c32e4721830e1c7e1cd879b08311c4e2d185128e1f1a6c0cd4709815e061a11cc60318b9064e1dc83bd091d054e20382b50285011e02381930472054a2afc541099e0e342968bd70abe12bc1f88c6488cb14b41c2846500e20d6422f8703895e0e741e646fb868e0e52293c5270df51c0603280928df700ec37d46ff8076149c0ea46fb979e2d940ea458f8b1e03442c846f990c204fc42b425d96f61062024c0490a6a0974073414f8432099c161814f17be070a379c4c703351bc625284188ddb2d04195414180e20502231c4630285120602d84808dd703ec0924649898e1922210c057084201ca374c3d70249164e02685928dcb07645e746bb89821aea371c31706551b8605b81868daf134c306817108a90b3618982cd06561bcc38446d38ae6123a366c16902de0092361c4bf0c8a05f424c81f08d83126405646bf893202b45b584dc8d7b12640568b6b09bd122e246848b08a91aee0cd86b7970a1372056c0ad030d1ad625f84c1131119e6321867881e707fc07946b38b5a09e2357c60509a2197a356c60501390b760fe82dc8cf319e420c46a983fa09d2352c05108c20b62205c40b0f291a8e2ce86a1864a131c20a468f874a02a2228c50b08a11a2e25084188b97172c1fe468981be2e320e9c4a103a5102e397840a8d0f0e9407880a88407080c16b4685863210ca341c5d508351a0607d85ad04ed19fe2ce84148cfb0f1433dc53306b119e60fa87988cb7109c32cc48d07910d0e1a183ae8caf1bcc369465596761052079c0f304e5193e252864d8aee1062325c0fb04ed192619284330c5b2cf40cd462787e2108a1d9c0b70765185e2fa843287670ce43138617076518a630b83b08c4f126c05b813f0305186e07b82768c2f0bb4364434386861e622fbc79705da0ed22e3c1570be20b6a2e1c1fd04e515d602180e68a830e342a0449189ca0ac4248414f80a6053a1a0c52d068104b6034812c825f04bc0a5453f899a197a075c06901d513c629c84f08a3f088c29282b50a3d14f62968bdc82a7011c0a940ed8a72013c07642d180da0b4438c451f83ae13fe36f8077983601da27dc539009e0d6a278c04f06b11106220843f091d13ae1768206846f08d411b43d18a5a1192105c3d1041501ce2a2807289cb0ac429281d6895b0e7c2ba4491973a0baa137c09f04de03a2232c38506ad05062ad8140831b063435380b8806700cc12981d4810301741618080882717b45f643ed8a5e039a1e6c3f117a50f1e2578408829b00ec293814d055e1c6c34681d6829b10140a642ef973a0bba16ac03f01250ae629381d516ca053211bc52f01db03b418380e68413217c432827d10b9067e29c80e68323133c5d64133878e121c1e6412d84e215545c440eb84e2119206bc3fb0265002e275800b071a13ea004c09f0752002201ac4dd03e21d32005c4fb0716002c06b80630ab6082411b8141013a13ec1c3800517f2045c1b485bf1566294401a85bf092213c4528856f15a60ea40c8400b89f6001407580d70016018c2ad814109f60e1c1b48005025a043409185f71566294401a83a905722b2c27885a70b5a2b4c0c8c32f0c9e19dc26d8b8f07da163c396851516de) (q (ReplayFast.packedGroup 6 0x23ca4cbc2211591089e1138a2690fb21f45078211143921f62308a8c890f123424384228bab2f9459c40758c321884297852b05de21f430c861f0c42265c30a85150aca14bc295852d0ace0bbc03a85d48e5312fc39440758afe01d41308bbb11d223c422d845d11de2d1447641d9895e108a03ac57f074e026c1808c1510ba15fc03a8a27141e2874523803b08060ac40ec4c158afe23a2113cab7044e2baa4cbc9970afe15f4573c30111d507ce0028aff164a28d401d840303b307640f94a35800a2c941588aee932f0bbc295852f0c42186443e499595e62b541088ae690fb2bcc1108ad48bab0bbc29786210c3e18642ea462795e22b241138a388bab2b241108af085df159c296852b0a5e188430a861f0c32305460c87530c32187c30a86210aca14bc295852d0ace305460c83270a2a0bbc60b857f0baa28d41938c170afe17541808991132a116c2578627132d1756535899910fa0986066826085df0e9c5828b3318362c142ea8af115920c9c01d82ef03ad306e5648b3315e200ec2728b6596ca07ca60cc8d70afa0c9c60bcb3915e62b5458482b100760bbc2724be5965e100c58444ed97ca13b260ac567060a23725ddc4a9186a13a25a2c4af0c4d17962538467168916163328b9b0e4e16142f2472f8cca2eea347c49910ad102e34185d508150406080868e8d4b00b40024111864a1cba004c1110011097624b825c869b01bc3524147869a051c0124c13925a1174498426b862a09aa32ac4bf0caa1372608c4451695303e4a2845b12b5273e18c83150626273a606c4d701f22eb251ac45d11a92886510836d14693006363818695672acc0c34bd198160d623b8c4c117a10b163b881d2822f0384162410f8226043c08b89fc93f7047408d89fa8033006400880d497fb066c08b84de8eef0f043bb4bf797fa219a114cc0110cd084e114821315bd28565fb8a3504362852605c50106cd30262468487084d1ca639484de8cab19543a54c0786321d720a3c3f5028d2be61ba8af8980b13c40994c0188ba21aa5fec45b10d92fde10c822f15c52fce296835893df125c24989ee97df077c02682bc97db24c422c893297d3255422c8958954f125c24989548e5712fc3954a1b954e286c10d822d1421286e5538a17042e286a5f3c325063a24aa4f8c1c917cd15d606480248a6b14d42ba4977892e126424a897692f7125c24c849312f5278e4f1876713e12f9e0e5824093d71b1c37049b18a660d4a3bbc5330eed1ade26086b70331263e1b3850b07f90a0e26d81be84f70a0c13d4285892e12544f5427b93620a1413d898e936326c44cd8291110d09ee13d827f10f52f8e1c7847a85072204141885e91030a2414a88e0887312f421c477380321dca141c27d050621e2142c28504f622022efc5e10bbd2f7e1ce80cd17412f761ec848f07e62d025cdc4b117352eee26a8bbb0bca197a5edcbdb16f20c045ee4bbf8d8e2d0c39186f101562efa5adc67f16b61a2a5edcbdb060a06bc0d4830117ba257c4ae88c70f3e1e3c456841f11e12f76478828112092f6e535886e97b307f407d827297ab2d6c20c4bd38a562d72096c2f902592f3e2f882cf85460c741674bcd8f1e107a10ac21514552ebe2698c2a82eb18340ba4b61899e1d12535c2a114d52b460b8873c8aaf155c5ea473f85ee1cfa535cbaf15a22d84535499f83fa0c94263873f133e0b625e4cb6d0da12dfe5bf8b50978f181c3314bbf8aee09825dec2e316e9120e18c8482976b0fec2e642cd85460b32531c7a7082927fe531811b023a27fa5d9cc0d0481298e531811914650b3617182cc975f2d845054bab86720dfa3cfcb3f16761e7a5b0c30116c11bee2b484750df52e4e5a88b49026a2e4a5d2c6c716f52e8e5bd87710d051e9e3d087a70edb2db43b64b9f8392072c1214b9d83ba034413045e58472162625a85890bca19425cdc5e70ca129ee3328a7a973315a41234b9783fa2e5c36a87a50d42165c13a4b978856037c2e14b958c0e2f025c9c5cf15852b160558ac4972319ac5bc4b8b863e17d45f98616970f17845f64b858b6210625c1c9df091a2f125bfc2b5169117a62f4864096f7127c09f818496ef1c1c5bac31306551e7e192879e96e71c243b8868a8ecf0c743b34b6f8d8e06125b6c6c716862d4432bc2b316910b3e0af84c5059e195c0cc45df8bd2144a2edc2250446286a276c5df09da176a5b0c29911e12d7e06e873c858f0c7c16386c48de7131c192819888570c9437943cb895e0f2c246842a96a713640848b4d873a16b41ec49df868e2dfa101c16d040514c629885908907277c20a417b890605ea5a3c3a3079918b63508325098e18b2102c5eb0bc608125a0c5a70b56144a284c5090b212cf60b68167004901b6084873d15a601b41394ad785322ae2164c31f098e1d04164819895a709dc13985550e31114e26c866308a614a2568c1a512692b3e1fc848e8b8f131c1928b3f1676171a566c06f02f12b2e2bb840883cf1b540f34ac58aee0f1a561c46b16892b060258c04957f134c0d04abd969a2d221e1c4af07852ae618388f0956b1a5c3d24ab396ae0caa557c5550b5d267e2f88157133d2a9e115822f04322b62551c3f70bfe178c2e64989864a131c4c486a0951702ac5454721894a1c82301c4d50c061c4c3304a9d898a0c9430b815f1311) (ReplayFast.packedGroup 6 0x118423282b117de013403c8a030bca2fc203ac20d06d22c94570823b02aa28cc352800500a21194272807b00961b7c02a89ff00ed009e30c861f0c2a0454013836900a201ec02b820d005601d458a8ac909e20ffc04082b3151210441a083d30b6e2cc203ac6190c3e185408a802706d2014403d8057041a00ac023854d02860de400281c909e22d8c1ff808105662a1c208807506ce01ac1a083d314e62c8c089814f0a8a000c24041438abe186430f8615022a009c1b4805100f6015c106802b1466283c27883ff01020acc5018411028501d62ff844d00ea144a0a1c55f06820f4c2db8a4481030b0c17586f501021c341a2411596662c941bc855f148d009e01586190c3e0da4028807b0586015c106804705621494013835907fe0bac040c6f70dea2fac386808080f72a5454b83790abe281203cc3e5122d01d61cf8164804f009c248406380c6289c51c836b1465018e031837906e62bfa031cb0506de2c5202bc0470a9a0da42b54033873e0f22017c029084100ae015802f0c42186430f8af10abe28741bc8aee805700bc31086190056157c50e402b8c32188401780470c2a15341c2806306b20f440158aef022a29b4035870306cd00ae30c8621005e18541c2806308ca2b6c57786190c3e153430a8621008e00bc019838500c60f44015835900ae0f041dd8af302ca0f4c2d88af480af00bc02383850c32187c30a862100662a4403183590a9a0f440158411095e015452c84090052064c03c844d0d3a0d9c373806b07a629b41378af480572bc4548806306b212bc57b805700aa2a0c1348c0915861f94433802b025212241b380790aae01ac34f808d0d7215bc0a1815317be0a940b08aac80c72bdc026804f057a2a0c55682b5121d015e1ff840706b201345414033805e0e14028402f8c4218640198a1d005e0474577402f8c321884575861f15e2185457b8033143a1d1c38d82fd005e018c02b8adb00f2015454880510ad22aea02bc057043201ea019c0630c42185430c8af715d6148c30f8af114f2011c2a68aef00ea29641d4833d0e361a34019838d0ad500ce106823d00662ab203ac6190c42018c30a8af715d6148c30f8af114f2011c03a8af303822ab401d8c310e221c5c38d870d0ef61a340eb820d0ad208ec15c8adb049e07cc57a807300ba014417741f38e1a2d7432385d707ae13cc0fb8a6c83af15341c68518838308f402440758c3218842de8aee80c7188430c8aeb0c3e2d12023c0630a5a14ac29786210c2a186403a86f70db6011c5798ad51612084459c40478c32185431085150a5e14b40238063044e01d437b86db03ae070455b41d786d6075a0e0caeb16160ac412a81c080eb07cc03185670a5a14bc2b286210c2a153430c85410c1a29fc03a805108672bac5858ab7152610cc56e4075844e018c023852f0a2a188430a861906d601d436c81d7800a00ec51a81d685df2a645488211151d01d6023822706d61c342a6856703e615043068a7f0aca018c03a86210c320bba219c2c305620baa177c05115c22a54028805d0f16268414581c2810317742798080844f14ac30f8619162a16f45974211807613920f9c52d0c3e18640f98b050c32187c0f98a390c32187c310856503e62bc403185670a5e18540178ac91666124415f8bba83e7018c02385670a5a14ac29785650a2a188430a861903e608441138a47141e287401d8403056213b427242278c32185431085150aca14bc2968567008e018c29581f3144e08461b98ab716162bac01682b103ae124436c86dd057e1c343bd85d909e601445d38add01022a4a0f9c1f314860dcc58441f383e60dcc5758b0b156e01440168a9309220afc1618ba715b907ce2bf857d141e291c51384030dfe00ec5b24063808e159c296852f0aca18842a6861f0c320bbc03182270c4e0dcc43e8a0f0c1a084454680710e31018e30c861f00c6265c177406385de14b4297861900c6088455b40638866018c2bf857d008e14b429785150c42185430c836b03e5018e2b3852b0a5e18842a68619132a018c38c860d0a810bbe02386190c3e1884578852d05de2baa219c29d086601d449b4589800a2bb4293c2b5150110ce02380750a5a14ac29786210c2a187c30c830b17360c3c2c4865109560a7414989b71382270c4df845d06722c0c57482b11561011e03a85670a5614bc2b286190866149c4f489a506220c2c5cd830f0b1225bc4f089e7137a279409f81cf016e160453e804714a5149e21985670a5a14ac2b286150c3e186414e89ad17360c3c2c489a91322269c2c085d4886701d42b3852d0a5614bc2b285150c421864219892d0d0a149c4ce86e505ce2772293c6850c3218842b2852f0a5614b42b38075125a17e44d182e315d62bcc556857d0afe149a2fcc56500ea17e2342c5650ace01d449686070d0a0a744d746858aca159c03a892d0c1a1a1414e89aa8d0b186431085650a5e14ac296856700ea10cc49685f10d0a0a744ce46858d0a0a5c14e830d13211a1618c84c30d0a0a743d38964886724b415285150be21b945f2891f0c1a181c49f8945060e0c6426188e9061210cc2bf88a50f422d0c3784be585ce2352372caeb15e62ab42be857f00761b924cbc52f132d2eee0288ba7152e0b0c5724a7994f22bda5a2caf105df0dac577407585de01d418083050526))) (q (ReplayFast.packedGroup 6 0x10162e188de87df170c45943c787be301a1c9cb3d0e790e4626886050cca197a1b4c4190b7a137a102c2f304090cb622c83ee802f129c00b42e58962189a16bc4d308a90ad633485d484f3161c256426789b6099618281bc84af0a5c46642558cd61aba11fc2b509b9072e1808523039609d41eb82728447128c559420f8842083c1118a10844b1334330406387d6018a0e7c4a3030907261eb876e8237173c08d41c18d3204520bacabd0655053623381c08297125c26e411b826a179204bc4bf0829024e1a38487178901861ae83fc801300243f082970f91016e59d81fb04ca1052010c57f07ca097200bc47101290026182805b001215dc01088290afa208c4148303100e0bfc410801717460f1c4124021865e0c0c02d8009002e072412b8254802f005c010812301a9016e19682ff13e205343e2400981260022011c0f704e5007654f821b158d002618182ff0396005c00e81c902360834196832f044a1f5411f806103520484091809706d20e4c1c8800905ca05d43ed40098046005c0a586a5039607240028a6714ee2a6c5268aa51552099c02d8031080a0022030c20d002e07243d78061039e0b5c3d882e5155908fe17f811b029b1f5419681cb03921a9421082170456281a08dc7c505fe0cb43fd8b9f0ad209e434281a90fca1fdc3e083e500a9024e14f87c50126072c0e4832d0481024e0868017003a0244049832d173d024e18182ff0392024c08d800504a61f22049c23f041a005c010810d01aa1444283801d00460724049814b06d20e4c1c8859114b6294c52b8a65029a292a13cc2790f521a4417086ab0c621a7434686e30a1a00743828707168618a434f868c8d3b18c4355869105c2072414a829b0f921f1417b869d0fb518c631887fa8d571a443f082fb053e1f1234fc68b0fd61d4c2a2866910011a4613c869f0f521a4414883010f9105d60e5801d004605d416b46a5839e1f2234fc7e104f21ea414d86908d3b2efc5bb46918d0a1f122a6c6c716861532346c7c1034e1ef2342c1cb002e00740e48bb3173d0b5e0e582d68ca319a435742798362194413c87ef094e11cc04a4279835606d40d886310cd2072c3ea87fb0f7a1f843e08801062e131c3d386a10cfe165c13c87ce8383129c0e0465d894e11cc27446518c621f543fd8ba30f7918c6286801d0bde18a6236847706cd17be33785ee8c4f179c561417582ea0b622edc2e3059d04660ee8240821f043c4fd8a0102322922116c5db0c4e08b41158a0c8c4f176c555822f1411176e11085da8c431bb40cc4233846629fa30ac4bd0ad511561fc816908a9163624c873a822f130408b44b9897216343b5460d897e124c3488682847708ec08a45f98d8e2d0c5c94593884e164c21142b985720eba2f7c4ab012917763638b4316a22d5420d45d98b521c4a2ebc4d5178514d60cf853502651756303853e8b63152c28c45a38ade154c289457597962ea42f7456b89261372231cb5108c61c8a2a2c4c70a89157e362878f0a9b1c8c37880ab0aee1d222a2c325167e2cec215841501be165c3aa43ef87de12f421d454189aa0e8c2d183d8801b00342ee4357808a01941c3836717ae1c0c1ab444d892e12fc226440b87de1274205452f8d322ef2296c52b0b2114962528ab28a471f8414587ce8a4303042ba451597da24d2279c49908fb1cec23e811489db133432e44e5897e19fa248c3eb09030c8c031446f897e07ca112c46f044208941078ad884f303ec13c4465963e16d458b444d8d221062219c223041e089450b442195360864504441181ee1cda12ac25514a9100e18f875c87a32f5435043ad819a2e3a1d4c30503750e2e24c8654868b0c9432a4341963a16ec59042ef84ae061a16ec2f705b90b163328784858718c430f872685730bb43a842b588fa0caa137c9eb0e9908f659f876681cf039c15e423b96ae0612113c3230ca9084618c872a83ef1d345a1868283e70f8426f41d78956133433384e883ab0f8c53041c3844a083c57140778a4201da0e0c4c909d105965f1879882ab13442474153858a1b820a7c1c5038e079202bc32100ad050e25283430de104760578628822b0c64195411381561c82070c56f04ed02062bf807f892e106203dcb590de101e61c58096801b1dd43bc87590d56003405c405f80be1bf203bc25503a901d61ef857d04b901ce2a585550489018e2ce875c80af0fac070805680bb15fc12e40578982125c38740558982097201dc6c716860e3c01bc44f169100ae1ce877c804f00ac31086150c3e186402b8027006e00ec02a823b15c1015630c80270c3e018a01dc6190c3e1854310802b00ae009c01d803715fd00ee1b480510c32187c02b802700aa00ec11e806280ab186430f86150056015c0138621006e2c9201dc6190c3e18540158057004e188401b8b150806083401d82b101022a5201dc6190c3e18540158057004e18840028037841a0da4031823d04761504028842f006e01545828b3315922a5c01d82c300ba139436c870d00e6070c598826707ae29d202ac36b16162adc2198a930dea0b0c02e807f075a124201bcadd06d62b92013c05706d200ac31086150c3e1864013807500ee2ccc572823b02aa28e4564805100f6119408e8055009a00dc544407780ea0de408a8077047a08d450c40778abe0de41b48a19141e) (q (ReplayFast.packedGroup 6 0xcd424a83df05721d0a2efc8030fe209542afc4590fe913ae27584970c860cdc19a817f09820da60fc874b0f1e0da2276c4c1092e0c5c5fe44eb8f8606940d185de8987183c52844b3802e1fe224dc3df0935127e19b833502fe130401a443986221ff21eec02b07ea03fa1a1c297104d050e349874f09b9047619b84390e62185200bc34303661efc0a18017093e05f408e8343066e0cd4322821d07362dec17f87d68287050c401411d828604741ee84c7098a214a1eec143068606b408e88190986206a0a1c34303660f7200bc143002e1f8a1f1c66716f1005e00b81b310060f760d687c3060a1ff408e87f50c8605fc2668337066a13143df84a5043a103c3b38b950fb9005e0a187e307c60d0c3f88675060a11cc0c081ad036a005c3a984ec802f12cc0be8645066e0cd400b84c3043a0e6c38487aa802f191408e8017108a20641ee87b887c706cc3df411d88da04721eec3dd098e128c275411d823a0d0e0a187e2823b06cc0da83e30abe1efc08e83a706850f8e0da855f002e0f8a275c333066e0cd40be80af09d5157e2af84b282a32d4425281508abf1a7c0d686730ffa1a443e143438286005c3db87ad0d3a0f8c1a187ba89db1a1440884a3109512ce3a987ec838715142af4143896606c40a187bf0fda12a40e18457087606ac2768802838712cc0a187ed09520cdc0d587c30bca200c15a843b0fba11b43fa84c50385179625981b10f7e06ac276c7c302861fb42a2855f09da1ff22a8c4350e8113b618782970f950d561ce84a909961cf408487550b562d2c1a9c44b091d046e252811a83af0d541a980111815050e0eb817f0286131c27687fd0aa2128c18887be8aa3050c3228335066e075c263817f03f21c942ec87a10c161a82276c337066a1a32253c0450e01050e2f4814289370ccc19a85508287005c0a187e6840f0c2c41a414387b6200c3df81d7032a0e9c0a18207098a0d0c3fe87f50956199c2218441079e13b2103c1d7032a0e9c0a184e70f7e1b6c0eb84a3032a0e9c0a1845702fe005c1998337066a27e40f882070e3a0bb41d7828b0b760dfc36e41d783ae1b321f1c3db07c61ed20ebc7c30db6075a1a1c333066a18a20ebc1ab0f55050e0a187ed0936075c635810d0c05075e3fe81d70cde129c2f28343097613a224dc49b0ffa131c0eb88028937126c0eb87fc8937126c42a88110c8a0d0a24dc17f002e0ccc19b83350cf2202c407881307b6126c32281f90e4a0ebc2c0830f101119e61a185e58c8a200a1a1c4a302fe0cdc19a81f503f21e94392860b0d42200a0a1c0170d561a1400b8333066a050c405880d0d1615f41ed834282870c5c0bf8017028615f433c85e5109919e61458017028615f4416868105421eda0a1c17f066e0cd433c84c705420a2c36e81430f6e2134340882c82870ccc19a83db02851b7641587b50d022122355c333066a205440b880507b618a200bc0170f8606ac35545518942154236dc3e302391aae35587aa8db31b1c3c346a58d4a1fb2355c2a10d5515462be83430d15121e1a385510b9e1d94243857702262f12366c7c3034e1efa08dc3190476046c0ba46b98b9e10642bb87648d571f8c0d680170f851a96199833507c618a234ec3050f65047619983350e12128c08e409588ee025200bc477002e12ac04a866f002d182e19983350b6616dc1d746038f7e06c43d544eb89d60ec224ec08f0df5005e34e87fd002e190c0bf860b093a1b4430185d8893b005c18b849d0331182e3fe88030c16005a24ec2b506ba1f740af87f4802f005c3f181b503661eac3df849d0d3b1314313449d893a190c0bf8337066a07e436280ad06021f2a00bc7f10d3a005c3f1869f8cda200a34ec7e30d23131c321817f066e0cd40da81b30f7e1eac2528b7303f2157c3f6468d894215f433c45e5898e1792342c4a509422032318c57d0de118a62be81428c4f0d743fa460b864a05fc2f28603894a1efc2f4c1b1096517963218337066a07d433c87a50b6610522efc7e309670a843d5443b899a19a427441c382be10ec39a840f0ecd00760e1801c8207040c0d043cd88de0e8e5b5870880130d8c2598365079a0e8c1d280088bb30cd419b81f08aa312bc2248b49026a1e6454585508bab01ac22f446f892a11ba2d1c5b304b905261f586bc801300240a440fd801203f21c9c0090725164600485d88b0b00242d14521801214822b4c0090b09051e00481468aaf0024397452380122f72289c0090bbd144600485568a1b002459e420580120812283c009168111c60048602820f002408340ff801203fa081c009020508e6004823888cf0024305445580121b32110c0090a2500960048024842f03e40df41cb842e0884503400983960022210c6050edd10160658788859715f403d40638646125c031405d87d601720a4c5df0966052456141978cde0b2a07ec0fd167a1cfa021c2470086090a04fc059013e065a1f7c70308c10afe1f9802a808f011c2f440278c76009c3204179802a00440bc400f861a09dc1838597061e170c180800f03560afc46f889911ba234c46888db05d70c6425f8a62857f2e04007c3010b86234c18785c307de2374340830d0b86226413b83070b2e170c2028317057e262435085c70f4a1e9c36287050daa207440f872316a20454215809f025200c41758059001d) (ReplayFast.packedGroup 6 0x786158852682e7165427583a508a9046626881e08027004c0b984eb00d20462039c24500e62e222ecc3010bb100de3688b3f0d8e2d0c3a5803688cb1194304c5b30b762c6213cc22107ae09e2303c90108ba23f210dca13043628aa301c6d30b5d17fe4b08075129d17f624b849513ad0dc61be8371143d17a61ef848080771e8401d87a488870c64189898283b311ac5d7846b0c1207620e4c443039107ce3a687570d3207ca2f2c0ff09ed177e1fb84f88bb30c3414144f789ee031401245698df221aa2b2c4c10e1d14ee18c874b0f1a1d5a297c2e310c113f61798a6889f3162c2c3822089ef146c012443f887e082a22ac0a908a913d624b8495129913be49582e3123513b6341895683b30fc428985e5069e0762259c28d133512c61ae8c12893f12fc4ad449b9582151a245c01b06cd12260808024823b0fd408e447182622b321eec52f0ead07ce5b686e283831d343ab8b6d0381045e08b8b3f0e96130424a81f282c714140b1424d89b20afc1ee418b83160932234c49709be2da40e9446389821a6c08b42c98592256206ac0d5081d0b2643682a105910ae614b88ee813f0ae41ac4007800e027a227c00708c505ae003816a843f001c10f424d800e093221cc0070eb5062e003818a86d3001c5db42c9859221b449981b306d222aa213c40d0055103e3a4867b171d101e254847708750ea63348b7885930b2419bc86d054224ca164c959059221b419b83698ebe0c0447743438d8e2d0c3918ac50de10cde0d288aa866b11d424342c9859206f2199c6b908350b2618181b8858f0fac26f404788e6011a137c4d504dd0ae600a83fc84df197c2fe847084d309742d98c068447115c10ec48717ed085e02c820781c606363638b430319078e3368b78831b001c2528b51030e1a2c094803103190546192864502fe2cfc59d82c903f50516178899e823b05144ef40cf84de1d0a00bc4a3064a088c1638186801b085c39b4007819e10e400386af0c0a1dbc33280170439001e0a8800709660ae40f185f1040e003441f811d1081081e2598839023a20ea006c26902a212cc0f185f1001a2dd41718207023a213c1878342823b116408e420784d2081c428426982a212cc1d483330c8609a20f1c439066612cc24c817d066e0cd4393876f0cca08743218369000e12cc25e88410b5a078a15cc4b305720ea625e87f485730ccc21c8a7b0c0e1dbc10e864302a209a6259849902fa0cdc19a848b0069087600388430b5a0a2c418415182a2087435786650ff908760a884b30fea1ff425e8665173608742bb82b8843b003421c800714f615a41858837107a2ef441941f98d8a1d2c3c78723149e137a0f1c28b105d054621c8017800e12cc3f1849b05161fb45a987d0801b0ccc259849902fa0cdc19a8705002e00343fe864303f212f43fa870309361fb2006c7070d8e0ccc25984e3026a005c385838f07520b9422b800c802f1fc42598333093210e4385838f002e1abc33287fd0e0e2d0c20c85771692173c3638b510c0a1dbc5bd84070fae11ec551849b083e0f942c887ed0f961f9c2b281e30a75005e25983330916003639c87f4800f001c3e1840f084e115c19983050ffa190c259849902fa0cdc19a8269002e08740fa85d902a20e6c3cc874d026a1c8c5a4841909be02ac2e785770cb6003200bc40f002e109a21cc0070f85103e06784b30666126419b8335060a1ff4321817d006a12f412a87f4875711a42434269893612ca00bc4b3097a0c143fe800706661fd43e181a90e061a943d5400d896606a41f587b6800f0ccc2598499002e001c134849e800f12cc2608333093205f419b8335001a0eac321821d03ea17641cd87990e9a2d2420c844f000e109c41f42698c861ff2006c00d0c860eaa006c33302fa0cd419b84b3093213040fa879904d200342e78b490757005c3fe42698966130400b813502a21ff2006c45708520ccc0be8335066e12cc24c84c103ea1e6400b800d0aee1bc41d5884b068e09a442383f108b621421d5c33302fa12cc24c84c10bb21d343a1400d866612cc24c84c1066a0cdc0be821d0736061c0558457181217643a681f50f32005c5d0800d0de21d0c425400d866612cc24c84c1066a0cdc0be821d0736061c2ec874d09be0eac3f64007866605f419a83370966126426081f50f322d242ec874d09be08741cd81870756061434c840f09fa13e400384f509de13dc18b84ed001a0caa067c0cf1005109e06785df09650ea62f384b1066612cc24c86651736061409a8429084e14cc244865f0cc215bc11c4017832a0ccc0c0801707510bbe22b8438819f0bbc19b833509660ccc25f84990c8a05f4067803485df0ccc25984990bd20e6c0c380ab030a04d417784bf066e0cd4361874d09be19140be803508ae07d43cc83050ffa2d2420c8a4f0b9e15dc32d87ec85df1f8c25984bf0666126419b83350d861d3426f87a1063216dc20a400d85660bbc00645e9866612cc24c817d066e0cd432284bf0439175e26a85d708e2011c32f45e58c1217fc110455f87e22d820a8c33302fa0cdc19a8150898b057c262862087bb0d3c1a8859107ba2eb2275c4d308aa0682199c01706661fe20e4c1c90a510cce19987be8917157c3f844398916147a067c7f108ba116431387e68187030c0678024866713ac21c42b98666))))) (q (q (q (ReplayFast.packedGroup 6 0x133c263810d02b224dc48c82e3177a0a2c2418705120e165c3a280fb0119056626382cb0de610ac2be82cd02b21f7c451872116b60c72176c2ed114224a4493890b1746053449142ed85da24dc457895d1232128c171814d047604fc4aa42ed85da05341668931121a2e8c45142ed926a0b36250879300510b2e25086d1168600a211fc68b12b9054649c88b112c208fc27782ca8237252c4a6892f129e229c49088c102a22a74475894902360b06183891082372e8c171811b128d06f61f5888a831712fc36286c707362cec3a6879b0d422e1426f411181f607f43594009837a044449782cd00121a040de894f037a0444497818b061e094614b88ea831706f41608921129a13d425f818b0b46100a0c5c1bd031505465e6879302a2094437842c1837a044449782c1059b1764434829511d50b060de8111125e002414e8bd911ad09de49d833911ad05961f2847a822306f412a894f097e04440b285d910d223ac02e8311129905960d78111837a09544a784bf114e04442ec8869029223aa088c1bd031606f400481a91182059412a8111129d07ae47588690d7a229a0dec3df037a00241da81bd03d6065413b82cd05da0604160829516cd0b060de800905da069413b81eb15a20b340588109092a0a54237891d05821d32176c277037a07ac16680b1092a0e1c17688b0870f09dc00481bd03d62b4416680b10212125425f846f0d7a1d3445082c1858216041cb8402859b21cc25f80cf10ae069414b886484ef06f40f585d910ba23d425f846f0e9a2d0c13b81a50542239a13bc5d909b606fc182838683d70f7c0de800901ee2afc0ab81a303521cdc24a81eb0d5a125413b829711ca23d45c6840284ef24e445188e7097e033a0f5c68104ee07ac2cb8939080624720f5c27704e6165c18381eb180e246c166892a876b16b4084845283bf077c12443b1811e04920dec1bd0d5a00220dec1bd076a0ec426d83110375114614b88b4876b095418281bd07630f7c464857d1192232c25f825c837b0ed426d81bd04aa0ec21dac3b10d0200221d8c3b5098212541d889390e861d345a18029088b0a5c4b0830f11e9110e14e88cc88430b842e388e488030a6447a43b589820ec418285fe87630ed43a5879f00110e1e1d88386876b13043a143b1892a137c234874d13d622ba1bfc25503790ce617b81fd011e2e620fcc49503f10596182897680270fac0b280808013002447f83390026002412a894e86730ce4009830509e90ce6004848103170d740c5417b835e229a004c3df06720dfc2008009016205ec48343978b2e0ed41cb851e82f712540bd400988020dfc004833900260ec4446440186fe00242ec88e086ff004c19c800906fe09fc1bf85d911e612542318401034a22d2200cb7311350dfe1bf88710763054c23484c110b2069442b437f8bb22172004c35d002600241bf80130672002448381af092a130426f874d168618c444e437f835222da004c01304aa0ce424a83b1001212042004009892a130426f874d168612041bf8009116218c44b043b180260ce423d874d084219840d78b4304aa06a41d844218026095419c84c10cc217fa200c1a911950ec64b1863113150ebe0448124870f226c31888f2870315f42c088f286ff251422e895686730c14009431d816a001a176c0ad0d7a1b2423f82ed0b020ed2189c31d09890bbe198822c85cf114429342d38b7a18220e4c44503910a1622c8614847f0c5c22141dd870e129a0e9c5370ae901ce18b86208027004c095807283170f9449d412b851623fa009c3df0025039624b823e818f13043d086d10e9a1d0435086f3085613742f8859702ae037c177407380260f7c49740298afa1062009c0c7005201cc0728013098223fc484849509be301c3a882d30b6a00241ae890111fa181c5d54013802617ea072c029002622da063c8fb00530a2c03980130d6a24bc3ef8939117a133c24a864506461d74394817f09be15942cb859f0b421d2c3a6875101be0394071835d167e0b04169808d0a3e24b40cc8745072e115c0f8812b0b8a11ac4988339075e0ec41c0837f0052145c0c54073818e0e4403984c10bfa137c3a68b4311fe1a2c48341738252001a063c013116e01ce145839100e624bc26080bf80ea24da039c8bd0027074c2d78073018e074c009890711fe242425f8074802719b407c81a3120e14a439b80bf02e6227447f88f9062615f403d82e105ce004c46741d3851601ce03988fa82f711a40e9858308fe17da039c66700e603e40638285127224dc25f83230eba068c26f859711461d343638b430a3e05ec2fc818508360e5c49884010d8501ce063842101f214a40b7859703461cdc49789371146054c2be868b11ce1e5c14380bf0d2a234c0b985c103ba02242ae8072818f19cc1c88665018e176431440c781f2068c39b8909097e227447f88f90932137c3a687570d8e1a640638679977a0c1c47b45af8b5e217a339c28b0cc919b614b88e08ccb199447d46678b5e2192332c391125e24e4330c4950901196e14088e68027022400946299102217a063c8e10dc2227205fc0c7017e047c27545af8c5217642d746298bb22202313caa30bd60882305c2090bd322042d7c8e704fe23ea293cbff0b0911561ae8228856312542f442278b3a089a0dcc30d037109162b7854b0b5d) (q (ReplayFast.packedGroup 6 0x3aa28fc4af172501060208124866711d419945178c022e1a263c327016d13165ef82bf09f1129e1ce84af174229c45be439f88ea0d1c5e2839f026614c404944a38c9e2f7a045c08b06e3128c1b882c089470dac1bb83791445022e5108a28810b022c0428024844b089400b84a1819a1cb2241c0f90b29119e07d84cf09050d4e26b873d073a0d4c234416d81f21654233816d02ce1482112c3050449120e1ce8191091e0fdc283447b81f2135c23d447f81f2135c204847b85ce2eb21c9c0f70e6e135c39e839d07b205b40b38521082e04045be834b072511c607c84d70b2a0e741ec816d02ce1484173840888df0d441e2444f873a113a234c4d7073a03e42ca8471091d119e1268b7c889f2b3c0c882e706ca113a0aac4d1096a0e745d68acf06ca14842a4859107ee0552231c4d508a703ec5a6444f8a4210220e3c6cf0ecd07160e281c703f5100e2ce83d087b70a2c32d43cf8baa0f621dac8a10bea22aa1d9c9290bea256216cc1fd05ee119c16c431391320ba444f428f851e216a018c8f304fa241a00bc01700620c4c3388bda8627005c1878312872f0c340dd43138062089649a829711e100c600b83050061054e14688b6816b0a0447a4031802e054c01880b5039f196c47d40b5844a00c601888e7016a00c449788e70b0212ac185866f121a06c445184cb012a24b427483db076611cc498403184a200c419c40b185c62282018c1ab016219bc1858297053a226c45a88e3119a00c447a82b50d5e239447782e3062500c618588e3035622d40188115177a0b844cf88e4816306c419c40318e0a1c1c59f86c709461b840e78187006202c219cc29705d90c761e78522859b0a2443942c195f62c341b98a2a847f0a8446941d58542219a0a9c30f002d046e4518931027e243205bc0b711f60a8442f40b78516011e1468864802f011c535886f1296257400b80b711e2054c0d788ac816f0c0400b4047802e011c18080b711d615fc0da88690e3e08fa05bc017008e0c0428181b5036615f406c80af0e42075442b40b18f8e043413181ab023622d2057c0b7016202bc44d40b790ae02dc42e423f8366229a0f1c28d10e5011e0f18961036a011c4a688710efe241c3cf86c503661c2445741e3836a21c40f1828d120d011e0d688c880530b8431d4017802e00a40234159852e23ca023c937008e05461458906808f24dc34081588053005c0148047129608fc3cd86990516241404e8927177a0a5c55c8916808f00a400b8151008e0ad416042cb8252113a160c39704a2248426686690d5e197c4a485f10bb60b02023c017056a011a112c29705162382023c01700520544250868b0f361a6402381ab11762dd414b82ca808f1e6c34c828b052e011c47c867911c1011e3c78b3f008e23943b386690d5e23ba023c1b10f361a6437187990d2e1e3c59f82cd030a04d417084cd0cd21abc112865f0b4a08e43c1831d17460b8c0238922863b242c3b38914859b22843b386690d5e22aa0a8c1510d161e6434b828b059a0c7445b885f0e12069c44e431d859a0a845c0885885db0a8442e42cd8d160a8416682b510c50b363c78b3f0ece19444364029802e24d4497802911462dcc43283b5056a24bc318878f167e24743b38651126500a60d88028816b0a64432402990ca0ea414688fa802f005c014895f12720a840d888728053005c014895d03620ce2014c017005202d4432830d02e70a6447340b58052005c0a881730542218c43782cd034e2162014c017005206c449a4029802e00a40d8894a8053068c18c82970d161e3c145829d0f361a6419582e1005206c446382cd124d00a618e85c70362231a00bc017005224e44a788b112c22dcc439828b12120a745ec88de8053005c014893712ba0a8443880b50356232205ac28b120e2e5c1764029816a05cc014892e82e70a84145829d10be216c5cb85c30212216205ac0b5126a24bc45186310f1e05cc1dac1ab117905ce59d879f0d4623ea05ac0b5129605cc1cbc1ab118105ce14588ff172e0a7446b40b5863215f434582970f1e1e643cd828b053a1a5c34c832b05c20c7405a8897113a2e5c44c40b589421c840c280b502e50c7618e81ab01ee003c478431d835624120b9cb3f021a05cc2e38bd9116505ce45b87cd02371bcc0b9842a802f005c08d894b125e06ac0a8c2a110d1046e00b811b12be24e415081ab10e5046e08d8339005215f418c82a1052e215c431885d00f60c1c297411b802e046c0d5895c8237005c08d81ab1159046e08d81ab124d046e318879b0d32046c0a981ab1571046e08d81ab1269046e5de81ab122d005e08d831d002e05441c3c939054221ca0a8c151067324dc0acc2a110e105460a8886316e622820a8c2cd005321945b988a2802f0c740868017063a00a40a88959070e25820a8c15102b222820a8c33912b622c43b386cf0c6100a618e8151005225641c3ca9d125100a62508339124a1f64450891d0afa00a4390878f04d602d459f86f30856056c0034339953a0b34499431d917a232c44b88c90afa0c640a9807b059722d41838c02802f0b2c00b88a1125205660a9830711c9005e0ac8961126e22bc00b80b7060e23ca176c29d11b905660ac8939052e0c1c47a4159821a0562165c15105da19dc23682cb114224a4485863117461e3c2af89228597) (ReplayFast.packedGroup 6 0x2449943af8b02005a1b8c00912910b6622b83708577141416c4199895e0662121c3170485062e27a8016817b0a9423440bb893209a2001c0bd000602ea09ec081075e02ca09cc66b0bad00ee36382ba806f130401d80370926059c33f818b08561bcc09c813d000e1c8a09fc493027e050a1d7c2490f1d050e260814309b9077e09f81de874712f4260898487430c9435d84350c910e062678682865b125c19641f783ee0a1217cc0c3067d0b2e061848884870c9419089d284230f8410841e78f421b443a6824309b9071615181e70ecd02ce260849909ba089c059412985ce0232059c74b167e1bcc3a686c70932138c0c380b302522cfc0bf81718c8a0c940e28170857711fc0c3425d815630043d04249967e2cec121c5510de501ce1718072846b02ac0c3423385460b8c5c542118746137a102c5b705d5080e30b86cb177908065de89cd04fa26e20efc4590815068622d8932833703d45d6419987ea14da0c1c78f0f322cfc34b8199167e190c0bf819b038a0b2a0b8c6f3000e10aa0b7c40d032501ce0af807282d30a8443c40a3918a116c45f403582fe13743a58b3f0e9a0c9432a872b08561bcc0a7856d0a8617cc21b821f006a028c0f440238612008c26d82ff0375059e24b84c2825b0024294894881df0d7445240e788a222f206dc009129205c445540c181de0e8406080a880470c1c011406f893212544534023854a11a45c08022804f0a7414988e680470a94234802305e601ba011c2a508d21cf4011859f035203dc2f684db01b6039c1858677004e27dc47482971259039e2f6830b0cee18ec55d827281b7115c096859f0352068c06d84bd09b60c2c33b84f50a0613743a68b4301ce0e041ef8b20825b0a94234859f025a008a0a1cb6f0e9904b6257835281bb136c1828311037d036e004806d857224ca011c307054a11a42cf80f70046002426d861b04e615540d1873d0352169c03682f90b861dcc0bc80db01ba04b428385e3057a08cc092406d97021cf4139806d05a22aec102830b0cee18e4216863a81cf23ac4a6841f114d035e14b885c811f121432c4023854a11a42d68b79054a11a426d80230612164407b82f3040613f439e8167069a148428d825c80470a94234802300df0be40364023860e0c24152846901ce0bfc26d81bf00de035c0478023046a2d7c15e408f854a11a407b808e81af159c15285af08d1023e06483ae80df039c152846909b616b417f81bf01ee0c2c4bd81df02d205bc320863908ae11e42f8808f0762158c12380ab018218440ff80250286068406b84bb026a13743a686c7030601bc10888b08287115c0ab8201097a050c21e4201926608444ad416f8616178c298816f0402184431f8479011e0aec124416f848e090c091808f180905a607b8abf02de05a427585210a35077e04481de81cf0c2418385ad054a11a42d085c10e7a039c223817901ba0fb2223c0f702de2b4a073c6410c72111c2ba817901cd170615284690b4217ac2d7c5e30a0e30321f6c3ed0579039e06e80e68b5b0a942348b53054a11a42cf81a909b60f1433b45a5824619f4022c0c90089168e472861711e9168626d85908b3f136c184859185fe06fa2c1c89911ae1b84466425184a224ba2c0c3df07d621a22b1c2010ac6091a298c0e10a610f1625a835387260d4a022c045078915d628285010c21157e4a7801d1161157654e891e88df125c24c88ae81eb12bc1ce80f501e2148423780248a6f13546324535917a1d9c48e452f852e23b2294c921153a253a293c91d052e2392286c07512b1134e14088ee899f2d0c06344c792aa11741ae89428987062c0c2446985fe11a2241c4c10d761adc26e8b6b059511fe055833e814b029401244718926089a201c57f0805113e24c832109821adc35d84dd00b2038c3a68b43083e06320aac4cf096a05542274469801a0c242fd43c3851624ca1a2c28b117906f61ef81bc865b16dc2de83d0859701641658184851b23dc17f828c85e30d74303428d91f60c1c336425d810a04920e4c3450f3a1aea023c4970926276a006c04711ee0bfc023800d11f5011e0e481a9008e003448641c9808e0a3443041198e9a0a12023c047060e06a41ed40eb8e060462037c97512ce25c44b9808116d20a12034c49707d6097426f85770e9a1b6446c404785fe011a028c75f11d9004e009889a808f0034023404188b222a2014c1a91271007622b845b090e2512006c00d051623da006c28b098e003400e81a31139007600488ff120612f4067830711c1003626381a30516227414584c7001a00a408c848302ae00744808903065a1cc439c40298052007402080f909ae11ec2418bad0aa601bc0b38b4b0a4204cc343834b0a19010607c84d7175a165c4e7849905e100a62f684af09320c9c26d80f909ae0e7423d82bf08fe11c45d683c30616154c30880ab139e180c33b8ab3081a00a200ec90108b2240a006c28b098e0034075806909a6068c07c8bad06ba014438184830a820d8c1b281c90e4e0b5c3038627154614842c88041025a0c1c0928535057a18cc00e82971319010602080dc801b068c234832709b60032234c4d301f22eb41ae8597139e1264381860705e3195448441718dc223ba028c48306ba01420b6c29711350466257816d08d103ae39b81190986183c0b882df05e2))) (q (ReplayFast.packedGroup 6 0x71403780cb03320c44097c4d501ea04ba0ccc02b038a136c28a831113de0e8c03784dd0e961d3459f8b43096e032c26a840516fa15dc1868a71178e10640cc41c5838a176401586ad0c1507160158337097a219418681c5038f017447341c58056066e1888936817f02fc497419993c6261a08cc6c70231062e015828282bf00ac2fd414b88c601ba015cb91060a00aa034c8ab090e24fa015c301029606940a5815f00562274470875f0352217a015c14b0352052c006815f09b20a0444d885d17462dcc47688eb049a1c0c01582c9097a01a20afc14b11e60a640d48870829719ac26a8bc10be21e1412a80230332057c0a588e3123222e448a818b1215052e0bb814b050222d20a5c14b0502015c0d7885c82bf008c237815f113e238c48c88b90fa6245413f84c10642113c04084590305066645b890711f2240c470818b838e02020afc15f119222d445d88970c86092c151831b010205f43c8415f82ee052c14088ef113623943b38bc9059d052e19088f312b224a4125815f13ea052a0bdc02310c105b625e849e815b02b45bd89c682af12bc5a3836307e211ac0ec85130b25052e0bf81c480170484005413986a606ea097c4a70332066a049c1a30126008c09c8093001a008c44f812f123212f40378463181a246c2cb83190176025c2de87a1168601fa09cc1a9121904be049800d078a01ba049c1a3025e01cc049806f035203ac0ef88a2825f01cc037846300e6024c03780eb03ee044e145890080e7068c049864700de06a426b8c0d0aa607dc03988a31262131447384a70afe044a039c09300de07dc60685530b2e10bc097873d169601cc175833512ad01ce39e8157035222a403984af072504be0fb8647097a01bc1d380e9062a102c17581d112ae157c0a54093812601bc09784630352241c1458936825f155c0374093834606a4217806f012624dc4b0846f0632080c1458929120e30341c98597095e2fa432a4093812624e403784b5061e23d413e83531211024e03784b5054a10bc097845708b604e45f6892d0bce024a09cc06f096a12f418c8c0d06a611ec2cb840b0812105424c825c825f01bc25a812f11461264113835311f504be03784b5063230341a985970716102a049c093068e1d84064812f084504b6055833f128503de22b8487014503a6484889d05d6241a039c8a3116208cc450406f80de130407480f700e604b40bd812d025601cc09c8b9111fd04e60958073025a008c48880e9129a19ac0fb89470fd201bc086844f08ae13543c28139178224841708bce825b04ac074807300de1304335807509821d0c3c2874b047a24a2095c06f025603a426080f6825703a403784c10bfe01cc09581af00e603a4037810d02da2534453813d15cd04ae074806f098217fc039806f01d213041f0812b035e0cb2095c06f01d2062c08682b10fd225342ce86a3080626243d0815d040e0e82074c30500e5027622c822680e701cc0378195076224bc26087430e962cfc29a8075126e0b140744073804601bc260812d00e6244403a891880e704b4095806f01d2130407b807304a20274490425180de130409680f700e6094403a892884a304ac04e80e8825b008c09682a884870c3c471412d84a201bc26083df0e860f7424a806f02560c5c260856509be037c3ab86990dc60ba40968297061e2392096c30f0b86095a095c12b00de13041f6412b801210dc01180e900de0c3c15384c100e604ac188840a8257130421c827d058a2392074c06f098203a44a7893900ea1112074c0e900de1304096812b125d04b6074802300de130400482b90316090c4888949025a0cec382874b0dc61374174845b04ed0cee12485c705c211f215cc24304a30c3c1284243848603a2154c30f054f0a5c471424380de05b6260812b8e861e7c3a54111953a092423e8297084103a619d806f04860e6409582b1092a0da403784c1021a0a343e683df0e860a5c2b2875d0e521d2c3a687510b6616642cd85b5167e092427080e908f901be0888009118a12f4460806f00ea0c144644111835201ba07bc0090a1a0dc2037c00900de03dc46088c5097a01d418888c881ef068c03740cf926207dc49b406f89b606ec0118009054e01bc4868911122a0a5c25e88e300ea0c3c48c406f80de24bc1d888a3097a01d40678937061e239a037c00900de0ae403780f704a205b425e8743019e1d343ab86c70d322ef4472829d0222160a07bc06f02da03dc12884bd0e861d2c3a68b3b0d8e1b842d185c3088501be5c0861b0b2e01bc00482a906e20f1c4ad42a9885a186c2cb806f097a0c3c15483df180e01d44b0442d8012229c45584bd00ea0c3c45742a7885a073c2168009054e102c21684bd07b610e647f80cf11c110b6216892f076212f403a830f126d10b6004842d086f0a2c481442d897a0c3c1f6440b851622721f6c28b07c323fc03a8906873324bc15888fa86d3002448182b106e10cee12f8908865b229c44e82b111610aa64a782eb12990a9e269890283bf077c498425f851624e207ac4d5033203d45d685a9098907c60be81f100b61b143c7865709c507c615382a9089107463a6876d0ead016e191864500b506765e58bb481d3191402c817f086e056c2f981f1073203a4358819d08720da40f2833b03a20aa412f4269892e130419682688763) (q (ReplayFast.packedGroup 6 0x7401481af154e01a4186805b0a5d01a601180cf121900c6018873a80c70a5c474405b850a00c6088874a805300ac00e81af12720a5c18688f4803b0c0c43285d901ad003618680d680071c0c4ac4001803a12fc0008003005200340d480310bb223840a4889c806300040d48030801b000c00682a111f50036014801d097e000c000800d00b6018c43a8887111a081405d4063801a00ac0378c0d11f6165c074405b8006000402d809310bd016e0018001006201bc07c8155120500c6001885e805300040d28001034602da00ec113000700c4014801d00060c142378490807722bc5bd8954806300a400e8003097e000400681a90d1e215c01d80310e060c1443883430e9a088c26e403b90ae1a3c152856900d20612014c01d09b6282c00e800306460004006802b005200ec02d8073181a165c04b87a116861a0c03182eb0815018e49987031261016e000800d00060074014803b0646215c4328ba303a2163443584570e06087201dc497064612fc015812b10d2215c43281f902fa07c402d823b055a05d2014c00100520a2c006802b10ca24dc03980f902aa24ca014c02b025600c200ec001034a00740018063003a0a240cd401d8002069400081a305162192001c02b0006078c01580290001000e01d802b0002003403f800311622e8c4ab84af062a074404e895b003a1ce204ec001001a0a9401583f10bf211ac38386d709de0caa03fc02b12c2000412f802b061e23d413f81a910e500ee001803a808f04645bd403b807600ac09580091162253c439816d042100ee0158499092a25e2001c0010056068c1668181032a00ac5b34001800222dc01d8001000602f4037807f013a232402388970e06125c03780f7044d011e0018001008d02761458305117901fe46188b9008e027444b40698d8a2cec2724047835e0d1201dc03d0003000c000803b008e01fc44e8069092e01bc0868703120604f402a88e11686128a03fc1af04d223ea023c03b0002000c4838047113a01a424c806f021a128438188e11206015436380b3030a061c22b845b026a02ac5c188fc80d30a34480815f027e0bc44814047835e23ec03784a10cd900ee0898001800600ec03f80c7017a01bc023870307fe125c321832102fe01bc034805500022d0c0a784830666116c48740698302125c037810d0fe6113c240845707ca01a2023c0bd021a011c48987d3006d011e24b8ba30002254424083e5008d031e03f803b000602f406340f58e0622aa063c49701ea031c000812d115612041ae83e5114904b603781af0e060f0a08bcb430c9a101207ac89f051606bc48640c7892e000406388a9070222aa063c06f092e06bc202857708322d0c13580c701e9000603783a7021a000203fc03b000602f403f806f021a00ac48d87ff1746113c4ab801d016b1c0c4ad407f800600ac45881af04bd00ee0018117016a01fc096849900de1c0c272848107ca1e8401d893e825b126403780550d8e04bc24083e5025a061a097c06f09320154363818701560cfc097845b060a0a2c496412f8932089a03fc0bd00fe04bc24c895912aa24645d280c6825f01bc05e812f02aa037c21586d50f4a1a8a097c951122a02762728ab516f501fe24c807f013a057c1828954813b027448940b5800601bc0158961094202d208bc117000601bc45784a10502226a08bc003051601bc0d7893709720f6a07ac4db13da1454238407f851610bc26d851508e224c202bc0f51171015626081e6808f0d7449e403580561264249897c800700d40018152807b00ac465403590b2000e0118057007a000c03f803504ce0b243818325008e0fac3ae85970f2a159201ac00307d6015c322803d00fe0e9c2608267120e125c02a84df0af61d2c124803480af044c01ec0030efe000c02b803c81c700ac458403d8056136c13289608007217c43080eb00fe000c43684c10cfe1e941c7803d09261c0c436835d04520594449403d844e00f4381886c807b1154436400381d601fc1d3811710e2000624b81f70c8a0c84260817f0cfe16742018481044e1e843d187a5167626241e883e5086a10c45a1814f02ba056c1d0857b0af216e40fa841b01c607b40f485d1031a0bf4194816b0e2a087c001833d056e09b40f781e500020ab4155803c822f0c3c42e827d060a2192075c02b10e501fe260800900fe03ac14681bd022e190c32384970592137c3a5874d1686106c20c85d3025e092403a8034825f00ac03a89d8822f044c47f83cd0056241c188832c822700ac48440eb8efe045c015894e80ff217c018c02b10e60ac4434402b804601fc0a5802b00620a84430402b805600c4486407f80620a341458031005602f448640318062052c0c5403182a200c45d1812f031601bc03f80eb022500c603f8031081505460c5806f00fe155c0a8418b8062062a03fc0310056136c0df80310056228c097809312660e4449b8ba300fe24c20afc459027d04be018815e81eb2e8c461407f80de00ac23180f5039d00c609780310c8e071403784b70196066423184d5080a2df42bb830d14e201fc0ec8bc70f36181434c8200825f00c432381c500de032c097803103ee0664186852e806307140378199061a118c1888030838b176419c81998332181426881c500de0c4418681d9896e032c2028b7d14e2198a0ccc1c50346) (ReplayFast.packedGroup 6 0xa4086893f0126028c034813d125a00ee18088e8805300ac607400b8012000c5d1803500de00040158957097e002c4a880fb06ba064449e859700420bac47683011261002e01a802b0012000c5d18957021a0074049805702ce04f413480c68007002401a8013000e01bc014800b1286116c001400b80de00a40018499005200ac4b0806f0126002c4644029898e2fa2004c007006a007403780090052229422d80f4805301bc00e849d11320cfc066803a801300744548009005100d60098007007a0104023805500b600d416485d9093212fc02884af0bf21d3416340519746014201ac45b097e115c02e8035090e1d7c474405d88b6115c02e848705420c04496405d885e136c15083010a29016e0238007002600f40208055174612fc02d85d905922e8c435885d07560084433405b88ae10bc5fb848710d5015643884bf02920a844798301126d011e01e84bf0026033c04b85d9003a017444d4041807a004c0208047079a12fc00e83af03d60a8418080be808f004c01e8041008e12fc03a8868808f25341e68870808312fc00e88af00ea229a01ec01300aa036c07585d900561d7c47a400b8492002c19f4013860a004a01dc293113500d622c88ed029221aa014c0411155004e02d806f096a007400084db0271002e3628234801311740774007800200240058007005212fc009849909ba1d34363818716f602ac01a803d00760c7c32a85970c3602b201ec4bf093213743a686c716f62d0c037802b007a01fc5b6807309e624c428f8932806b0c1401a403b835222ea01ac013093200a425f84dd0e9a1b1c0c2813516f61d5c34c874b1676002c01a8617177a24c41728932806b0c3c2934013800e002400980090016001c0148035097e011c18f801d115e00ec4514047897e00744b6896b063200ee05880e4806b01bc25a8001003a0d4c44b402980aa00d4004806f005625845d18029016a255a01ac009000e01bc25a800100560d4c465400780120434003803b006a0c9400e800108de195434486ba807713040bf800104c612640a184dd027604dc3a5874d0076300201ac009000e002c00e88a10166007454e88ab098214ec023856b1151001e00580090982043400082630056015424c814309ba04ec09b874d0ffe2f9c36386bb0d6e001c0c3400b801204340008263001612fc01a817d093213743a5874d0d8e061c0c28b7b015604ec09b803b00da02740d480ad80de230c46484af1596113204ec00104c604340be84990e961d343638187030a04ec09b803b005601fc0398411126607044ac407f917a0704464406d8002098c004810d001612fc01a817d093213743a5874d0d8e061c0c2813b026e00ec1878305000200ac0738073082201b201dcb3f02e100d6004803b006a004e00e8012806b00ec01a800b097e007417a85c70e9611bc26e403b806a002c00e846f017900d6004806f0016007401a88a9007603d2023c70300dd00ee00e8001061e226c0498897172e0a4c44c403580160074249807f0159004e0d488968017002402a800b002601bc0158961016a00a6015873901261d344658b4303e6107c49c830111e9004e02a80130011002e005800900aa004c037802b0169002e004805500de12d418784990e721d343638187015600ac47a842f00de000407d8b7d024a094c0b0800a80270004023802b12ae256c09f84111195002601a80dd0026002425f803b093213743a5874d16761b1c04e85d9015e0b2401484af0bf102be01586170b461b04431409d897e21c435f85d911e500f649b892905c613ca01dc009097e00d406e80cf092e13743a686c700760b243818028807703740098009019e125c25f84dd0e962cec00e809c801300d406e801d00aa126406d85d900760b2400483f108d612bc2ee874d09ba13040ab803c8027037401a801d00b6004c24c80e3097e13743a686c71686061c0c280ab026a03a42ec844d16fe2d2405785770b9e03dc35f88eb07961d840b088e907ce001207bcb4301022172074c4bf10e21afc18088f281c700d406e80130932036c2ec803b059200241f8846b095e1b5c2ee87710079036e01589608027016c06d8301012e007400940db81ba033e00e88ae817b01fc451403b805612f443986bf11e900d600e80dd12f600d425f84dd0e9a1d5c3638699017a06145bd803b0ad22db43b18115018f23b4180811a817b007406e8035115200744bd84bf09ba1d34363860d007500d606e8055006a0e6c3cd802b09da2582059c01d015b0c14451409d8c2e228204bc01d10ad01fe18c801d000211f432a83130b2e1aa2023c02b008d016e00e8282806b176400e8035005602b44394055803a038a023c04712ad00a600e85d901b5007600e810d00520c3419c4029803a00a425f8311061a0c0c0e3893680630a5414d88cc80530074015830d08010076000801d006200a403784b70196068c2a48467118900a602d8055062200c4014801d00de09a4001405b805201541888031003a2a9c18c806f04d225644aa835d039211740344055862200c4014801d00de06bc49b89330e06008c486893109621832018c01d035e024c01888bd052e0c3445a403186220074014806f0196016c02a830d073e01a422d8031092e0562034c26912850156188801d005206bc0378937092e045c02a405b8622)))) (q (q (ReplayFast.packedGroup 6 0x23629c804f06b6104c041c25b024d01860018041004201540418061080e2aba030c083000601042658539009e2fd4010838309d20154028850f0ade1b4c0308131065e165443281b710be09f4186885c8107000c02084cb0a72013c5fa80510ab601c41ad80830ae61b4c1fa8025015209640c780d8810708841f9809880ab0144001804f0a72015400b855b06ae01c41e081250a36010401284cb03260fec2c2875480ab014400185390ab60d5c04180410002049400b8055019a06ec17f8160810714e4027823700a202745fa84cb01060c741ad4083899614e40278bf500420e0c274823701da07f404e807100aa0d743a48507000e0fec1978521159a040c0db4055861a0c240b0405180aa14e4027800304e2020c02884fb095a156c110810701f60fec00380408107015402884fb009e14e42ad83570eee0ef4084820b0dd6041c031816105fe0c240db405580420d740288539009e08dc27d80550ab601c4105808301e20094031816105fe02260e783db0cd9020e0278539046e03b401082310006014427d80550ab6082c1c180710106007c2e583fd0b9218f2041c041004a042c03181ad041101561de83d70139000e00b80030612000c0278539061a049a001c04f004214e42ad835700aa020c0b0800317ea132c1c184e9021e043419781b7021217a2041c04f0a72156c1ab8055046e020c12d808e8107043c1eb83d503260272031c3fb04f101560768539009e156c1ab8231046e0a8414c805503b60bfc4734055809e14e412c812680a300841a38016809b10fc1b3403b8112020c012400b80160e5400740378252141c04640098bc2002200ec29700fd003e007892d006e0074452805110ce0c144a18763007500de3628b3f006e0c140318055003a229400b893f12861d9c48f81c30099018e02a81ad117d00de02a8675006e0152028c1b500a9007602a81b3125a003e007801d0aae005a00ec01705160144452800f003a01544ea80630a9a1c1c05a83071395007600e824f169e015400784cd08a6005a00ec2a1001e015400e81b110cd007602a83e3003902d602a8bbd0169007605c80bf0e0e031c3408883017a01545de801c817f229405f80c78d02225205fc68116860154345854d112102e65c0800e816b0ad448f400f801e2512057c0af081200643aa400f802e014445280b5001e0154150888906aa21da05ac00f016a02e436287050f1e0a8414b86e3112a220c5a88b49056602f6183888e8173151402a40b5801e0a8414b830f110501460c08055061a02e2007c017052e014402a84a909960e74007897f002603342c5828b130203ec37585230b49003e1ce8055099612a414b80b5063215140e1828b0e0a0cac170829d017a03ec060800f06ca2b3c2908025008a1baa05ec9d5094226ca007c00f132227142e1855c801f0c3c007855d13e502d605a8054809b013402a40bb88e610a205cc29712d206c45a7401d923e22fc00e81d5016b06c4452401d83aa0c5c14b817f021a23a414588fd060e243c00e82e9056a23545cb8944816716fc59b408b8cd6022a039c4a5080602ca034c32f036a022a003c4a9073a001a02dc4b7002d015e0408041000300040d4806e8003000426b81a300ae186c2d5805b002e0c1c2628069174601ca02bc07f052e06a403640018002015a059c59d0d46262431682170f4101ee0028213042a284a03ac441131d00de01b801680df01b41458074807b0a0414b803c80a306ac02a404d856a2512023c047061623ca023c0b51136011c0d181a701020142023c8b5016a226c14580b3053a01340d8807b028a011a026c1b100de2a7402640b3864e0cdc54e83270542182c059814510fd02d605a80b9116a0a2c179829d0176051447040bb8b8e1b143c78b510e461a2c5a486f1026a02ac4c985cf0aee0af40768132817323bc4728a9d116902d617681ab00fd02ce14e816880c31da403040b1873a132c17383d8815f12a424d87488033006420b40ad8a021422051c4a90a8d028613e8074813b0b4c23285b70b7e2cd204bcaa104322832049c0cd026613c4130400180020892045c00117b502060008a6a80ff0004478407b800226d203ac001120901ce000895280df00044e4406d800224d2034c001122d0176000895e80b7000445640578002257202ac001128101460008884809b00044dd404780022662020c00110dd00f600089d0806f11b43a9403581f606da015c3190a4900a65dc804d081d008e255866f09d1005e000801680432d8c1f784f0803b129432186e3156605d403d87050e0e15e42be86c716a204ec15681fb014202e4353828b0ddd004e06687488017022c16c800b05820dbc580400b86f62be2004c6010b99001e265848e80072b5c000c023002600240d48007097e0004004800b0026000c049890d122a02ec1f2835d121d0006004801300de000c00083c51231002600384bf0012002c24c8013021a000c3e988b9064a0c1448c80370602060c04088e2801300740018009121a09a445c401d80062464154890c802717640058013003a000c3af88e2803b000c0bd40138016001c25f8003123205ec0a482428017000c00e889e801300ac48d40078056246c001c009000600d40378013000e115c00584870e0600ac0b68029007a116c1f28021017623bc18081a0807b) (q (ReplayFast.packedGroup 6 0x105c2858501010a027c10540cd80be0022065c3b9136103261a6817680db01b4003804b06b2141428080c589160ff205ccbd301090136035804c8127078405c401d833e13ec06280930039028e051801c811f023c00e40a18142007205dc0bb0039007e00f801c800f001c00e40c7875a0072058c0b10039008e011801c805300a400e40c1881e007205ac355003902a621d801c813b065c00e408b829a0072044c545003902163aa801c81071d4c00e406d8e920072034c4c90039018e239801c80bf11b400e405989960072029c477003901460d6801c805f19d400e402d89d20072013c4a90039006e03683408027007400b801b00261d5403f8069004e0d7c254811f0a9203c40358b7d0696009404e84cb0326018c0444027803a005c25480130eaa006c08f8b7d024201ac03f8069013a132c086802703260224028802d0b6e16fc5948061147900b605a802d15be2c640178a2a80a3156c2ef8460805b16d45888055145d009e00e8017073a132c254805f0882007400b8351002a263c0034013803a005c04187490246007400b80830e92004c07d808480270074041805100a6005c00984a90a8e0e7400d810d0aa606d42738c110112009c036808b14e62a545198b21000a01640164053803a005c3a480130952151c1ce801b036a047c04480270116014c2de85bf147601845934053821a29bc0028053162e28b402a8b0e80a716ec0298a2a8117007426584f10a72148a028c01d002e020c3a484a90a8e0d240da83610a42001c1fd850700a1020e00e80170952020c2a48b7d0dd2154c1ab4083803a020c00b801b078200ec1eb808508da11841394085803a06d40284083803a005c00d83c108ee00ea039c01d0996141c288819c8077048c005401b803a005c039803b09960e7403f808500360e341c286eb014614ac2c2801d09522fec290403b803a020c00b8073018212a404587530b4e17bc31286330c3202a42b38507176a00ec37580c9019a148429681ff0a8e09045f98413024d022e325807280ff01fc00e408380e6005c03ec01d095203ec3aa854b071202a423680f306cd01ce00e8017095201cc03e801908ee11cc32982450a8e1d240648bf280fb007400b807309961ccc0348669048a004c0444073803a01a400b84a900e61d542a785d5023e102400383f709f20222039c017003a1d541c2811f171d017e0b7867a80a3005c0668088808b01ac022805100be01f45188073147d01f6041807d1635014600e839d099612a404580c700a22c6c03080cb1655014600e839d099612a402a80511626032e220842717a1031e00e808b146228fc0238007146e10342368bd0811700741ce84a9002a0d440458a31147e011c0038075146d022e00e839d0952022c58d800700c201d4595408b803a0e74254805500a22c4c03a800680bf2c1c512805115f9011600e839d0952017c022803f03ba2e3a042c0fb018202140458124806300c442e828f10c902ce273801c815f005c04acb8f003901760d9801d80ba007202bc20f0456072a00ec057072e0072043c45f00221562037c6fb08ea021c037408d853a0232049c4a9083901de1ce801680a7014c016c02d09fe01da045c3610a4101fe07d875480432cb40288b14801f003c5828b1500fa28e2007c00f15fe0184513400f8042003c519406f823a0be2004c0690012005c0d98675099619742548095036a01bc00f80af060a058c1fe8006803f007c00a80d480df06b40da804080bb015c02e80690371017603f806900b900d6084803480db16f40594043861a06da01ec44108c1006602180c7007a0ea400c81b5011200642668669002e197420380930b0e162c11c853e80330064020c30d060206da00cc0170c1606cc1db8669080e12a4000801904dd00f6021806f00fe0104045803c808301fc020801d803a01b2020c0691722010414a806c80df010c0048681060201ba063c04300ae2e040d581ad016d006600c854880bb0a640204043818e24e402e80cb11ea033c086828b0085033e06383868087010c48440cb818e0a5c49c40c7860223d402e80c700ba06cc458875f060a2582063c1b510e5010e00b84a910e60334021812509960e741d6854917ae0f642d584c4808703ec439403985ee170c01c81fd01fa2e74021856109f102fe19c817310c902f614f823e81730abc54240318062234c14888e6816b29744fe805514bd02a629e85b10a8d02863198752813301945fc408f833e10940248b70811b023443d8287110d023614f84b2801f0dcc007408386ea003a040c3e9001d01f61b7800e80e70db4007406186f2003a02ac37d001d01461bd800e808f0ddc00740398a1e0aea010c36b001d0006328805706fe1ab4000802104aa0e5a010c02104aa01b2010c0a100fd002604080408007005c004804f00a214e42ad83570042049402a800300e208dc06580cd0a420f040b0809d05fe00e41fc81310a821654185804711f61f7c45188bd126e01cc49c4047852e011c47a403987a62f82004c04f00a214e42ad83570042049403882370442002400b8521077e0fec24783d307820272004c55b0a720884027805106ae00840928055007212341dd800906b5008602a80510006013c010855b00e208dc29c8041099601843aa835b013a0f642b88221074a023403e81470105) (ReplayFast.packedGroup 5 0x3a01ac013036d00ce319802a80430fec003401f80ca035400b400f8036003c00f802100662c740308a40806701540238a328043003c00f80211471007e00f8069011600b40138bb0803f020c043401d804e088427c8032800708340018045006a00ec29e801d002201ac1b08085003e00fc009803d143500fe01a801d00d602140088361003e00c41b2834f00d900f62838331008100c62998584803f016428282bf06b100760098045041a00d429e801f0692001c00e83fb000600ec50d83310082141c13a401d806a083429e801f000600ec1a58347004a00f41e0801d006100f601a8045041a14f400f834b004a000c01d8a1b0662040401e803f0bca010a020c20d011900fe106827a807b03c4092401f806a0e7402c8027007a018c220801e807b01140038003041a00d401d8a1b073a004c50a8331086600f401f8061141a013c04784f1061a0fd42f281b6807f2b7c10c821a807b2854023822f043500ee03280a6806b009c1068b7d013200d402280b3001500d610680410146000c2a7803b0a320e3402b403180f610cc2df80968007004c001820d0ab600d40a082d10e7a06dc186803080070834038803f014e00d401d800300b2009c01e82ef005900f601f839d004e0e0c01e403f841a009c038803500762df400d8bf9001500ee31b80a0806b083401d853d041a00ec01380a316fa001c01f801b0a562e9c0a0807100b2009c0168619004600bc02480c3036e00d404280e117a6163c2f2404982620b6a01fc0a30a56009c5be814100e201fc29083fb0b0900ee106800300e2009c11680a716fa00fc048802700e2029c5be803f00f200ea001c0030081011600d80828083028c02480948057006c04180168047006c011401f804e01b40c9867b019600540088074803701f431a86230c6e014c02f80630032007c329801300120cdc00b82e1009a010418680b5000e006c0588067008a04142fa8461131e005406082df01560ecc1da802b12390136003801b02c602b4062401f8032194c00b80270026017c004807d0c5e014c031830f013a0c440db801f000e02d41fe80b10a16013203ec017013e0334029805f015e028c06380b90aae0c44122807d016a06da05cc0af002e027c051852b00be014c063854b0ade025430f862b019a02e45e9858f09f2034c5da81b7000e03fc16180b50251031e1ce8059079d02e60518095018e047c05c40af80a6017c0578461048e033400980d900a6017c05784611435036605e885a815f0194029851d013e02ba06ac2d50129024e0498588813f017c031805303ae027c00880cf8cf601b204fc05f00c6014c0eb802706ce))) (q (ReplayFast.packedGroup 4 0x142f886130c92037c1ec84a70a0e06241a780ba800b000c46982f705ba01bc0644001802e002402e805b002212341f883f900b2016c1ae830906ca000406182cb012a00a402781d3000a003c486401180b23192005c00b0069003600b800d00260074008832706ba02d405b401d8026004406b800d00260044001828b10b6004c42f8015816a042439e803902f201645d685ab0b4e0e74013836109ee008403984f90692028a006c01300220c9c0db8013001a0046009800b10c9003e0e68092801700bc015400980b2008a000c0010012006c00b8027015200cc007800b00b20e74011848f002200541a783f5005a009400f801d083900b60098059002e0e7400d8033001e002c013848f000200541a7800900d6148c05b401f80b2105c01d8bac802b033c008c01500220d444c7401d8026016406082bf07ea00dc03580ff06ce06dc18680ac801f004c0ee801e8003004c007801b00ee01a400082fb002e009c186802d036e187416b848f07ee009c1b183650bca13e406883c8801f004c00082fb017d001e49b857f11cd0006007802f0066005c00980690036009c04d800b00020d94003870306c60fe41fb844b003a00c420480c3009606dc1ac873d17fd0076009839d004e002c1ec803b0a92007405f403b80960292007c0130136) (q (ReplayFast.packedGroup 2 0xe150800c8003002c02e88bd0016000400c800d00ba1dfc47d40018016017400080170032003402c80230102000c044878f11a60c3403780068003004c005805d0032000419b8a9d123a002c02e801900020c3400b800901121e3c0028007926e001c3c08930800b0164009801b01060e74004805d0a2e) (ReplayFast.packedGroup 1 0x2e00040018051016a0d7400280150011001600080510009000e0008051000d00060018000801302f40064007802602da002c013017d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21970 : (runProg 6 (evenMask 217) (s21970,get4 s21970 0) p21970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h88 h94 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s21970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4118 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z6740 u104 104),Z969,Z969⟩,Z2146,(R u124 Z3029 124)⟩,⟨⟨(R Z167 u12 12),Z4802,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z7240 u104 104),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u45 Z2312 45),Z3321⟩,⟨⟨(R u103 Z342 103),(R (R Z4972 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z7748,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2506 113),Z3595⟩,⟨⟨Z671,Z5225,Z671,Z671⟩,(R Z1840 u35 35),(R u56 Z2750 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),Z6841,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2182,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z200 1),(R (R Z4909 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z7495,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R u45 Z2337 45),Z3355⟩,⟨⟨(R u80 Z384 80),(R (R Z4993 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1567 29),(R (R Z7811 u64 64) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2529 49),Z3665⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5352,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R u109 Z1906 109),Z2805,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),(R Z6873 u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u99 Z2220 99),(R u124 Z3104 124)⟩,⟨⟨Z277,(R (R Z4928 u12 12) u76 76),Z277,Z277⟩,⟨Z1366,(R Z7543 u104 104),Z1366,Z1366⟩,(R u45 Z2386 45),Z3427⟩,⟨⟨(R Z481 u12 12),(R (R Z5016 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1735,(R u49 Z2579 49),Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5457,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1969,(R (R u56 Z2861 56) u64 64),(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4738 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z7011 u104 104),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R (R Z2266 u12 12) u60 60),(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z308,(R (R Z4952 u12 12) u76 76),Z308,Z308⟩,⟨Z1413,(R (R Z7611 u64 64) u104 104),Z1413,Z1413⟩,(R (R Z2460 u16 16) u64 64),Z3496⟩,⟨⟨(R Z533 u12 12),(R (R Z5056 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u103 (R u99 Z1798 99) 103),(R u124 Z2663 124),Z3780⟩,⟨⟨Z924,Z5598,Z924,Z924⟩,Z2045,(R u124 Z2975 124),(R (R Z4078 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z6795,Z986,Z986⟩,Z2156,(R u124 Z3033 124)⟩,⟨⟨Z179,Z4816,Z179,Z179⟩,⟨(R u24 Z1209 24),(R Z7277 u64 64),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 Z2318 109),Z3326⟩,⟨⟨(R u103 Z346 103),(R (R Z4978 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7762 u64 64),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2511 113),Z3616⟩,⟨⟨(R u80 Z708 80),Z5267,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u99 Z1852 99),Z2777,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z6856 u104 104),Z1005,Z1005⟩,Z2186,(R u124 Z3091 124)⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z4914 u12 12) u76 76),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1311,Z7515,Z1311,Z1311⟩,(R u109 Z2357 109),Z3373⟩,⟨⟨(R u1 Z408 1),(R (R Z5000 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1611 24),Z7819,(R u24 Z1611 24),(R u24 Z1611 24)⟩,Z2548,Z3675⟩,⟨⟨(R u80 Z811 80),Z5375,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1937,(R u103 Z2830 103),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4587,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R Z6893 u104 104),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u99 Z2229 99),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z286,(R (R Z4935 u12 12) u76 76),Z286,Z286⟩,⟨Z1376,(R Z7551 u64 64),Z1376,Z1376⟩,(R u109 Z2409 109),Z3455⟩,⟨⟨Z503,(R (R Z5023 u12 12) u76 76),Z503,Z503⟩,Z1750,(R Z2600 u35 35),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1974 u104 104),(R u113 Z2927 113),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4742 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R Z7087 u104 104),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2270,(R u124 Z3296 124)⟩,⟨⟨(R Z323 u39 39),(R (R Z4956 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1424,Z7690,Z1424,Z1424⟩,(R Z2482 u104 104),Z3503⟩,⟨⟨Z551,Z5092,Z551,Z551⟩,Z1818,(R u124 Z2674 124),Z3797⟩,⟨⟨Z934,Z5715,Z934,Z934⟩,(R u56 Z2049 56),(R u124 Z2986 124),(R (R Z4085 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4183,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z6807,Z991,Z991⟩,Z2171,Z3051⟩,⟨⟨(R Z188 u76 76),Z4859,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1213 24),(R Z7352 u64 64),(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2329,Z3331⟩,⟨⟨Z357,(R (R Z4982 u12 12) u76 76),Z357,Z357⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7799 u104 104),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2517 113),Z3632⟩,⟨⟨(R u94 (R u80 Z713 80) 94),Z5317,(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,Z1860,(R Z2782 u120 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R Z6861 u104 104),Z1017,Z1017⟩,Z2193,(R u124 Z3095 124)⟩,⟨⟨Z263,(R (R Z4920 u12 12) u76 76),Z263,Z263⟩,⟨Z1322,Z7524,Z1322,Z1322⟩,(R u109 Z2361 109),Z3384⟩,⟨⟨(R u65 Z447 65),(R (R Z5005 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u80 Z1651 80),(R Z7829 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨(R u80 Z818 80),Z5420,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1946,(R u56 Z2843 56),Z4002⟩⟩,⟨⟨⟨Z88,Z4687,Z88,Z88⟩,⟨(R u24 Z1099 24),Z6953,(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2234,(R Z3205 u125 125)⟩,⟨⟨Z292,(R (R Z4939 u12 12) u76 76),Z292,Z292⟩,⟨Z1394,Z7555,Z1394,Z1394⟩,(R u109 Z2420 109),Z3462⟩,⟨⟨(R Z509 u76 76),(R (R Z5036 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1756,(R u113 Z2605 113),Z3761⟩,⟨⟨Z903,Z5537,Z903,Z903⟩,(R u103 (R u99 Z2016 99) 103),Z2953,(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4749 u12 12) u76 76),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1193,(R Z7147 u104 104),Z1193,Z1193⟩,Z2279,(R u124 Z3303 124)⟩,⟨⟨(R u103 Z330 103),(R (R Z4961 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1441,(R Z7717 u64 64),Z1441,Z1441⟩,(R u49 Z2494 49),Z3519⟩,⟨⟨Z557,Z5141,Z557,Z557⟩,Z1832,(R u113 Z2713 113),Z3829⟩,⟨⟨Z944,Z5741,Z944,Z944⟩,(R u109 Z2110 109),Z2999,(R (R Z4095 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4231,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z995 24),(R Z6817 u64 64),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2178,(R u124 Z3083 124)⟩,⟨⟨(R Z192 u76 76),(R (R Z4905 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z7396 u64 64),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R u45 Z2333 45),Z3339⟩,⟨⟨(R u24 Z365 24),(R (R Z4989 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1557 29),(R Z7804 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2524 49),Z3639⟩,⟨⟨(R Z747 u16 16),Z5322,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 Z1880 45),(R u56 Z2789 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4487,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,(R Z6868 u64 64),Z1024,Z1024⟩,(R Z2210 u35 35),(R u124 Z3100 124)⟩,⟨⟨Z270,(R (R Z4924 u12 12) u76 76),Z270,Z270⟩,⟨Z1349,(R Z7539 u104 104),Z1349,Z1349⟩,(R u109 Z2365 109),Z3413⟩,⟨⟨Z466,(R (R Z5011 u12 12) u76 76),Z466,Z466⟩,⟨Z1723,(R Z7847 u64 64),Z1723,Z1723⟩,(R u113 Z2558 113),Z3729⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z5448,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,Z1956,(R u56 Z2852 56),Z4027⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4734 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1138 94),(R Z6991 u64 64),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2243,(R Z3235 u64 64)⟩,⟨⟨Z297,(R (R Z4946 u12 12) u76 76),Z297,Z297⟩,⟨(R (R Z1408 u89 89) u95 95),Z7582,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u109 Z2424 109),Z3488⟩,⟨⟨Z524,(R (R Z5045 u12 12) u76 76),Z524,Z524⟩,(R Z1762 u97 97),(R u113 Z2616 113),Z3765⟩,⟨⟨Z908,Z5558,Z908,Z908⟩,(R (R u103 Z2027 103) u104 104),(R Z2968 u60 60),(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4784,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z7207 u104 104),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R Z2290 u76 76),Z3317⟩,⟨⟨(R u103 Z335 103),(R (R Z4967 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u124 Z1454 124),(R Z7741 u104 104),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2502 49),Z3585⟩,⟨⟨(R Z562 u76 76),Z5164,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1836,(R u56 Z2736 56),Z3845⟩,⟨⟨Z960,(R (R Z6627 u64 64) u104 104),Z960,Z960⟩,(R u109 Z2122 109),(R Z3023 u60 60),(R (R Z4103 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R Z6763 u64 64),Z979,Z979⟩,Z2150,(R u124 Z3030 124)⟩,⟨⟨Z173,Z4803,Z173,Z173⟩,⟨(R u24 Z1206 24),(R Z7247 u64 64),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u109 Z2313 109),Z3323⟩,⟨⟨Z343,(R (R Z4973 u12 12) u76 76),Z343,Z343⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7751,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨(R Z693 u16 16),Z5257,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u99 Z1846 99),Z2754,Z3855⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),Z6842,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2183,(R u124 Z3088 124)⟩,⟨⟨(R u1 Z207 1),(R (R Z4910 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),(R Z7500 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2338 45),Z3357⟩,⟨⟨(R u80 Z390 80),(R (R Z4995 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1568 29),(R (R Z7814 u64 64) u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2530 49),Z3670⟩,⟨⟨(R u80 Z805 80),Z5353,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u109 (R u103 Z1911 103) 109),(R u103 Z2827 103),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z6877 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u99 Z2223 99),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z282,(R (R Z4930 u12 12) u76 76),Z282,Z282⟩,⟨Z1368,(R Z7544 u104 104),Z1368,Z1368⟩,(R u45 Z2394 45),Z3430⟩,⟨⟨(R Z483 u12 12),(R (R Z5019 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1736,(R u49 Z2586 49),Z3738⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5459,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1971 u104 104),(R u49 Z2895 49),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4739 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z7015 u64 64) u104 104),Z1148,Z1148⟩,(R (R Z2267 u12 12) u60 60),(R (R Z3263 u95 95) u125 125)⟩,⟨⟨Z314,(R (R Z4953 u12 12) u76 76),Z314,Z314⟩,⟨Z1414,Z7612,Z1414,Z1414⟩,(R (R Z2461 u16 16) u64 64),Z3498⟩,⟨⟨(R Z536 u12 12),Z5072,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u103 (R u99 Z1808 99) 103),Z2664,Z3787⟩,⟨⟨Z927,Z5661,Z927,Z927⟩,(R u56 Z2046 56),(R u124 Z2976 124),(R (R Z4079 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4151,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R Z6798 u104 104),Z988,Z988⟩,Z2159,(R u124 Z3034 124)⟩,⟨⟨Z180,Z4817,Z180,Z180⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z7312 u104 104),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u109 Z2319 109),Z3327⟩,⟨⟨Z347,(R (R Z4979 u12 12) u76 76),Z347,Z347⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z7767 u64 64),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5312,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R u99 Z1853 99),Z2779,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4383,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R Z6857 u104 104),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2187,(R u124 Z3092 124)⟩,⟨⟨Z247,(R (R Z4915 u12 12) u76 76),Z247,Z247⟩,⟨Z1316,Z7516,Z1316,Z1316⟩,(R u109 Z2358 109),Z3375⟩,⟨⟨(R u1 Z421 1),(R (R Z5001 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7821,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u113 Z2549 113),Z3677⟩,⟨⟨(R u80 Z812 80),Z5376,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1940,(R u103 Z2832 103),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z6912,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u99 Z2230 99),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z288,(R (R Z4936 u12 12) u76 76),Z288,Z288⟩,⟨Z1380,Z7552,Z1380,Z1380⟩,(R u109 (R u103 Z2410 103) 109),Z3456⟩,⟨⟨(R Z506 u76 76),(R (R Z5024 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1751,(R u113 Z2602 113),Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5511,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1975,(R u113 Z2933 113),(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4744 u12 12) u76 76),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1158 24),Z7089,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u124 Z2271 124),(R u124 Z3297 124)⟩,⟨⟨(R Z325 u39 39),(R (R Z4957 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z7696 u64 64),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u49 Z2490 49),Z3505⟩,⟨⟨Z554,Z5127,Z554,Z554⟩,Z1829,(R Z2677 u120 120),Z3799⟩,⟨⟨Z936,Z5723,Z936,Z936⟩,(R u56 Z2050 56),(R u124 Z2987 124),(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4187,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z6810 u104 104),Z992,Z992⟩,Z2172,(R u124 Z3079 124)⟩,⟨⟨(R Z189 u76 76),Z4861,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z7361 u64 64),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R u45 Z2330 45),Z3333⟩,⟨⟨(R u24 Z359 24),(R (R Z4984 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1554 29),(R Z7801 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 (R Z2521 u97 97) 113),Z3633⟩,⟨⟨(R u94 Z714 94),Z5318,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1864,(R Z2784 u120 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4435,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z6862 u64 64) u104 104),Z1018,Z1018⟩,Z2196,(R u124 Z3096 124)⟩,⟨⟨Z264,(R (R Z4921 u12 12) u76 76),Z264,Z264⟩,⟨Z1323,Z7525,Z1323,Z1323⟩,(R u109 Z2362 109),Z3385⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5006 u12 12) u76 76),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7831 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨(R u80 Z819 80),Z5421,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1947,(R u56 (R u24 Z2844 24) 56),Z4007⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z6954,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u99 Z2235 99),Z3211⟩,⟨⟨Z293,(R (R Z4941 u12 12) u76 76),Z293,Z293⟩,⟨Z1395,(R Z7556 u64 64),Z1395,Z1395⟩,(R u109 Z2421 109),Z3463⟩,⟨⟨Z510,(R (R Z5037 u12 12) u76 76),Z510,Z510⟩,(R Z1759 u97 97),(R u113 (R u99 Z2613 99) 113),Z3762⟩,⟨⟨Z905,Z5541,Z905,Z905⟩,(R u103 (R u99 Z2020 99) 103),Z2964,(R (R Z4069 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4750 u12 12) u76 76),Z141,Z141⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z7151 u64 64) u104 104),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u124 Z2280 124),Z3306⟩,⟨⟨Z332,(R (R Z4964 u12 12) u76 76),Z332,Z332⟩,⟨(R u124 Z1443 124),(R Z7726 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2496 49),Z3575⟩,⟨⟨(R Z559 u76 76),Z5142,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1833,(R u113 Z2719 113),Z3830⟩,⟨⟨Z957,Z5777,Z957,Z957⟩,(R u109 Z2115 109),Z3011,(R (R Z4097 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4251,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z996 24),Z6833,(R u24 Z996 24),(R u24 Z996 24)⟩,Z2179,(R u124 Z3084 124)⟩,⟨⟨(R Z193 u76 76),(R (R Z4906 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1218 24),Z7490,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u45 Z2334 45),Z3341⟩,⟨⟨(R u24 Z369 24),(R (R Z4990 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1564 29),(R Z7806 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2525 49),Z3641⟩,⟨⟨(R Z748 u16 16),Z5329,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1894 u39 39),(R u56 Z2792 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z6869,Z1025,Z1025⟩,(R Z2211 u35 35),(R u124 Z3101 124)⟩,⟨⟨Z271,(R (R Z4925 u12 12) u76 76),Z271,Z271⟩,⟨(R u94 Z1351 94),(R Z7540 u104 104),(R u94 Z1351 94),(R u94 Z1351 94)⟩,Z2382,Z3417⟩,⟨⟨Z476,(R (R Z5012 u12 12) u76 76),Z476,Z476⟩,Z1731,Z2574,Z3730⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5449,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1957,(R u56 (R u24 Z2853 24) 56),Z4043⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4735 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1139 94),Z6996,(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2247,Z3242⟩,⟨⟨Z298,(R (R Z4947 u12 12) u76 76),Z298,Z298⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z7587 u64 64),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,Z2435,Z3489⟩,⟨⟨Z525,(R (R Z5046 u12 12) u76 76),Z525,Z525⟩,(R Z1763 u97 97),(R u113 (R u99 Z2617 99) 113),Z3767⟩,⟨⟨Z920,Z5570,Z920,Z920⟩,(R u56 Z2042 56),(R Z2969 u60 60),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4788,Z164,Z164⟩,⟨(R u24 Z1202 24),Z7209,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u45 Z2297 45),Z3318⟩,⟨⟨(R u103 Z336 103),(R (R Z4968 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u124 Z1457 124),(R Z7742 u104 104),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2503 49),Z3586⟩,⟨⟨(R Z563 u76 76),Z5176,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1837,(R u56 Z2745 56),Z3847⟩,⟨⟨Z962,Z6713,Z962,Z962⟩,(R u109 Z2128 109),(R Z3024 u60 60),(R (R Z4114 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z6778 u64 64),Z980,Z980⟩,Z2151,(R u124 Z3031 124)⟩,⟨⟨Z174,Z4808,Z174,Z174⟩,⟨(R u24 Z1207 24),(R Z7269 u104 104),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u109 Z2314 109),Z3324⟩,⟨⟨(R u103 Z344 103),(R (R Z4974 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7753 u64 64),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2508 113),Z3614⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5262,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u99 Z1847 99),Z2768,Z3856⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4342,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1002 24),Z6846,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2184,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4911 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z7512,Z1307,Z1307⟩,(R u45 Z2339 45),Z3359⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4996 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1569 29),(R (R Z7816 u64 64) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2531 49),Z3671⟩,⟨⟨(R u80 Z806 80),Z5363,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u109 (R u103 Z1912 103) 109),Z2828,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4567,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R Z6880 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u99 Z2224 99),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z283,(R (R Z4931 u12 12) u76 76),Z283,Z283⟩,⟨Z1369,(R (R Z7545 u64 64) u104 104),Z1369,Z1369⟩,(R u45 Z2395 45),Z3451⟩,⟨⟨Z492,(R (R Z5020 u12 12) u76 76),Z492,Z492⟩,Z1737,(R u49 Z2588 49),Z3739⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1972 u104 104),(R u49 Z2907 49),(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4740 u12 12) u76 76),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1152 24),Z7017,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R (R Z2268 u12 12) u60 60),(R u124 Z3291 124)⟩,⟨⟨Z317,(R (R Z4954 u12 12) u76 76),Z317,Z317⟩,⟨Z1415,(R Z7617 u64 64),Z1415,Z1415⟩,(R u80 Z2477 80),Z3500⟩,⟨⟨(R Z537 u12 12),Z5078,(R Z537 u12 12),(R Z537 u12 12)⟩,(R u103 (R u99 Z1809 99) 103),(R u124 Z2668 124),Z3793⟩,⟨⟨Z932,Z5708,Z932,Z932⟩,(R u56 Z2047 56),(R u124 Z2983 124),(R (R Z4082 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4155,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z989,Z6800,Z989,Z989⟩,Z2164,(R u124 Z3035 124)⟩,⟨⟨Z183,Z4824,Z183,Z183⟩,⟨(R u56 (R u24 Z1211 24) 56),Z7314,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u109 Z2322 109),Z3328⟩,⟨⟨Z353,(R (R Z4980 u12 12) u76 76),Z353,Z353⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7797 u104 104),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2514 113),Z3619⟩,⟨⟨(R u80 Z710 80),Z5313,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u99 Z1854 99),Z2780,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4387,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),(R Z6858 u104 104),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2188,(R u124 Z3093 124)⟩,⟨⟨Z261,(R (R Z4916 u12 12) u76 76),Z261,Z261⟩,⟨Z1317,(R Z7521 u64 64),Z1317,Z1317⟩,(R u109 Z2359 109),Z3380⟩,⟨⟨(R u65 Z434 65),(R (R Z5002 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z7822 u64 64),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u113 Z2551 113),Z3690⟩,⟨⟨(R u80 Z813 80),Z5380,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1943,(R u103 Z2833 103),Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,Z6948,Z1065,Z1065⟩,(R u99 Z2232 99),(R u94 Z3197 94)⟩,⟨⟨Z289,(R (R Z4937 u12 12) u76 76),Z289,Z289⟩,⟨Z1381,Z7553,Z1381,Z1381⟩,(R u109 Z2411 109),Z3458⟩,⟨⟨(R Z507 u76 76),(R (R Z5027 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1753,(R u113 Z2603 113),Z3759⟩,⟨⟨Z883,Z5526,Z883,Z883⟩,(R Z1976 u104 104),(R (R Z2942 u89 89) u125 125),(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4745 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R Z7127 u64 64),Z1160,Z1160⟩,(R u124 Z2274 124),Z3300⟩,⟨⟨(R Z326 u39 39),(R (R Z4959 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z7709 u104 104),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u49 Z2492 49),Z3506⟩,⟨⟨Z555,Z5136,Z555,Z555⟩,Z1830,(R u49 Z2682 49),Z3800⟩,⟨⟨Z941,Z5732,Z941,Z941⟩,(R Z2052 u39 39),(R u124 Z2988 124),(R (R Z4087 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4215,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z6811,Z993,Z993⟩,Z2176,(R u124 Z3080 124)⟩,⟨⟨Z190,Z4866,Z190,Z190⟩,⟨(R u24 Z1215 24),(R (R Z7376 u64 64) u104 104),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2331 45),Z3335⟩,⟨⟨Z360,(R (R Z4985 u12 12) u76 76),Z360,Z360⟩,⟨(R u29 Z1555 29),(R (R Z7802 u64 64) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,Z3635⟩,⟨⟨Z724,Z5320,Z724,Z724⟩,(R Z1870 u104 104),(R Z2786 u120 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z6863,Z1019,Z1019⟩,Z2199,(R u124 Z3097 124)⟩,⟨⟨Z265,(R (R Z4922 u12 12) u76 76),Z265,Z265⟩,⟨Z1327,Z7527,Z1327,Z1327⟩,(R u109 Z2363 109),Z3386⟩,⟨⟨Z459,(R (R Z5007 u12 12) u76 76),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7833,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3724⟩,⟨⟨(R u80 Z823 80),Z5426,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1948,(R u56 (R u24 Z2847 24) 56),Z4011⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4731,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),(R Z6958 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2238,(R Z3232 u64 64)⟩,⟨⟨Z294,(R (R Z4942 u12 12) u76 76),Z294,Z294⟩,⟨Z1406,(R Z7560 u64 64),Z1406,Z1406⟩,(R u109 (R u103 Z2422 103) 109),Z3465⟩,⟨⟨(R Z511 u76 76),(R (R Z5040 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1760 u97 97),(R u113 Z2614 113),Z3763⟩,⟨⟨Z906,Z5549,Z906,Z906⟩,(R u103 (R u99 Z2021 99) 103),Z2965,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4754,Z160,Z160⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z7157 u64 64),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u124 Z2282 124),(R u124 Z3309 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z4965 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u124 Z1446 124),(R Z7729 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2497 49),Z3581⟩,⟨⟨(R Z560 u76 76),Z5146,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1834,(R (R Z2731 u85 85) u125 125),Z3842⟩,⟨⟨Z958,(R Z6291 u64 64),Z958,Z958⟩,(R u109 Z2116 109),Z3018,(R (R Z4099 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4261,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R Z6838 u64 64),Z997,Z997⟩,Z2180,(R u124 Z3085 124)⟩,⟨⟨Z194,(R (R Z4907 u12 12) u76 76),Z194,Z194⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z7493 u104 104),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u45 Z2335 45),Z3351⟩,⟨⟨(R u24 Z372 24),(R (R Z4991 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1565 29),(R (R Z7807 u64 64) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2527 49),Z3653⟩,⟨⟨(R u80 Z755 80),Z5342,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u109 (R u103 Z1899 103) 109),(R u56 Z2796 56),Z3880⟩⟩,⟨⟨⟨Z61,Z4519,Z61,Z61⟩,⟨Z1031,Z6870,Z1031,Z1031⟩,(R Z2214 u35 35),(R u124 Z3102 124)⟩,⟨⟨Z273,(R (R Z4926 u12 12) u76 76),Z273,Z273⟩,⟨(R Z1357 u89 89),(R Z7541 u104 104),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u45 Z2383 45),Z3422⟩,⟨⟨Z477,(R (R Z5014 u12 12) u76 76),Z477,Z477⟩,Z1733,(R u49 Z2576 49),Z3732⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5454,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z1967,(R u56 (R u24 Z2856 24) 56),(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4736 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R Z7009 u104 104),Z1140,Z1140⟩,Z2253,(R Z3258 u125 125)⟩,⟨⟨Z299,(R (R Z4950 u12 12) u76 76),Z299,Z299⟩,⟨(R Z1410 u89 89),(R Z7596 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R (R Z2458 u16 16) u64 64),Z3493⟩,⟨⟨Z530,(R (R Z5049 u12 12) u76 76),Z530,Z530⟩,(R u103 (R u99 Z1796 99) 103),Z2628,Z3769⟩,⟨⟨Z921,Z5588,Z921,Z921⟩,Z2043,(R Z2970 u60 60),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1203 24),Z7210,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2299 45),Z3319⟩,⟨⟨Z340,(R (R Z4969 u12 12) u76 76),Z340,Z340⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z7746 u104 104),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u49 Z2504 49),Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5177,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1838,(R u56 Z2748 56),Z3848⟩,⟨⟨Z967,(R Z6723 u104 104),Z967,Z967⟩,(R Z2133 u97 97),(R u124 Z3026 124),(R (R Z4115 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4130,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z6793,Z985,Z985⟩,Z2152,(R u124 Z3032 124)⟩,⟨⟨Z177,Z4815,Z177,Z177⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z7271 u64 64) u104 104),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u109 Z2315 109),Z3325⟩,⟨⟨(R u103 Z345 103),(R (R Z4977 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z7757,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2510 113),Z3615⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5266,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u99 Z1848 99),Z2770,Z3857⟩⟩,⟨⟨⟨Z35,Z4343,Z35,Z35⟩,⟨Z1003,(R Z6847 u64 64),Z1003,Z1003⟩,Z2185,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z4912 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1310,(R Z7514 u104 104),Z1310,Z1310⟩,(R u109 Z2356 109),Z3372⟩,⟨⟨Z406,(R (R Z4997 u12 12) u76 76),Z406,Z406⟩,⟨Z1606,Z7818,Z1606,Z1606⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨(R u80 Z807 80),Z5373,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1924,(R u103 Z2829 103),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4583,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R Z6882 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2225,Z3158⟩,⟨⟨Z285,(R (R Z4932 u12 12) u76 76),Z285,Z285⟩,⟨Z1370,Z7546,Z1370,Z1370⟩,(R u45 Z2398 45),Z3452⟩,⟨⟨Z495,(R (R Z5022 u12 12) u76 76),Z495,Z495⟩,Z1749,(R u49 Z2590 49),Z3741⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5493,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1973 u104 104),(R u113 Z2921 113),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4741 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z7084,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2269,Z3293⟩,⟨⟨(R Z322 u39 39),(R (R Z4955 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1418,(R Z7626 u64 64),Z1418,Z1418⟩,(R u80 Z2480 80),Z3501⟩,⟨⟨Z550,Z5091,Z550,Z550⟩,(R u99 (R Z1815 u97 97) 99),(R u124 Z2669 124),Z3794⟩,⟨⟨Z933,Z5710,Z933,Z933⟩,Z2048,(R u124 Z2984 124),(R (R Z4083 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4163,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),(R Z6805 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2170,Z3044⟩,⟨⟨Z186,Z4828,Z186,Z186⟩,⟨(R u24 Z1212 24),(R Z7319 u64 64),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3329⟩,⟨⟨(R u24 Z356 24),(R (R Z4981 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z7798 u104 104),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5316,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,Z1859,(R Z2781 u120 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4399,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),(R Z6859 u104 104),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2189,(R u124 Z3094 124)⟩,⟨⟨Z262,(R (R Z4919 u12 12) u76 76),Z262,Z262⟩,⟨Z1321,(R Z7523 u104 104),Z1321,Z1321⟩,(R u109 Z2360 109),Z3382⟩,⟨⟨(R u65 Z441 65),(R (R Z5003 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z7826 u64 64),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u113 Z2552 113),Z3710⟩,⟨⟨(R u80 Z817 80),Z5381,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1945,(R Z2835 u120 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4667,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z6951 u104 104),Z1095,Z1095⟩,(R u99 Z2233 99),(R u94 Z3199 94)⟩,⟨⟨Z291,(R (R Z4938 u12 12) u76 76),Z291,Z291⟩,⟨Z1383,Z7554,Z1383,Z1383⟩,(R u109 (R u103 Z2419 103) 109),Z3460⟩,⟨⟨(R Z508 u76 76),(R (R Z5028 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1755,(R u113 (R u99 Z2604 99) 113),Z3760⟩,⟨⟨Z894,Z5531,Z894,Z894⟩,(R u103 (R u99 Z2015 99) 103),Z2946,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4746 u12 12) u76 76),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1167,(R Z7146 u104 104),Z1167,Z1167⟩,(R u124 Z2276 124),(R u124 Z3302 124)⟩,⟨⟨Z329,(R (R Z4960 u12 12) u76 76),Z329,Z329⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z7711 u64 64) u104 104),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u49 Z2493 49),Z3517⟩,⟨⟨Z556,Z5138,Z556,Z556⟩,Z1831,(R u113 Z2708 113),Z3823⟩,⟨⟨Z943,Z5736,Z943,Z943⟩,(R u45 Z2084 45),Z2997,(R (R Z4094 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4219,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),Z6812,(R u24 Z994 24),(R u24 Z994 24)⟩,Z2177,(R u124 Z3082 124)⟩,⟨⟨(R Z191 u76 76),(R (R Z4904 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z7382 u64 64),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u45 Z2332 45),Z3337⟩,⟨⟨(R u24 Z363 24),(R (R Z4986 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1556 29),(R Z7803 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2523 49),Z3637⟩,⟨⟨Z742,Z5321,Z742,Z742⟩,Z1871,Z2787,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4479,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z6867,Z1023,Z1023⟩,Z2205,(R u124 Z3098 124)⟩,⟨⟨Z267,(R (R Z4923 u12 12) u76 76),Z267,Z267⟩,⟨(R u94 Z1345 94),(R Z7530 u64 64),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u109 Z2364 109),Z3390⟩,⟨⟨Z465,(R (R Z5010 u12 12) u76 76),Z465,Z465⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7836 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3726⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z5432,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z1950,(R u56 (R u24 Z2850 24) 56),Z4015⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4733 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z6987,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2242,(R Z3234 u64 64)⟩,⟨⟨Z295,(R (R Z4943 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1407 u89 89) u95 95),Z7562,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u109 (R u103 Z2423 103) 109),Z3467⟩,⟨⟨Z512,(R (R Z5041 u12 12) u76 76),Z512,Z512⟩,(R Z1761 u97 97),(R u113 (R u99 Z2615 99) 113),Z3764⟩,⟨⟨Z907,Z5557,Z907,Z907⟩,(R u103 (R u99 Z2022 99) 103),(R Z2967 u60 60),(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4774,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z7204,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u124 Z2285 124),(R Z3314 u120 120)⟩,⟨⟨Z334,(R (R Z4966 u12 12) u76 76),Z334,Z334⟩,⟨(R u124 Z1448 124),(R Z7731 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u49 Z2500 49),Z3582⟩,⟨⟨(R Z561 u76 76),Z5163,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1835,Z2734,Z3843⟩,⟨⟨Z959,(R Z6371 u104 104),Z959,Z959⟩,(R u109 Z2121 109),(R Z3022 u60 60),(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z6840 u104 104),Z998,Z998⟩,Z2181,(R u124 Z3086 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z4908 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z7494,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u45 Z2336 45),Z3352⟩,⟨⟨(R u80 Z381 80),(R (R Z4992 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1566 29),(R Z7808 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2528 49),Z3656⟩,⟨⟨(R u80 Z757 80),Z5345,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u109 Z1905 109),Z2802,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z6872,Z1035,Z1035⟩,(R u99 Z2217 99),(R u124 Z3103 124)⟩,⟨⟨Z276,(R (R Z4927 u12 12) u76 76),Z276,Z276⟩,⟨Z1360,(R Z7542 u104 104),Z1360,Z1360⟩,(R u45 Z2385 45),Z3424⟩,⟨⟨Z478,(R (R Z5015 u12 12) u76 76),Z478,Z478⟩,Z1734,(R u49 Z2577 49),Z3733⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z5455,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,Z1968,(R u56 (R u24 Z2859 24) 56),(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4737 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1141 94),(R Z7010 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R (R Z2265 u12 12) u60 60),(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z300,(R (R Z4951 u12 12) u76 76),Z300,Z300⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z7606 u104 104),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R (R Z2459 u16 16) u64 64),Z3495⟩,⟨⟨Z531,(R (R Z5050 u12 12) u76 76),Z531,Z531⟩,(R u103 (R u99 Z1797 99) 103),(R Z2652 u60 60),Z3773⟩,⟨⟨Z923,Z5591,Z923,Z923⟩,(R u56 Z2044 56),(R Z2972 u60 60),(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4801,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1204 24),Z7211,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u45 Z2303 45),Z3320⟩,⟨⟨(R u103 Z341 103),(R (R Z4970 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R Z7747 u64 64) u104 104),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u49 Z2505 49),Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5212,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1839 u35 35),(R u56 Z2749 56),Z3850⟩,⟨⟨Z968,(R Z6730 u64 64),Z968,Z968⟩,Z2136,(R u124 Z3028 124),(R (R Z4117 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21970 ok21970)
