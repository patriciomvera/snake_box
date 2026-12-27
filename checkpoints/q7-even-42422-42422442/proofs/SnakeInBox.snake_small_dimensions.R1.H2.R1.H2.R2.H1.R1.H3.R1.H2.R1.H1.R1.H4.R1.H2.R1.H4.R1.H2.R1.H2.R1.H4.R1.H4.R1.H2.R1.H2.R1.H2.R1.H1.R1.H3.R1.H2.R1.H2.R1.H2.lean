import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s23671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370312) (lf 57349) (lf 57349)) (node (lf 134702322573477) (lf 8855337974269622157364) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 1153029265874223172) (lf 65426915254295) (lf 65426915254295)) (lf 139104664330421)) (node (node (lf 918828891447050372) (lf 7822239228152575868956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1400987) (lf 139650862661696) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 8560262110191096102934) (lf 6241820701) (lf 6241820701)) (lf 70927023611969)) (node (node (lf 101165137297544) (lf 116558836432926) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681079912863791333380) (lf 127553751810152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9445831973799331790956) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 8486322024707362447522) (lf 100067101294636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121509793800333) (lf 17181925504) (lf 121509793800333) (lf 121509793800333)) (lf 132507057873069) (lf 1134996726765027356))) (node (node (node (lf 1089541) (lf 1008923970718318659) (lf 1089541) (lf 1089541)) (node (lf 65424633258023) (lf 9298239976024551850036) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 11007000612) (lf 122609976533143) (lf 122609976533143)) (lf 140204310323415)) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 139651399532616) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 127556503011396) (lf 8523604055) (lf 8523604055)) (lf 1157564759124345024)) (node (node (lf 846763051944411276) (lf 1008901985317683246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027736542807803314182) (lf 138005084995700) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7047274535) (lf 3391835)) (node (node (lf 1044936279962468488) (lf 123156845821996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130856783495310) (lf 1130531063107223622) (lf 130856783495310) (lf 130856783495310)) (lf 9298226494919463764140) (lf 1080953531370700830))) (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651826838) (lf 8855446061760190873654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1108004264985149528) (lf 123709622509769) (lf 123709622509769)) (lf 70926889558125)) (node (node (lf 14295408773) (lf 9298239962830412316700) (lf 14295408773) (lf 14295408773)) (node (lf 8523341871) (lf 8855446078252865290324) (lf 8523341871) (lf 8523341871)) (node (lf 1056865) (lf 134156257230956) (lf 1056865) (lf 1056865)) (lf 3408159)) (node (node (lf 794655) (lf 1080973873006903368) (lf 794655) (lf 794655)) (node (lf 57730333745223) (lf 1130504671606538262) (lf 57730333745223) (lf 57730333745223)) (lf 1908841) (lf 3342711)) (node (node (lf 846771849111306380) (lf 9298023799943902789678) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1130537662727225452) (lf 14430134419) (lf 14430134419)) (lf 17114718383) (lf 1080971124496269356))) (node (node (node (lf 13490266249) (lf 7527046286976412385308) (lf 13490266249) (lf 13490266249)) (node (lf 516147) (lf 9371864829330008408128) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 82473304375316) (lf 1810587) (lf 1810587)) (lf 115457138711704186634747966)) (node (node (lf 12282159239) (lf 8264925058224903012382) (lf 12282159239) (lf 12282159239)) (node (lf 106115624304824) (lf 139653010145376) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 8560181070686570725444) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 125905692598437) (lf 1144037461929738336) (lf 125905692598437) (lf 125905692598437)) (node (lf 972888033719779464) (lf 1130512369261789222) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080992019110232232) (lf 3506559)) (node (node (lf 1466419) (lf 9371954891426951331886) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 13154451524) (lf 134705007239381) (lf 134705007239381)) (lf 7986913395) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 1008918479804039244) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 8265060178308352278580) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1107994369112064070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041812513849524)) (node (node (lf 96217938911371) (lf 7527136358968959959068) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575925) (lf 8855355999663247949896) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037)) (lf 70926084087873)) (node (node (lf 118759605059720) (lf 123155906297886) (lf 118759605059720) (lf 118759605059720)) (node (lf 117111478853765) (lf 138005084962932) (lf 117111478853765) (lf 117111478853765)) (lf 16443580645) (lf 3293511)) (node (node (lf 92919941079177) (lf 105564659515436) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062962225558880396) (lf 1130538758749208632) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507057823917) (lf 810734798842003486))) (node (node (node (lf 9463472261) (lf 1080987066810892384) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 15838838892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1144050111280365750)) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 8855392030659290234956) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 135253218738246) (lf 1843423) (lf 1843423)) (lf 1157563658807279808)) (node (node (lf 8117414155484147122316) (lf 963869287578779700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 1130485979774369812) (lf 127008023060679) (lf 127008023060679)) (lf 6912794663) (lf 3514795)) (node (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (node (lf 7584096333) (lf 1130538759688732742) (lf 7584096333) (lf 7584096333)) (lf 13503521126143666995246) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (node (lf 171527639580724) (lf 131953610063926) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101272277) (lf 1107967981235650582) (lf 15101272277) (lf 15101272277)) (lf 114852565098911132447113276)) (node (node (lf 117110136348821) (lf 9372080982320913285148) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575583) (lf 138552693194836) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 140753461313646) (lf 123709958095064) (lf 123709958095064)) (lf 3309861)) (node (node (lf 794689) (lf 13691584588) (lf 794689) (lf 794689)) (node (lf 7047159881) (lf 1130538756467507222) (lf 7047159881) (lf 7047159881)) (lf 1621353597059760200) (lf 3375485)) (node (node (lf 8707709974640019669132) (lf 9298059828740921819182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 108861047504966) (lf 48933972254741) (lf 48933972254741)) (lf 7584211049) (lf 1008901984982138926))) (node (node (node (lf 13624254603) (lf 94568469331996) (lf 13624254603) (lf 13624254603)) (node (lf 1564861) (lf 9371900858127027437632) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 140747421515796) (lf 1826971) (lf 1826971)) (lf 141304358953199)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441906360) (lf 9372081028500401651824) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 9003056050843736145988) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 8412526040113757855906) (lf 16912810108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 16845832248) (lf 1663051) (lf 1663051)) (lf 16040960235) (lf 878296495806578716)) (node (node (lf 16308936883) (lf 7379517383576880857140) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 16375677044) (lf 134705007206597) (lf 134705007206597)) (lf 16577880275) (lf 963875879145463872)))) (node (node (node (node (lf 1204359) (lf 13690830915) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1108013060809736296) (lf 119311441748119) (lf 119311441748119)) (lf 2023543)) (node (node (lf 10671480967) (lf 7527172387765978988572) (lf 10671480967) (lf 10671480967)) (node (lf 4094074909) (lf 117661166649416) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 107764488110136) (lf 16980353237) (lf 16980353237)) (lf 141304358904033)) (node (node (lf 1286299) (lf 9372026940224896368670) (lf 1286299) (lf 1286299)) (node (lf 125908377182341) (lf 1269900) (lf 125908377182341) (lf 125908377182341)) (lf 15906676933) (lf 3424597)) (node (node (lf 101716168319113) (lf 8265060173910305767468) (lf 101716168319113) (lf 101716168319113)) (node (lf 13624729743) (lf 972885279906660420) (lf 13624729743) (lf 13624729743)) (lf 139104127590605) (lf 918821190502998046))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 9298059833138968330294) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1062950676525318200) (lf 1777753) (lf 1777753)) (lf 9372058511608756486326)) (node (node (lf 14295408787) (lf 8855401011470265925660) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8855446073854818779212) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 135254426697816) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 864791195288076342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023044231) (lf 1130504671472320532) (lf 127008023044231) (lf 127008023044231)) (lf 15638257831) (lf 3211625)) (node (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 925769) (lf 1130534362850115672) (lf 925769) (lf 925769)) (lf 17114734831) (lf 1144021518340046878))) (node (node (node (lf 13355835527) (lf 8264852999531353325596) (lf 13355835527) (lf 13355835527)) (node (lf 106115288719529) (lf 109964048269376) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 15838855276) (lf 761883) (lf 761883)) (lf 141304224653533)) (node (node (lf 47832447049751) (lf 1008898686111711262) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 131955757547606) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652184) (lf 7969876246530466807864) (lf 140752589652184) (lf 140752589652184)) (lf 3309863)) (node (node (lf 1368227) (lf 1080980470076670036) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 1130511269615927332) (lf 128107668906183) (lf 128107668906183)) (lf 132506789404841) (lf 3473789)) (node (node (lf 1360147563759878182) (lf 116559910174766) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 102762089264516544363790356) (lf 1163400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107241) (lf 954862087988478004))) (node (node (node (lf 95118293049483) (lf 7084360458003596869660) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056381) (lf 8855446067257749012544) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 107762206408726) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 14563860629) (lf 105563719991326) (lf 14563860629) (lf 14563860629)) (node (lf 680003) (lf 137999850471462) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9076770970644182138950) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 7084360466799689891884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 16846094424) (lf 1925323) (lf 1925323)) (lf 1941613) (lf 954848888547205148)) (node (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 1044936277747367992) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007157) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 1080980471888609364) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1153055654153289844) (lf 119311441649815) (lf 119311441649815)) (lf 13798700558169410289718)) (node (node (lf 1543675923) (lf 9298059818845317169180) (lf 1543675923) (lf 1543675923)) (node (lf 8389107741) (lf 9371954905720602493000) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 135252279214136) (lf 16980353181) (lf 16980353181)) (lf 141304224686273)) (node (node (lf 1286173) (lf 810742502201393196) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 118757658820696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369543845) (lf 3178841)) (node (node (lf 828755251310133384) (lf 9371900847131911159852) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130856783528134) (lf 1130538759554515012) (lf 130856783528134) (lf 130856783528134)) (lf 9298240007368016167116) (lf 963877533244899358))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854937160) (lf 1044942875085570116) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2089211)) (node (node (lf 10537312389) (lf 123155772080156) (lf 10537312389) (lf 10537312389)) (node (lf 8523358271) (lf 138552156323916) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 134155988795496) (lf 17114587295) (lf 17114587295)) (lf 3375389)) (node (node (lf 253981) (lf 12886278208) (lf 253981) (lf 253981)) (node (lf 48933166964805) (lf 1130538756333289492) (lf 48933166964805) (lf 48933166964805)) (lf 16577781959) (lf 3482023)) (node (node (lf 1351139265865949226) (lf 100067235512366) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14430150867) (lf 1130537662458789992) (lf 14430150867) (lf 14430150867)) (lf 16040943791) (lf 1376419))) (node (node (node (lf 11342520455) (lf 900812294920405020) (lf 11342520455) (lf 11342520455)) (node (lf 12953526453) (lf 8265060184905422045248) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 17181032576) (lf 1827037) (lf 1827037)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 8264916051025648255006) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9002983986652628320312) (lf 1925349) (lf 1925349)) (lf 3440941)) (node (node (lf 10773348923200854310916) (lf 14362673238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502109321) (lf 1130538757407031332) (lf 119310502109321) (lf 119310502109321)) (lf 132506789159081) (lf 3383707)) (node (node (lf 131403384938639) (lf 9371909855430677545006) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 1044916486538067988) (lf 134704738771155) (lf 134704738771155)) (lf 132507124990184) (lf 12080144436))) (node (node (node (lf 112711552835717) (lf 8264952078723155656732) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056383) (lf 131954281152576) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 135249997512726) (lf 6510321749) (lf 6510321749)) (lf 70927023841377)) (node (node (lf 12416360585) (lf 8855355976573503766558) (lf 12416360585) (lf 12416360585)) (node (lf 1728707) (lf 138001863737412) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9076843038133824847960) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 127005875314855) (lf 8855247897879028072492) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (lf 62129722466349) (lf 1080971123422527516)) (node (node (lf 64325255864341) (lf 9298023803242437673012) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 891820487486259268) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664576213) (lf 1135012667535679552))))) (node (node (node (node (node (lf 155655) (lf 954875276826345539) (lf 155655) (lf 155655)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 972886380290703430) (lf 65426780905495) (lf 65426780905495)) (lf 134705544077493)) (node (node (lf 918828892453707914) (lf 8264961085922410414108) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2056363) (lf 9372081002112122585152) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9076843001849941131286) (lf 8389369933) (lf 8389369933)) (lf 70926889525345)) (node (node (lf 118757323341960) (lf 8855401012569777553438) (lf 118757323341960) (lf 118757323341960)) (node (lf 97926681115941660810297348) (lf 138004279656552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564517) (lf 3342661)) (node (node (lf 8486285992611741450374) (lf 7527136367765052981292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 1130512370469748792) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639757) (lf 1135014318951071772))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1062939681409040420) (lf 135804116066455) (lf 135804116066455)) (lf 140204310323383)) (node (node (lf 14161436819) (lf 9298077833243826683932) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 9372081006510169096264) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 135253084520516) (lf 6376054815) (lf 6376054815)) (lf 1157564759124213952)) (node (node (lf 990878240020267148) (lf 819754099502661684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 138005219213430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986864231) (lf 3440987)) (node (node (lf 1044936279962452104) (lf 9298167914032467279916) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071978770662473870) (lf 1130533262130511942) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9298240007367613317292) (lf 1080950779504255006))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1099008060846669932) (lf 15101272279) (lf 15101272279)) (lf 114852675792889672658419772)) (node (node (lf 14295670933) (lf 9372026939125384740892) (lf 14295670933) (lf 14295670933)) (node (lf 8523341855) (lf 123159530176596) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 135255768875116) (lf 141302345490649) (lf 141302345490649)) (lf 3490079)) (node (node (lf 6510092319) (lf 13423149128) (lf 6510092319) (lf 6510092319)) (node (lf 5973286981) (lf 1130512368188047382) (lf 5973286981) (lf 5973286981)) (lf 62129454227529) (lf 3449251)) (node (node (lf 1062952877763674276) (lf 7822320302841473335342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 1130538762373087342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372026984762366017710) (lf 11544059948))) (node (node (node (lf 900812293645844612) (lf 7822194192156302082076) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516139) (lf 8265096213702441074752) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 108861583835156) (lf 1827027) (lf 1827027)) (lf 115457138711704186634616894)) (node (node (lf 14429642887) (lf 95668115193886) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151800) (lf 9372081019704308629600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 9002902928456405270596) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 99517145063557) (lf 16107503728) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044945627757707400) (lf 1130522264866586662) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080992018976014504) (lf 3539327)) (node (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 13288669254) (lf 134704738771141) (lf 134704738771141)) (lf 16577896691) (lf 918839882200670272)))) (node (node (node (node (lf 1335429) (lf 1080976068271767619) (lf 1335429) (lf 1335429)) (node (lf 134702322458773) (lf 8855355988668131672116) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1153030365385850950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1103514964915290292)) (node (node (lf 10671480971) (lf 7822284264148849655836) (lf 10671480971) (lf 10671480971)) (node (lf 4362575917) (lf 112163608428616) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 134151559610406) (lf 16980386013) (lf 16980386013)) (lf 141304359002353)) (node (node (lf 118759605043336) (lf 9298167906335885885470) (lf 118759605043336) (lf 118759605043336)) (node (lf 125907571875973) (lf 138005219180662) (lf 125907571875973) (lf 125907571875973)) (lf 15638241477) (lf 3342663)) (node (node (lf 101716168335497) (lf 9298023798844391161900) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472097464460) (lf 891820488761327684) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104396091597) (lf 878300893987373086))) (node (node (node (lf 10000343173) (lf 1080987068958376032) (lf 10000343173) (lf 10000343173)) (node (lf 135802505339063) (lf 7822320307239519846454) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 16375709812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144050111280234678)) (node (node (lf 10182981059645083369476) (lf 116558702215196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 116561923440716) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 140750776959046) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1302559) (lf 1008905283852566580) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 1130493676355878932) (lf 118210990497927) (lf 118210990497927)) (lf 16040927463) (lf 3195235)) (node (node (lf 15772000427) (lf 7379508373079091216430) (lf 15772000427) (lf 15772000427)) (node (lf 794701) (lf 1044953871208480856) (lf 794701) (lf 794701)) (lf 140203907735787) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (node (lf 106115288719541) (lf 138550679928886) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368585) (lf 12349194296) (lf 14564368585) (lf 14564368585)) (lf 141304224719085)) (node (node (lf 117110136283269) (lf 819747501761806366) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114341567) (lf 139652204838996) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 135256305746036) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326245)) (node (node (lf 303139) (lf 1135019267558703180) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 11007123492) (lf 119310502125765) (lf 119310502125765)) (lf 1621357445551800392) (lf 3391869)) (node (node (lf 1062952877763625100) (lf 9371846805035894243374) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 118756652154968) (lf 64327403610133) (lf 64327403610133)) (lf 7584194665) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 6715398554930970476572) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 8855401031261475225664) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9076843000750429503508) (lf 1728715) (lf 1728715)) (lf 141304358887647)) (node (node (lf 7896026205551422750854) (lf 8264961087021922041886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9076843027138708570180) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 17047027838) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679563) (lf 13154607172) (lf 1679563) (lf 1679563)) (lf 15906726059) (lf 878297595318222876)) (node (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 16509894774) (lf 121510330671253) (lf 121510330671253)) (lf 16577880243) (lf 1008911880586788928)))) (node (node (node (node (lf 1335431) (lf 13691805772) (lf 1335431) (lf 1335431)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1153049057083523176) (lf 122610110881991) (lf 122610110881991)) (lf 69826975260759)) (node (node (lf 11745222791) (lf 7822320292945868685340) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 8855446071655795523656) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 108863999754296) (lf 14832803997) (lf 14832803997)) (lf 141304358904001)) (node (node (lf 1302683) (lf 138549069316126) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 2056332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676901) (lf 3408215)) (node (node (lf 128105521160357) (lf 112161729380396) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040681615) (lf 1044942876092203076) (lf 16040681615) (lf 16040681615)) (lf 139104127590573) (lf 918841536971112478))) (node (node (node (lf 11074117765) (lf 1144037461594194016) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418983) (lf 9371846809433940754486) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 1098979473544347704) (lf 53332287348821) (lf 53332287348821)) (lf 1024123)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592311) (lf 123158993305676) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 140751984918616) (lf 14967038111) (lf 14967038111)) (lf 3195157)) (node (node (lf 999903581552459926) (lf 1008906383364194358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 1130512368053829652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527) (lf 3211631)) (node (node (lf 59926403964965) (lf 7379517380278345973806) (lf 59926403964965) (lf 59926403964965)) (node (lf 925793) (lf 1130537661385048152) (lf 925793) (lf 925793)) (lf 140203907735727) (lf 109964250382408))) (node (node (node (lf 11208417415) (lf 8855148809891132719132) (lf 11208417415) (lf 11208417415)) (node (lf 12953526455) (lf 9298059838636526469184) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 15973073006) (lf 778267) (lf 778267)) (lf 139104664527069)) (node (node (lf 10256777044238822162438) (lf 1080956280149770270) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 8560172056890246201400) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 1400995) (lf 14228455508) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 891802896575283236) (lf 119310502125705) (lf 119310502125705)) (lf 132506789388489) (lf 3506557)) (node (node (lf 1360147564766552106) (lf 9298113871936450363438) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 102762974726248130400632852) (lf 135249460789366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363565) (lf 1080962874132160564))) (node (node (node (lf 112710479093899) (lf 7379508363183486566428) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 108861718052886) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 12416376969) (lf 109961766567966) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 1269896) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9003056051943247773766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 10847144912192639614982) (lf 7527082324569524437036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663115) (lf 16846225512) (lf 1663115) (lf 1663115)) (lf 68727060930661) (lf 1008895937198424092)) (node (node (lf 31339638579237) (lf 8265006135112823734324) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 1098979473275912248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329415221) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 14228414548) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 9298167918430513791028) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1153056753664917622) (lf 135804250415255) (lf 135804250415255)) (lf 140204310421719)) (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 131954818023496) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 140749837434936) (lf 1826911) (lf 1826911)) (lf 141304224555201)) (node (node (lf 10478164998020038606868) (lf 918828893258481708) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670172895966150788) (lf 138003205947480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074085041038983332) (lf 3211609)) (node (node (lf 1044936279962468516) (lf 8265105209906579554348) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122059348295822) (lf 972886381565771846) (lf 122059348295822) (lf 122059348295822)) (lf 9298240007368016167084) (lf 1008895937332641822))) (node (node (node (lf 13221798021) (lf 1135039055815114819) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 972886380559138886) (lf 123709622509781) (lf 123709622509781)) (lf 2056435)) (node (node (lf 12147990677) (lf 9298167905236374257692) (lf 12147990677) (lf 12147990677)) (node (lf 4228309039) (lf 139651667968076) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 135255500439656) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 4362330141) (lf 918844286421270600) (lf 4362330141) (lf 4362330141)) (node (lf 57729259987013) (lf 1130493676490096662) (lf 57729259987013) (lf 57729259987013)) (lf 16577781927) (lf 3195253)) (node (node (lf 95119232770189) (lf 7822284274044454305838) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309199059) (lf 1108013062084804712) (lf 16309199059) (lf 16309199059)) (lf 17114718439) (lf 878300894926897196))) (node (node (node (lf 13490004103) (lf 1008898685977493532) (lf 13490004103) (lf 13490004103)) (node (lf 12416622761) (lf 8855355995265201438784) (lf 12416622761) (lf 12416622761)) (node (lf 1810643) (lf 1062957273729302596) (lf 1810643) (lf 1810643)) (lf 9445872513899808129212)) (node (node (lf 10671546503) (lf 8855211861385427648542) (lf 10671546503) (lf 10671546503)) (node (lf 11806492703664705601592) (lf 9298240000213807661152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 9003056044246666379320) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 10773348927598900822020) (lf 1080987067146436704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 16845684774) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110461640) (lf 3408255)) (node (node (lf 855780147877691534) (lf 8855446057362144362542) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 1153002877595156500) (lf 119311307530389) (lf 119311307530389)) (lf 140753663541484) (lf 13087703092))) (node (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466539) (lf 9298239982621621616704) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 140747555733526) (lf 8389402717) (lf 8389402717)) (lf 70927023841345)) (node (node (lf 14563844233) (lf 112160789856286) (lf 14563844233) (lf 14563844233)) (node (lf 46734412161093) (lf 138001997955142) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 9445831962804215513176) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 127004935774343) (lf 98967589650476) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713566560397) (lf 16846323828) (lf 112713566560397) (lf 112713566560397)) (lf 68726792233005) (lf 10940022812)) (node (node (lf 64324987297813) (lf 9371810779537410097204) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 972885280779075652) (lf 1761367) (lf 1761367)) (lf 139104664576181) (lf 1135014321366990912))))) (node (node (node (node (node (lf 1106053) (lf 963882476215304259) (lf 1106053) (lf 1106053)) (node (lf 101716973625493) (lf 9371846808334429126708) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1044943974328762438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135041812513980628)) (node (node (lf 7527046286980775231620) (lf 100066027552796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056347) (lf 7822338331533634011208) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 118758262374436) (lf 8389369885) (lf 8389369885)) (lf 70926889525313)) (node (node (lf 118759605059732) (lf 117658348077086) (lf 118759605059732) (lf 118759605059732)) (node (lf 97926681115943859833552900) (lf 138004548092012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6778560549) (lf 3162439)) (node (node (lf 8486322021408760414342) (lf 8265006130714777223212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097464516) (lf 1130522266074546232) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104396091621) (lf 1144021518205829148))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 12349177912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310192311)) (node (node (lf 7748434236364146507923) (lf 9371864809538799108124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 7896161338824648720460) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 140750642741316) (lf 8523603999) (lf 8523603999)) (lf 9482770506746634698944)) (node (node (lf 990895282651873428) (lf 900818892795478068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430052551) (lf 2056334) (lf 14430052551) (lf 14430052551)) (lf 7986798663) (lf 3490139)) (node (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 7583932489) (lf 1130534361642156102) (lf 7583932489) (lf 7583932489)) (lf 1957999) (lf 1080971123556745246))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 9298167919530025418806) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1153056753933353078) (lf 14564384969) (lf 14564384969)) (lf 114852675792889672658288700)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575607) (lf 9371954912317672259668) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 140753327095916) (lf 141302345474265) (lf 141302345474265)) (lf 3178789)) (node (node (lf 532509) (lf 1008918477992099916) (lf 532509) (lf 532509)) (node (lf 7047028805) (lf 1130522263792844822) (lf 7047028805) (lf 7047028805)) (lf 1621357445551800420) (lf 3187075)) (node (node (lf 1062944631225090188) (lf 8265042160611307880494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1130538762775740532) (lf 1744981) (lf 1744981)) (lf 1974385) (lf 1144021519279570988))) (node (node (node (lf 9597722763) (lf 8264916049926136627228) (lf 9597722763) (lf 9597722763)) (node (lf 417835) (lf 116561118134336) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 118757188632596) (lf 1827019) (lf 1827019)) (lf 115457138711704186097745982)) (node (node (lf 14429905047) (lf 9371729702649489375262) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922748) (lf 138554572243056) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 9076689904751377694788) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 99517413499013) (lf 1135039058768003184) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874296258696) (lf 1130537658029604902) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449976939) (lf 878288799225069596)) (node (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 15570370664) (lf 119311307415701) (lf 119311307415701)) (lf 16443662547) (lf 918841539252813888)))) (node (node (node (node (lf 1597573) (lf 1080976073842098252) (lf 1597573) (lf 1597573)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1044953869933412440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9298262528114529304756)) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 8265096218100487585864) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 135251071254566) (lf 15101304989) (lf 15101304989)) (lf 141304359002337)) (node (node (lf 237595) (lf 131951999451166) (lf 237595) (lf 237595)) (node (lf 125908377247941) (lf 140747891343488) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3375445)) (node (node (lf 128105521160359) (lf 8265042159511796252716) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091565) (lf 864777994370547742))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 8265042165009354391606) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 16509927542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398)) (node (node (lf 10537312403) (lf 9298113862040845713436) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 9371900864724097204300) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 127557845188696) (lf 15101321375) (lf 15101321375)) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 12080971828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (lf 16577798375) (lf 3309923)) (node (node (lf 11745452171) (lf 7896017207143898185774) (lf 11745452171) (lf 11745452171)) (node (lf 925773) (lf 1130531064315183192) (lf 925773) (lf 925773)) (lf 16175194347) (lf 1134993975838007326))) (node (node (node (lf 10134610055) (lf 1144052856904466556) (lf 10134610055) (lf 10134610055)) (node (lf 101717107974313) (lf 139650191573046) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 13154500676) (lf 15101272265) (lf 15101272265)) (lf 141304224719069)) (node (node (lf 7822230220957683957892) (lf 864783498035593246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292335) (lf 9372081013107238862932) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 140753863966836) (lf 140752589668572) (lf 140752589668572)) (lf 3162407)) (node (node (lf 319523) (lf 963886879764824148) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 16845668388) (lf 128106595147973) (lf 128106595147973)) (lf 1621357445551784008) (lf 3416479)) (node (node (lf 1433647) (lf 7822338317239982850094) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 134149814943860) (lf 64327135043605) (lf 64327135043605)) (lf 8657969257) (lf 1144021519413788718))) (node (node (node (lf 13624270987) (lf 7822203199355556839452) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 91269531746326) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334)) (node (node (lf 10134659209) (lf 100066161770526) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 16845471880) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9076897070334237114436) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 7822203208151649861676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 16845930564) (lf 15772262603) (lf 15772262603)) (lf 16040943787) (lf 918820090991370268)) (node (node (lf 16308953267) (lf 8264961099116549947444) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 17180983424) (lf 134704470204565) (lf 134704470204565)) (lf 16309182643) (lf 1008913531800387648)))) (node (node (node (node (lf 1597575) (lf 1144026463994478659) (lf 1597575) (lf 1597575)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1153051256106778732) (lf 135804653084887) (lf 135804653084887)) (lf 69826975162455)) (node (node (lf 11745353871) (lf 8855337961075482624028) (lf 11745353871) (lf 11745353871)) (node (lf 4094009373) (lf 123158724870216) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 127555697705016) (lf 16980353229) (lf 16980353229)) (lf 141304358772929)) (node (node (lf 1269907) (lf 139648580960286) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 138001058463800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547845) (lf 3424599)) (node (node (lf 128104447385737) (lf 8265096202707324796972) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966907023) (lf 1130531062973005892) (lf 14966907023) (lf 14966907023)) (lf 130307497500845) (lf 954849988058832926))) (node (node (node (lf 13221601413) (lf 16107462768) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 891820487754694724) (lf 48934106603593) (lf 48934106603593)) (lf 1040507)) (node (node (lf 117108525670547) (lf 9298122869240100470812) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592303) (lf 9298167931624653324364) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 129757942218856) (lf 2089183) (lf 2089183)) (lf 3277079)) (node (node (lf 999903581552459918) (lf 12215189558) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 1130533258775068692) (lf 1646665) (lf 1646665)) (lf 16040911047) (lf 3285391)) (node (node (lf 1351112876580225060) (lf 7822239238048180518958) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1728595) (lf 1130533264412213352) (lf 1728595) (lf 1728595)) (lf 16175194287) (lf 116561320149076))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 12416639145) (lf 9371846814931498893376) (lf 12416639145) (lf 12416639145)) (node (lf 679963) (lf 16375726196) (lf 679963) (lf 679963)) (lf 9445872513900345131228)) (node (node (lf 10671546515) (lf 11275583518) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9002893914660080746552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 1466531) (lf 1135023665605214292) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 1130512369127571492) (lf 128106595147913) (lf 128106595147913)) (lf 132506789388457) (lf 3539325)) (node (node (lf 1360147564766552102) (lf 9371900848231422787630) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 102762974726248130400518164) (lf 140747018928256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141303419363561) (lf 1080971125033140276))) (node (node (node (lf 95118293049477) (lf 7527082315773431414812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564843) (lf 9298167925027583557696) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 118757322850326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2105473)) (node (node (lf 14563860617) (lf 7896125284738862252062) (lf 14563860617) (lf 14563860617)) (node (lf 1630403) (lf 2056328) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9076843028238220197958) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 100617059377319) (lf 7896017206044386557996) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 15838961772) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 1008913529384468508)) (node (node (lf 31339638464533) (lf 8855301945472603127860) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1107986672530669624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329169461) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (node (lf 65424767508519) (lf 9371954894725486215220) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1163404) (lf 135804116164807) (lf 135804116164807)) (lf 140204310421687)) (node (node (lf 12013707411) (lf 8265060165114212745244) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 9372026963314640552008) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 108864805060676) (lf 6510338135) (lf 6510338135)) (lf 141303419248833)) (node (node (lf 103914386137229) (lf 1080958479844114476) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 138004279689320) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3277145)) (node (node (lf 1044928033423917192) (lf 117659287601196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130855441318030) (lf 1130522267014070342) (lf 130855441318030) (lf 130855441318030)) (lf 8855504637150434525356) (lf 1008893184392585246))) (node (node (node (lf 7231862348606289805445) (lf 1135039060579942512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 1044943974597197894) (lf 119311441764553) (lf 119311441764553)) (lf 2056427)) (node (node (lf 14295474325) (lf 9371954881531346681884) (lf 14295474325) (lf 14295474325)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 794713) (lf 140753058660456) (lf 794713) (lf 794713)) (lf 3522845)) (node (node (lf 6509813789) (lf 954873083440300104) (lf 6509813789) (lf 6509813789)) (node (lf 5973286983) (lf 1130494776001740822) (lf 5973286983) (lf 5973286983)) (lf 15503777959) (lf 3342709)) (node (node (lf 130303739125901) (lf 8265006131814288850990) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 1130538761970434152) (lf 14295916691) (lf 14295916691)) (lf 140203773452463) (lf 878307491996762156))) (node (node (node (lf 11342520453) (lf 11275567132) (lf 11342520453) (lf 11342520453)) (node (lf 12953526441) (lf 112163071557696) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1099008060980887660) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 12282224791) (lf 94568603549726) (lf 12282224791) (lf 12282224791)) (node (lf 141300197744825) (lf 9372026976508780085344) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 9445831945212029468728) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 99517413531813) (lf 15033761888) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 1130504672680280102) (lf 128107668906121) (lf 128107668906121)) (lf 1080992019110461608) (lf 3441023)) (node (node (lf 1071961176664260774) (lf 123156980039726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 1153011673688178724) (lf 134704470319301) (lf 134704470319301)) (lf 140753663541480) (lf 12215148598))) (node (node (node (lf 774704907278172292) (lf 7379517370382741323804) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466523) (lf 9372026958916594040896) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 8560172038198548529174) (lf 6241820749) (lf 6241820749)) (lf 70927023743073)) (node (node (lf 14564139157) (lf 9298077834343338311710) (lf 14564139157) (lf 14564139157)) (node (lf 55531042054213) (lf 118757658787928) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 9076897090125446414440) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 100617059360903) (lf 9297969755648862617644) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 16846340214) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091627) (lf 10469531676)) (node (node (lf 93091568025198314593337380) (lf 7896107282434980642868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1044942874817134660) (lf 65426915254343) (lf 65426915254343)) (lf 139104664461525) (lf 1144021520621748288))))) (node (node (node (node (node (lf 1138821) (lf 1008918477656555596) (lf 1138821) (lf 1138821)) (node (lf 134702591025317) (lf 7896125296833490157620) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1098987169857306694) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1135041812513980596)) (node (node (lf 918828892453707908) (lf 9297978754052024352796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9224227824150015983770) (lf 8265060189303468556360) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 140748495257636) (lf 15101305045) (lf 15101305045)) (lf 70926889394241)) (node (node (lf 972878684649324680) (lf 8855446048566051340318) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747322053) (lf 138004682309742) (lf 117111747322053) (lf 117111747322053)) (lf 15906709733) (lf 3211591)) (node (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1130537659237564472) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507057823949) (lf 878297595452440606))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730988573316399126) (lf 8265006136212335362102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 13154484292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1144050111280365782)) (node (node (lf 1220629) (lf 7896161312436369653788) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 8265096220299510841420) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 118760544075846) (lf 15101321431) (lf 15101321431)) (lf 1157564758318907584)) (node (node (lf 990895282651873420) (lf 918833291304992820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503794375) (lf 138004548141164) (lf 15503794375) (lf 15503794375)) (lf 7986798631) (lf 3318163)) (node (node (lf 11745468587) (lf 139649520484396) (lf 11745468587) (lf 11745468587)) (node (lf 630857) (lf 1130537660177088582) (lf 630857) (lf 630857)) (lf 69826572574767) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 17046986878) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 9371954895824997842998) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 10067492886) (lf 123709622493385) (lf 123709622493385)) (lf 114852675792889672121417788)) (node (node (lf 117108525670533) (lf 139648446742556) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 131955623329876) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 135255903092846) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195173)) (node (node (lf 794653) (lf 1080976072030158924) (lf 794653) (lf 794653)) (node (lf 57730333745221) (lf 1130537656955863062) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960349040712) (lf 3219847)) (node (node (lf 1062952877763674252) (lf 109962840309806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1147016) (lf 64327403610181) (lf 64327403610181)) (lf 7584211053) (lf 878307492130979886))) (node (node (node (lf 11476770955) (lf 8855211860285916020764) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558540946620442) (lf 9298113881832055013440) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 134150351650836) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 118208171532435) (lf 8264952079822667284510) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750441922744) (lf 139654083887216) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 8560262135479863541828) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 125906229502117) (lf 1144046258022760560) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296242312) (lf 1130538757541249062) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7449960523) (lf 774708756574732316)) (node (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 15838806124) (lf 134704738771093) (lf 134704738771093)) (lf 16443662515) (lf 954868679756505152)))) (node (node (node (node (lf 1138823) (lf 13691543628) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 9298077846437966217268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1099005861554978920) (lf 119311441748167) (lf 119311441748167)) (lf 1135041811574325428)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094074925) (lf 116561655005256) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 140748629475366) (lf 14832804045) (lf 14832804045)) (lf 141304359002305)) (node (node (lf 253979) (lf 9298239963929923944478) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 137998642544660) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 3391829)) (node (node (lf 128104447402121) (lf 109962706092076) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097415308) (lf 972885282054144068) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057627309) (lf 900806791725080606))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 17181016192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144050110474928310)) (node (node (lf 12147925139) (lf 9371900838335818137628) (lf 12147925139) (lf 12147925139)) (node (lf 9298023808193998979228) (lf 117661435084876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827031) (lf 134154915053656) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 1135006073419169844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14430036103) (lf 16845537300) (lf 14430036103) (lf 14430036103)) (lf 15638257863) (lf 3178857)) (node (node (lf 8633859947400709554314) (lf 8264952088618760306734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 794697) (lf 1130533263338471512) (lf 794697) (lf 794697)) (lf 16175194343) (lf 1135014319085289502))) (node (node (node (lf 11208351879) (lf 7084261378811794538524) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 8265042170506912530496) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638600) (lf 14496677976) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304224719037)) (node (node (lf 1237015) (lf 963862689837924382) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 140753998184566) (lf 140752589668568) (lf 140752589668568)) (lf 3260711)) (node (node (lf 1351843) (lf 1008922876038611028) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 1130504672546062372) (lf 110514274869385) (lf 110514274869385)) (lf 132506789404873) (lf 3441021)) (node (node (lf 11142328850567594852390) (lf 8265060175009817395246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632900) (lf 140746884710528) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577380161132323242088) (lf 864790088998453300))) (node (node (node (lf 7453250302387237781643) (lf 8264925057125391384604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548443) (lf 9371909865326282195008) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 101165136543766) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 12416376981) (lf 8265006123018195828766) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 137999716253732) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8560262136579375169606) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 8412526040113556504708) (lf 8264925065921484406828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610) (lf 918841536836894748)) (node (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 891813890416492600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9224480056519836713138) (lf 1080971125838446656)))) (node (node (node (node (lf 1204363) (lf 1080980466318344259) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424645268) (lf 8855446060660679245876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1153052355618406510) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 783713206178758790) (lf 109961632350236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 9298167929425630068808) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 134152767569976) (lf 14832738461) (lf 14832738461)) (lf 141304224686305)) (node (node (lf 1269899) (lf 9372080983420424912926) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 138001997987910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547813) (lf 3490135)) (node (node (lf 128105521160329) (lf 116559775957036) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040648847) (lf 1107993268392067099) (lf 16040648847) (lf 16040648847)) (lf 139104127393965) (lf 954870333990141982))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 972885281047511108) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2072827)) (node (node (lf 117110136283283) (lf 8855446047466539712540) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 131955086458956) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 130857453863016) (lf 1826975) (lf 1826975)) (lf 3326231)) (node (node (lf 8191210140077751713934) (lf 1008911880922333248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528773) (lf 1130537656821645332) (lf 4899528773) (lf 4899528773)) (lf 16040911015) (lf 3408241)) (node (node (lf 11068532865973856059428) (lf 8264961095818015064110) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 1130534363923857512) (lf 5839167571) (lf 5839167571)) (lf 17114718443) (lf 123156577935456))) (node (node (node (lf 13356032135) (lf 9371657643955939688476) (lf 13356032135) (lf 13356032135)) (node (lf 106115288703145) (lf 7822338327135587500096) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 16509943926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345131196)) (node (node (lf 12282159251) (lf 7527046288075924013086) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 139652339056726) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8560262128882793775160) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 10773348927599370608674) (lf 1008923975550238806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906181) (lf 1130537657895387172) (lf 128107668906181) (lf 128107668906181)) (lf 128108474212521) (lf 3359103)) (node (node (lf 131403384971407) (lf 117659421818926) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 891794099207192596) (lf 119311307530437) (lf 119311307530437)) (lf 141303419347177) (lf 12080930868))) (node (node (node (lf 112710479093893) (lf 7822230220953321111580) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564827) (lf 9371954901322555981888) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 134150485868566) (lf 1810525) (lf 1810525)) (lf 70927023841393)) (node (node (lf 14564139159) (lf 8265060166213724373022) (lf 14564139159) (lf 14564139159)) (node (lf 1663171) (lf 138001058431032) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9076897071433748742214) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 100616656707719) (lf 8264952087519248678956) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315497029) (lf 16846258284) (lf 7315497029) (lf 7315497029)) (lf 68727060930605) (lf 1080949679992627228)) (node (node (lf 64325255864357) (lf 105565196386356) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1153022668804456504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724904574675183108148) (lf 13087801408)))) (node (node (node (node (lf 7158066364012550996100) (lf 14228676692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508503) (lf 131953475846196) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 9933258772) (lf 118211661586583) (lf 118211661586583)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 8855355975473992138780) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 138551887888456) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 118760409858116) (lf 8523620447) (lf 8523620447)) (lf 1157564759124345056)) (node (node (lf 121506572181645) (lf 1135001675372658732) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504451858498) (lf 138004548124780) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7047274567) (lf 3359067)) (node (node (lf 8560118005452542083208) (lf 8855446056262632734764) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130856783528078) (lf 1044943975603830854) (lf 130856783528078) (lf 130856783528078)) (lf 9298240007368015970476) (lf 1008913529518686238))) (node (node (node (lf 2617434119) (lf 1144046255204073539) (lf 2617434119) (lf 2617434119)) (node (lf 9076626847213796245654) (lf 9298122883533751631926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1044953870201847896) (lf 14564384981) (lf 14564384981)) (lf 2072701)) (node (node (lf 12147925125) (lf 131951865233436) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 8657838169) (lf 130857722298476) (lf 8657838169) (lf 8657838169)) (lf 3359007)) (node (node (lf 532511) (lf 1008916278968844360) (lf 532511) (lf 532511)) (node (lf 7047028807) (lf 16845553686) (lf 7047028807) (lf 7047028807)) (lf 9076870068535266164902) (lf 3277175)) (node (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1099008059235991579) (lf 16309215443) (lf 16309215443)) (lf 16040911023) (lf 918841537910636588))) (node (node (node (lf 13490004101) (lf 1144006674798854172) (lf 13490004101) (lf 13490004101)) (node (lf 864792845495992488) (lf 9298077853035035983936) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 1153056754067570806) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 14429708439) (lf 9297933719155262193694) (lf 14429708439) (lf 14429708439)) (node (lf 141300197728441) (lf 138553498501216) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 7969885260326791331908) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 95119098552453) (lf 1135030262674980960) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874296258756) (lf 1130511269750145062) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1049465172316979368) (lf 3473791)) (node (node (lf 1071961176664260750) (lf 9298167915131978907694) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 1153012773199806502) (lf 117112149942421) (lf 117112149942421)) (lf 140753663525096) (lf 12214362166))) (node (node (node (lf 918820095354028164) (lf 7527091322972686172188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056371) (lf 138551351017536) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 8560181045397803286550) (lf 8389369941) (lf 8389369941)) (lf 70927023743041)) (node (node (lf 14564139145) (lf 8265096195010743402526) (lf 14564139145) (lf 14564139145)) (node (lf 97926681115943860034904130) (lf 138003205914712) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 9445831971600308535400) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 6715398561535624495238) (lf 8264961094718503436332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306960629957) (lf 17180917787) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873101) (lf 13087506460)) (node (node (lf 93091568025198314593337364) (lf 8265042163909842763828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1107993269600436292) (lf 48934106488855) (lf 48934106488855)) (lf 139104664461493) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p23671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd447104e2d89ca139c00f470985da088c7168e3f0da31b443844e4587060c5a1c0c38106f611d21f4c2f50a5a0d441f442358bce0a1a119c233046a0a1a3a0c6f10e811cae3a3872b09a906160a881849c8714bc1a68dd58a16157a383c7070641149e2938dd48843108423a4e41823a033271fc14d0a5205ca712c6f10e160c82292c2ed0a4a0ff41914da385ae12e46d24249843607e41248e248e4f18ac31685331b451b4639386d09c7b11941c24de78a6619a46f38e3b89d2170a71cc5491b6a1cba71bc4e90c0936fe1758501078e0c0a216c2f5069e36fa215c42b08c610b271ac1a3128538ce2f1851509e538c61e483029c5f14541f18dc09a4f0bcc6934e2d8a4a100c19142418a72012c199423f847e09cc1204e2b805237c2714c5090abd1ba60a586e89c4f18140f485a29c4b053470f4e2389de138c710c4190665387e290803f02e51ad60a68099043605cc06982178d9e1cd435a4213842e09ac1094e1d895e0c942124e1b890e129c264471780ae1c5a70cc0bd09260fca70bc4a90999385625a85b10cd935de16a8d769c270a34144828b12f938461b5839a8c1f17d44554609890e111c26445a38c1e136c304459f8b4613642cf4e0f8d2e1332706c6330906369c2bd81b90e731d4436dc7390db5382e1d0839900da025a704c51f0a91381e0d281d29c0b0f7c23a4e038ad2170a700c06500f937fe2f186069bfb178c28a86068457022c00f4229845608a41434187859e0b4c0c34dfb859a08e26fcc4d709b2170a6fbc467073534860e986351a4137d603280969be712bc23a4df180ca0202317c6390c6e1a8a315c62b09c618ba6a2c1131a8a11d26f7c4891b5937b622c845d07311346179848709120c6a099c4b70265133e2688459099d37ae2468dac9bd31d8c377c2670df21bba112c2250dcf1d743a186e69bcf14cc33486289bcb0bcc28a831b09260fb4685413585a604d2093c111024d378e25684c89bc305246efc147111d3776032807e9bb7045c088807e9bb31c1c39dc7470e75375e0a981a9003d375610e81729ba70b1c1704dd1802613ca190c52905da0c826e7c1510a6e13ca208c0a108220f0a6e6c4a90735372e19f8afa9b932e1c0fa8b369b8f0f3c6e2c74f0e231d0c3884dc38b82025c1cd4dc185e60d646dfc02f063136f6279863b0bd211d242cc859028e24fa6ddc3570ab536e6295855c9b6f0ad416d430185d60c026dac7450e0905660a581588c8718cc3214db3808a012c1cd4db18c660a4c3214daf8a56156a6d5c63b1b5536b625484c89b57179423a46e983ea13f4011815a8d9b13ec1a385488493092436687450dd118063008658810f12e416b86708107020c00380869a530b3c6944da9891e0c1c1c345fd8c7212c4312866e8bf317f42fc84f29b4f0a5c2bd86469b4b044c0994da3895618e434a8da1859619c256ecadd14ee29c433b8a7495bb368456e867b15b5368633f868515c5196e24a865a9b3f0dc431e84b50b6e19c413a856e9b3b18dc32c865b0bc6143c27942e9829e00b428b8207032205b2173c2e904d20b9a6cdc0390629366616a86729b2f142c18943e9882e0cca1eec3dd07d211d26cac1ed050d364e247838a9b230a9c155816e8ce718e43394d8f85e6053c01d801e9b1b0ee423a4d8b8a220dfc18940ab8a220dfc18d4003891e11d2000c003000202aa380c51900760c5a359c7270e0102ae05586b308711b1e3a386c68d97178c31646ab8d561b2a037c11700dd1c7639a871c9b1312246c3c36b070d361631c81870a6e14ec3394d8382a2061a35dc48d0d75031e1548124816b031c05a801e9b0302c4060801e9aff13a43034125892604926bec48f07e135ee2e0839e9af309746ab4135896e044c04a81349ad704446b54d778c7212d42e086709aeb054429e81869ae70a7c1724d7185420b926b4c1111ad11c6e2f186048d671c6c3594d6f8c6e196a6b6c7470df91c5e29e81848daf1d3436b47158e521c5a356c6ad0e2935960888d649ad7125c6b4c29f024d1b2638087270d91353e14e8d4e8e371d1c38d4d11892e34426b2c4991ac9359e37e87470e61359615681269ac715a42cd4d618dc61d0c3a74d5f834e07726aec52d0ab5356e284860709c6156a2b1c4d70c5115862b084d70ac534e614a8d389ab31d5c3a44d57853a0b826aac25d05c1345612c8d149aa701dc0934d5182a605541434d4f834e071a6a6c26d03b9352e31b82ab0b2e1972697c2b31a5d352669a82da9a8f057415181c09a8b02840994d438dea1b863a686e09a830bdc17c84749a7f078c0ff4d3d876e102269dc577037134e624285770c8d34de0d382a3050d34d63a586f49a670a94698c0bb1a1534be0f182249a5b09540844d2b8186042a694c11301ba04ca693c515063134963a286cc8def1d8c16d86b18d621bda690cd210cc9348e07081089a431d7c36fc7390dbd1b763ac86dc9a3f026c00f4d1d822604d268dc3b907e534660b1819e8e971d343a546bf8eb21afa361c7610e521b0a3abc7590ead345e135823a9a2b0a6c1704d138546070a688c11100f61aee15481268d5f1abc35d4d0f89d2136415684991a16049432e80bb0c15049608880bd0249343627484e1022604cc06f80dd0c59342e08881249a1301840854d0786da0e12682c56f050211d2681c3710731) (q (ReplayFast.packedGroup 6 0x1c543b041698a2e05a277ec1c10356166277dc3f307de3be601c8e329def13a42cc4ef582ea076a779c48d1ad13bc624681269ddf0b1412982e29dab00b40b54e7786aa39da6dfc0271daa1b246df411f80620334088811f08e9347e0268d1e9ddb02740f74537809e14da37ec3ad0df914061e685008647013c19146cd8a421b32775c4e90c153ba637586d503713b9e019816a8dfb1bf41804edb8a323b6a2f3c5e703dd39060188e40841700dc28b820b02d93b9638984049d2f00d418a434b86963a5a771c51900760c6a770c2c51a293b7e0d782868adb15b40d744d989d213643054edd88320d2c69c4edb80760c62209c413081e11d276cc3e51b3539e601c8e78872b0e441ca4ed7815a007a102c20502d93b560fb850302b50db61b6856e9da7079411e4ed181363692767c52f06a2157a766c53d03053b2e38884569d93145c0b64ec3804e0cec761815a9d8f11642144ec581b20292761c6c70e62382274fc3b91be51c0e23184c88d8b009c28286c503ea1aae38186ab02b51b161e4830288433a7c362441f883e1082742c52b1d093b0628c816c9d7f0a741708275038d3af628c816a9d7712dc6d2438f81760a9424b8d0a87130e2422e838e9d73163c2ec4da79b0e0dac22c83988a6f076429b8d82864707646d3404180820c8a2b5c25305c106f60de856b1d5d3ade0f2820c9d6b14ec0c14eb388c611ac1cf43ed87da0c6a758c4e10b313abe03381ae9d5b0b2c1724eab85920b92754c2c91a753a9e24b8e8c9d4b141c2ae4ea38912131a750c2d1050d1d06245865482e71d043a2403f807e05ca74fcdb506413a762f4862c9d3712e468e4e9989120e1205bc0b70149140628083029d2f0f9418c4e9584d2090a749c02f1d23142c18b4e8f88ca1332746c29f1a153a2e164812e9d130e7c1b58e8780d201fa742c5d50ab53a0e29687189d03125c0914e7f879a2a1273ec48f0a9b0fc423583868a97119426444d38a9a134c2a54e7b895a04c273cc3ed1a4d39de0258d2e9ceb12e409b4b5586de01ba5a9cb5316aa11d2739c4b7026139c629a8332829b05341904e338a220c5a70fc46308d60e6a706c69d05cd1c2e2568d1c8da71234091414d8e161b4c0a64e058baa15826ddcdad0952387a6d3c537030536162548e109aa712dc16b8d1c9a7712dc68e4d398a7a0cca697c52f06651bc66d684a90de1343e6a08e049a0b0a5c706475982a236123a6c63d1a091d0e31e8d0e8e7f0a5c69d473585e638ca384c0430e111cb63198da68c0318dc30047298a1636ea392c4971aa51926319864882af052c0ab415b8296056a08dc10d02350bfe17582fe860b0bac1824171848e34ba096c10f025905360a681708cc318d433046678c6a199a331c6350cc51be63198d388c8b18cc32246478c66191a332c6350cc91af637c86bc8e431ca439046e38e861b8a376c74d0dd9099e3a682668e3f1d6438f46e58eb21b92391c7350e7d135639684d488af1c8c22b471f8e3e115a390c72508ad1bb6390845684cf1bb41334e6f89d2166a727c1111c9d39b62468de29c3710ec70d4e2380aa388a71fc0431c7d090617a8240830f05440c3441185f2104270ac6391c290c8602183208cb718dc32d4d9b85e6366a6abc2c71aad368631c8da09b23053c6c84d8b85e6362a055c2f30155365e1798d968d77044435d40a5822a02922f7c63b0bdd06be0a981ae8cdb18e4336466f8c7219ba338c6390ce1060e0a88182830305440c0412182220482091c111024504a6088812882df053c0b7416d829e05b20b4c14f02d105ae0a7816a82ff05440bf431585e60c5218dc2f3063515be31e856e8cb318dc32c46578c6e195a32ac6370ca90cce17a833283df05540f743c385f20f0a098c113026104de0898136825f044c097465d8c6e197218bc2f3062d0c4e17983129cbb12d472e4e5b8a72396a2fec2d10bf9021e31c80869aeb015c6ba470185e61c026a5c4951a9538e613d827504750c7e28f82ed1c720c7a723c0d5003d1ade1a386b683970dcc23a41c5838a09b40e54e1f88ba0e7a10bc03f029a391c10b8e1e9cd7005c03e4e6986a60bd420b82409c6315a42cc474188b21bc622e839a8da3144436846d38de21b4a1c5c36b0715034e2f084030446034a35bc0250d9a359c71840d381a618643a086b69ccf11ac2174e65895e10a2731c4b71cc30dac1cc470f8e9a1c3a718c2eb09f638c2191c2ed064538166d5847501420f0a1f5c3eb1c090c0e17583029cbf13e42a44173829a14840b9422d82a208b238bc08d003d0c8e1ff8322845b08b438b4e5d8b823662710c0551c410e561ca84749cb70bd402a842306651ad601f86b49cb3123c1f94e578056018a1d0c36b08e90e761ce846507411cf636985f70de21cf272ac6911ca712ac26646eb8eb21bac1334e5185961a4c17247458952131a38cc5e30c4d1c1628385690ba2167221cc7050e8a1c6421c4e258086389471f43f982a21c5a1fac3f508b60fe2293c0430a4d389671286d286330bcc18c4e4f8926048a3a3c52d0ab91c1e235846508491bf637e874700861c1a722c2c5047209ac170418f8a62063c6eac35b1ba905ce10d81728da30bcc01a8e448a4f149436885269c9b0dac1cf4527829a149a725c5eb0c5139262f58286826704cc6fa4e478132034a710c52f05ea) (ReplayFast.packedGroup 6 0x3ffe0a78033003d3ff62b486690ba6170a0b5c03302d53f9e2838fe69ff7100451e4ff981ca04120b5c513037e05aa7fbc1110226213a7fac11102263fce3b981390f353fc64168fe58ef604f43d34b9f9fca2e7a767c5071d9d3fbe0148b109b67045408b8fee88e711cc2348db29fc7045408b815100ae007a766c1c308e604442308117010601f401a8384975703fc1084b9b822a045c7f14b93890a0a643234b8f80ae3b325c5cb8b17560cec1a38b9a97172e2c5c98341171d2eae5d58b9e9fdf137426f801e97570ce45d54fed80ba007a7f5c33f068a2e2a7f4c2f507313f9e2eb855c9fcb0cdc5c94fe3829e00b400f4fe1850209dc08b8113012e0e5c0ee4daf8a0e17446d74fdf84de09dc1704fdd88e611a41d14d7f9afe166a7edc47308d20e627ecc2191c7d38b608a81171c593f5e27085a09fab19ec5124fd3843a248a7e8c11504ee09f408980eb01ee08ea7e7c41704793f363638fcb8e621512300c491054e180221cc3fd08721492427c149109d3f260ba825503413f1e2bf858709e53f166b2803114653f0e1dc843d07e13f0617982f707093efe2c2857d09e53ef62fd85ff09e503a616784b301d236927ddc4e309ae182a7dcc2cf01ba04ba7dbc4b301be04c27dac4b301be36927d9c5151cf20c6403b81289f6311ac23284289f5f10fc7c3484f828e05044274fad85920b5c3534fab868a304a7d4c177047d3e9e26b84e10b4217627d2c41307353e8e15686589ed312647b44a33893228ca7d0c0bb04253e7e1458f6c952712645494f9d84aa05dc0cc4e4f817a393a780c2a51e013e662c5838484cb09947cc8a509f371a44551c5b315453e6609f88f29f1f18947c74f979406091c5174f958b4633327c3c0bd07e138e60ba8e3903b93d8e2218dea9e8319d470b4f3381c60422790c50d02dd2a8e16a8670953b12346994a93817628ca543c48b09561a342664a33855a342a518c48b1ec5272e2248f4e938f0b2c34a8f92912b1a7426742659e4223cc1328894938b129c26541818a76060244ac943131e09744e389cb112a3dc44e2829f05363e1a4e2c25d05ce19d43338a031e6602ec685849702822a5c4e28a87140306946824895939609745498a01027a0a6c51988951dfe197c05d8d0b09321a7a4e3c9c713973bfc34e8a9a938f09744e3867505cd271e54a8a3104ba271c51989cb05620b82519ca9d05960b824e5c66704ba3dc4728856b1546272c7a08a32938f2a545188a9b0586199c12e8f710ad62a7c4e38a2f1e8306940f18f409e6302b4796c3c1014928c614f8f3284cb23cc1328f308ccf0b1c6aa426591e609947bf8f2c84cb2a84132866714570a7c2b546679e5a23ca132c8f305863c844c78667027221f414f8125091a342c51580a7017627a4147826514621a6c7bd85711f2a0b1c4d981a50b4e3db40e986dd0da93e5634d82e31e5303f42674265851e15dc33b847f0bea191c3a787510dc61b6c39f8f6d04ca26cc0ff82c7048a0b82333c8f30cce169c09c89c7112e0b1c14f8f288ccf3c844798667131d3dee1508d6e8e5b0a8434d82e48ccf04e47bd84a505861cb43ad86c10cce04b430880cf1522224625384430852116c264472d8e963e542538443099211dc24684890916226444886770e593e565488f7b894a0b0c30b8f7a9f270a6c12c82e29f23396c69c823a9ec33d843a74f8f81ca08f27c6c2c3094a19927c5c4ab09953e26165868f05c53e1e439813d13fd3ce61658f389e533ca41704f6b86e601ba780c0bb02411af61638d14852b0a5478085f50d7a1d547b54f858d3619646b78eeb8a1e3bac2ce4e3b89c638ea7c1c4830c8d3e062f483c29eff12347294f7d89161a6c70b4f7b81a2199c361812c9ca71a547294f79891a385a7bbc4891ca91d8624387609eeb105c1994f73853e0b8a7b8c69905cd3dbe28b85130cb93db60d281b89ed715ec24186489ed30ab46b74f6789061cb27b2c36b07091b5e156812484c30a2c36b86f505b6098c13081b903fe1b8c36c46d78dae1b847b24d618bea35827b2c1b904ca07fa7b1c6971c2d3d8638883d29ebf05f46fd45818b1216042794f5d8572198a2b5c2c50ad53d6e14985f50c893c8679088f29eb309441704f1b85563c6a7abc48909913d5633a84ce9ea705741064f518b4e19927a7c4cf099212ac3504f4d8a220c627a5cd490c891b9e37386629daf123476b4f498d22133a76bc6bb1a1600c40388ed69ac30a4c6b086449e37122c78d4f478a2a0c5a790cf21027e29427a2c7570cc93d0e1de80a49e371a5c78d4f41821e18cc23d82930dd61d2432285f51e6604945474f3f8382144c0b64f3d84ba01640844f3b85960a7479cc68f05c93c867908f309e6f192c0e14f35853a3c2a799ca95027a225a798c14115293c867908f2c9e5f110c6d64f2d8272225a795c4491b593ca612e89429e433c8434e8d1115360eb45454f2780b2068a792c32f01c610aa791c3c3023d3c86246829d1a163c7e17380fd0e893c762468f189e3716346b74f198d3a385a78bc4ad1a513c566d5860a9e2709741fc4f118c2e2b426b0cd6103fd03260648d0a9e1f15ec4604f0d9ab21912785c2c705c93c261ec84749e0f12347464f058c2e198a781c1e30dd51d8625387609e030a3c23e811b8152046a77fc25d05cd1d8621d84ca8e2b))) (q (ReplayFast.packedGroup 6 0x2e6a85bc5131ac5073e16086dd039d41be05f906e93370b2c85b41b5834a06d22c4c5890d92266a865c38b070a432601a8e00a18f0b2c3498f92a16b42d453941d38582169c0e950c5891e0e12861c5390c51291e15d82c1148d430625b8d28a17f0b2468a50bda0320a1a85dc39f0b5e13cc7e38515070942e6236845f07e142de34990549e4f01c4793801ea16b41ec57050b38972350284bc52b212d08261048a32a16337d40028ddc83b7036c73941858b7e06140ed4f5f81c23d7a100c27b0402070a857c6371bb6021c25c853320e142261518165211142b616482e2a1571194854c07100dd429e1158e72a14b066c2eb82e6a147160481f84f2a073170472e853b20713f867f081c0a14336940268d1ca13f0a8c0628075024142763a4909b8eae3c12099c113026604ba84cc22b025d425e2968672a12b0c94849c4af0731424613d81c0a07712bc81d508f808a018c0038096a11b0f0c23a5075896e369483a8d1ca11714cc71d8628a11300a40e04eb585960b8a37ec0491d69141628280270df916262508f5082cf16240b35087895e0b4431290808303387c213417f830235d40bf80530855405e80b8adea10b12e416b8758a107189433950818b6219ca83fc27303ce41f61158d1ca0f719fc56c507981be041283bc579156941d606a822aa07740ec2135073864a0d82838cd411b3941be0b182128b7b0b542de81dd0a76405282ac5b120a941b625a8e4ca0d702fc106465b8b16196a834c4b50b622daa833c045009a040a832c0f71b490cae071832b0855418e2d99034a0bf12dc2da905e871b116c235838ca0c3030c0f39056a0bf0254726505d8b66021a09bc0df026d08862c78ddc839f08840e74e4781b6391a82dc04500c506de2bb81a5036d41660198080a0af03547a1422b812208aa82ac4b50ce1414e0858105008e018a70cc43f0772386276bce4d06d6024476b5051890a191a38bc74b0c8d023e04987168113023c044504f82ca02fc109504d9bea00146f8504b897234a2824c605042102ce05980c5003d40d608884b506d6125c81a8398a037123c80d4e9b860e0e222a9c5530bb11d663ac804f1d35411e1a9839aa08b09ec136820e8113022400f464988fe1922821c829105613ca820c577132140fe1b8856ea07b0dac5b550118c46404281dc46b073140e60ee902f03bd40de29c862ca06b18e46cc84750a7217a420e862ca06700d41b3502d9a1640b40935031856e0acc475502f809e0612816c031010140ae0938d0b006237c2814c1e9050d409e26d84d70c5940961438d51035613ca7f4c2f71fd1408e0298758a04300d418d501f8bd213ca80ec4b50cd9406e1838384a03301ac0d750178d0a2b6280ac4b905ae19ca809c47f0aee191a808c61d09e50db60d5836c846308c46d24f8788963e1a807c6db1f3d40361838f649f0715d47c1500b8aee3312804c5ad0b5e13ca803c2a51a153fd6257839e82cf0a8c0b38feb834e070a37ec3b10df91aae7f78ff48a07140c3554ec38a0a3b0a7d9c5151f653d461608f509a7b127469e45298a0614a25cfcfeb173d3e3e1688f8e9f3b01647ce4faf87723eba7edc4a51fb53c1615f8f04a00b12a47264ea389523a8a801c48907153ff62998ffc9eb711fc7ad4f8985423e22280c0250a01032624980c8869700e41a54edd80aa3b72800c2c90e151c9608887248bcf0a7c0924137896e04da101c5130bcd0276101809c87db14541f64ebd80763af27d1c4991f4534e602b8d389fff18dc08882ad0cba16442c18475077e13ca7fac4b9010e376c69485330c593fbe1648fb49fc712b422484ca9fbb049c7e280809fb70b0c3314fd182ea37ea782c4a11e093ece18984971f6504de1698095026d3b5e1cc8475163714e420e833296330aa476b445396362c6423a42218eae1994330845304421baa7bac2a502493bd634c8d709d2712b434e84cc9a7b10cc69e4e75859a3bd26edc4b905ae19ba6d7c0dd059e08e25cdc5b1010d2e2e68e826496d72dac1cf4b758b2e196a5b5cdf500a20e625a5c2d71ce9179e01981bf02dd0dfe1bc837f08e9027604e85e687db00e41f64af39cee12bc1aa850b085a3a4c24783b907411b26247836b1d3d165608a81171ffd11a602a8e5b08d114a60fd815a88e714e47ba446988323f42230c04d01d505660ac8af286bb09740cc41599fde2dd41ae83351622376c364838302b10d765888fef06ba2dd436884611c5a012c0228469171614ac7ee446996ea1b240ac446196ea3fbc08b86d10d920d7408a846908c214a423980630b2a0bd47f1801f033609742648b4a8b2b2dd4364835d17160562294cfef1bb62dd408b811100fa16542944b4b9fee3fd21aecb7506ba0bd45798fef00960d4c7f18db31c5a2c445cd90010ab6018c07f819a8a5340042ad435d86ba14a45ba811316221b447f5826486bb0d742948b7502262c443688b9f04c914a66d783591fde2d2c5ba8111022e14a45884b4b96220cd40ac414d808605320accb4b16d6009c0ac4daf86ba2dd458883630a2200d41c1844b06351aae28081fb0d550d766d7835d15e536be5ba8daf1fb54006088811700fa3f862c7807e9ba301447f046c98222045c294c1bf00f90c0600a8dd082b32dd4088811700fe01f41ba81b1037e2d2c28283010d9205620a6c5290299) (q (ReplayFast.packedGroup 6 0xeb440342619aca01c451980ad1f8a20a441581db120d07ce0ab85731aca28cc05680a71ed215c47d1850f0be22a4c7e284990222073c09f8637090244e433f82030ae20ae431a8b7f190e162446c88e111ce0a2c0d2826103e63ba22c4c67f0ae212dc6948d410b1233242d3896f135e26dc1304589896e15a42ce85c309ce14d41158e10890328cc05680a70be22a4c7e282ad022218dc414882b120e267c2c489db09020b4c883809d025e0a1c0d68e468b13285c1448f9f0db21b8c25b8d291482384c69f4573839e051445c411b8522046a240ca33015a441c7dc411b8902046a210c8b903a304e4484415795be074409a86d515ba055c56c8245039e051415c828d05b61bd43a58f83117244dc1468add048a0ae416d86f50e963e0c3798113096e34a42108573201626422b9c4b71a52044c1c785891241108612282b9051a0b6c37a874b0de6096c2c489dc82af1b540ab8a75027e242c09a81570daa29d409f890b028a22ec558842114ea051445d8d11075a2ad2210c9df0b4e29d456e86a5199212dc6b18d29198a291483b8247071e286a0abc15703a32f6c0e7c6d514e5055e09a81cf1562055c0a281d110b6344489f41d19562055c0a290c1039e1b5456e81d1227a10841d680c70552201c40489cf154e341450480bb213e057483f820c88430eb444e41d182ae05140e78d111171055e55886d515821b5449b86d5039e34444468ab1137a430451389e115ba055c14c85a720a21d241d887570dba293c33081d100c208745fb415795621b544de85a72182073c0d88add0ae6220c0f8815d0762293c0308c1717aa2f741cb853702ae302c2108bde91072ac436a90c115ba0ec4527806122122fda0e7c6d515ba2ac40e7888311de2f6e09f8908979f125c05c913495b7035c6bf48ef91de2b061d68a5891df26143f587ed10a20e3c4f98937071e15dc47783b104ca01845e78c1517aa01dc03982030126007c5ee80ad03ea2f6a477c3b104ca01845fb485191de051409f885091df223409c88ee91071b5456e912b027e236486888e0839f04d40e746f78dee3c120e7c6d515622b748958145051a1a9425b8d29039e220c662859f1ac60e3c66485a7136d220e2bb8d7b1fa20e3c4bb41cf90ca220c0e7886e95631b545388145027e22dc483914114822ac409a80c715820aa456d882b105229c456e89db1a0a285c05d909f20fe08340ae895a9a0b0a341238f5b1a6a36da558c135133e2b6c5388add13b61a940d28e131a0a0e3c55851418daa29c409f90c1120d3aae14e8eaaa27f0eb44a2513d875a28d236ac2e704ba25720e7c5a70c6a15dc0d281cf0daa3db275dc2c91d7544ee0568a32a27304d448441ff851207fa89bcd11156541de6bd9077134544d603b8122a20f3f1404449b7935e091c4db4e13a20e285a2c4c2d915ba169c66487571702384c6b18cc5226a35ec2bb858912ed44d631a8a45134606940e745898aee3d6c2c4899483b708ac0ed801ea2670f04052827f08e936f629c8dbca26309747b84267834a0a3c133512f853e3aaa51cca450bea28e2896c1a51341358e6b18569222144ae4c28a7514e22b7453b90d1137941066bd8ab5134615e456d4d7b9af615d48204d7b9af6267a894c4b70222354424b872506d6351483e4b7585562dd2893c0f51b4944960b0819aa247144c2cc4f038032004c04b436d8cd20db48084d7d9afa37f41f942bb85763c0a764c5ed078207ba32bc58d1d92195a884ca732212290a890c1ed047507f60f181fca23f3ed431550f9a1f2290a88ec017001201fa7acc2c51eb1446e1928364a2330a4c7c1511782be01740d15115829e05440cd5113805201fa888c4d70b8535561648d54a21f07ac11e510d853a0b92885c58b0ca944261238a18820f00a40835107848e2902882c5e30c51420e1689082a20714bc27950cb892a162c1b590caa2031a2c5cd4e6b896e09a468e4e41806239ac7204a478bc63eec31449e1948e26dc15f89e0a1ff266c5394fd192fe091c4c24d7f83d63f420ebc3bd077607ba035c1d700d5089615f8617044a3c120eac50f1afd07460ea826303a140e60d390390b82357a87ec0d503dd3b0601d8ec09d93071c0e180331d910826153820905c543ee5218ae121f3185c5674ef5858e3bd20dcc28b037117365f685cd17c943de0078005010143d600d800d00f941ae0b1906aa1e7153c1938362a1e30b4c17250358b8240d26bdc57b15612d5625c809506d635ea321c1ad00e62d520d9c1b30c8506062578180a017167c8058ab0a1df13a4270862ca1db0c1c6be46a595ba1a9464d4f6b835a3daa875c15302a20772874c2970aee1cfc39c86428b7316e42df84f2a1cb439470050e789c2166a814c63b205143960188033042506160c281dea02f405c5394d8d891e3632871c4b521aa2dac22e90e186e640b22b6c4950b160e2a104c2091f4501ae035856ca1bf437c56f50af893204447b490af0ad2021a76bd015097218e476b50df95c219ec53950dd8bc6158c30250db878211d283ec4b71a8241f286cc1111a82125c4044ee7a1ae3b9c10650d7841a145c10850d5896a16c481e507f896e41fa869c2a5018a084c0198120a1a3169c8688df9199142ee1b980808b5b0dac1cf85ad217543462bb85a7198a358c66450cf892a162c32e50cd8cea) (ReplayFast.packedGroup 6 0xf8478448658d262192483c8b3028a29b247bc4b5202a0b5c72d8da491df13c4273862c91b30a8c81248cd84d219ca0ddc1bb1ae922ee0a88198916f002c042441d872a14e420e8e9c9057144418948098a2240823f5c27304d208523acc2d10c3a44822f4c04b0b0f00b40314021804202cc281c6931aa6213a1b6c02d20b50d4631c81e51d4108c605f80af0455008634980b30042213a0ddc5b1096a421c16883330c4619ca010c5b1096a20ac1b5839905ae405401084231b4900862d884b510560dac1cc90150a720b5c08980511fd218e4199855300420a8c2c78d51116e0db403c862d0fd608ac0f485e3037602bc10a40218b6220ac25a836b0732014480a85390666025416b81131fd202cc34586930c7208c43ac862d0bd2178c01085d706fe21941a88e6920ca06821a8c06106cd008619a85d9116e15641a88e431c0200c401080330a0605244048a6c8a0732bc64f8c650a063212118c553202a14e416b861d046222ea2a9c5870aa522ee0f2860521ca22dc7e381511b5d22de2ec83890ab2390a444c33309c60f0a441cdd1072921960a48938883b10741ca482b81661a4c0a3814901930eac44440b3854a03242d884b501660e7c22e8d328fd719cc81490368e1309cc339416789c6135c30240b381661fac3458709022218e40b34709854a1c24698845d20d23c020b3c2d5207234dc0b3815d1c4e096c7d040b3871e02cc16a870910c920a61998398816716c425a8673054a18e40888d510fd620ac8318093011a02cc2778882816712d42d887eb054a18e40888d510ce620ac8318093011a20a4059488d8292050446640b3854a40b422e8fe9073202cc29c8e5b024218b40408029082e040a414c2a5205a11744148fe9110707a42f180b3042a4164090482b8e1220aa432d04d1e0120ae15285b121c63c02414d095206e0e62404c43314c91fae15280c905a21a2c2d884b50fd619ca403c45b01491fae0f282a50176093c3ba43a388d60e8a3bac2110bc6435c8244709a096354c04582a50c720b5c89484b51b4a04d42d8901502223544384909f0e53037c83a84ef09ca18b2384c2d71b4a405415286390222354481680df1e0234348138081035e003481484f30a7237b2371c011000a0332096c4a301a204b2365c491096a367c32a8d6f0bf209a42dd86708bcb0cb421745899ab2191a10cc1e304cd01364038589009a05da0f9c13f11cd05f6070817d047d05de49b813f11a1055e08887ea809b07cc0268a930b12201c0bb81f3009a3e8c7b4850f0222055c25a84991aee442410c866d0b6e16ec3658c4b1f463da428782ad18ae28cc09280ef01fa182c6238c4f0bca10042148ace8d970e4c6d583008433143c15685e3024a182a026c157096a201c2c49017009a09a433786710a6631641cb8cab0e520862026c807202e05dc0ab84b503e61b2c337866d04e6013412d80bb041a057485b838f20823312026c157096a19b42dd9017199e16246bb81f32212326c62c8537072e323c65587290e1231ec02680ef0ee91b2e403901718b21624403901702ee055c6bb81f30d96096c05d86e302420e3c82646cb8d9633340928ac314e628644ee8adf1a0a28e210cc26500c22fb20bbc157096a07cc088863905a219bc33886230b6e05dc15684991aa241c20bbc807202e31642c48157096a0b44338866f0c4608646bb839719561ca47128c8f02ee37d46174729867e0cf419b8cbd19661ca4652480783e60a7c75681568fd7126483846cb8fd61b2a3f6c5170c0d1b2e2f1860709ae1b2a3f5c5a31bfa1e7e2498fae8dc70aa405d815d0dc604847d0820d024a427c03885e30c0a05540f281e709ae007c316805901c604023cdc29f1d690c06781830109e51dd66fa812088c31a9423046e38f3e04fc3f6458983e6055c31c8ddb010e12e416b8533225e1dcc6a98da50eea162480b8d291f6a035431685eb0dc60a94884825f19351b8e0888d51050e1b8c03547758eea055c16b84b91b4a354c0f98773225e376c04385330c72162480b8fb501aa18b4278822b00ba2fb23bad04b02ad1dce16b81110c720ab46a890ae8dc708ac36cc075017204822c4d0d9075a20aa0f9c6e30b121b8c3b9877510a2055c16b84b91b4a035469480871aa614dc7da8ddb0a6607cc316822b09b6057c02e86d90cc11dce3b981450fd51dd63ba81450fd91b8e0ab81f305964432352c0170022025a2e6cd41203e11d2180c3010036025a240c39706bd07ce36a858902ae1b544288d53010e12e4694853705ae36947da8ddb0a6601ac08981f3090218e431684db0bd60a1c15391090d4a03cc37181930b991b8e36a885102ae354c6ed808705ae12e46d280d50a6634a47da862d09de13c411584810a6e136c31c811300d617ac14382a722121a9407986d9a0ca06742ad839706c200d45e346a58cc236440198c248cc3066c0cc80610ab5120636a88510daa15cc0ab86d51bb6021c25c8d2905ae3ed424081f30a6615dc80b8d0d0c5a331426d859a8b1324dc0a2885a8ae722ec0a28a74890326140a2886484c3096c0b1805d033107ce5388145116d073e2f581ee82af2b840ab8637039e04fc2b982ad09323e8c7e28a331aca049405681f316ea01c46f282610cfe3294240879b0f3e23fc47b801f05f6099402d8bec8903044425b8d4103b6)))) (q (q (ReplayFast.packedGroup 6 0xe1251fca3f07c62c0a51fc3e3050a372a39dcafb06762be22c3c6370c721a7a1f1c3e3008a119c14284710735150e5d0833717290f8e19a803f0b0d0a1619a8b29147e27ac19a803f16062be475e8701050a13dc2a18b050b1e258a142c14f147e2be428c84ff0a6a2c1c23382f508be18f423882851b7a2c2c4f58b03066a3b6c1e284ff0a3a00fc76081f10692172457f83e3161217842fb873b1f9528fe1a28a3e965300fc2f44a3f96e627ae0a7850d0d69092631d86390a720922477c3f91f9e34e2280cd670a011fb631e863b05ea23ba39ec63b0c7214ec11b86308df718ec31c86fa8e470d2457f46fb8a72105c31342078c7618dc10387ec8d9f3e5c528403f807e2bd235ac63d0c760bd4881461985ea36f22f9c52f03410c861f186048493105c3184191843a088c5a0418984e209e431b863901a70b84350409984362d2201fc63b04f218e413f818903220c8437d8cb3047200fc861809904fe09e411c84670c7211b4213862a81330cd473487351db609fc13c82390c7210fc315403f99661bec1908335032206246648b9d0e6a119c236842f1db638bc1e283e5007e2e245b38b49167209245e2403f84e209fc1088caf04f208e401f8b5d16822e0c5988b870132034a01fccaf007e2cf45b08b2d16ca087c20181f913d500fe10e803f168e2ca45a184f903f2178439e8e3e807f00fc36787230be6100c5d38249166517ce10e86370d6a28fc4f586190be62cda5cec46708da10bc13f827904720cfc5ce8b8316c22d0c5d4821b1ff5332637d83211992340e1a48b70999332cc37d8321032209c4233827908be0b846d2834516da14642168cc91a1611244284cc98a320d2a662c13f0272223a428c84f10a132ce07a8b7106420d2437d4735867e0d145c646fb832a2dca1f3c5170c090c860ca8b7307ce06440c483208837132431743219a4a09e413f8b5b16d2148401f8b3f064208ec5be821d1c7e2dbc07a8b7108362db41a78a2e88371adc0768b2e864334945b4841b0e6235b46da863d08e20a14233845f029e1bec5b8832116de0bd429c8dbd09fe144c28b8b6d16ee0bfe17f8b7a8df736d473486cd86422dba20dc03f167e18e40a78cb316fa1b345b88e6908362dbc7ec862a87cf06440c481950c6e053c37d872f16e62d6c5b485211cbe2dec28b8cb316fa1b345b88e2f16da1c6c27d83c506060f9c0128b2e8d9b148472f8b7b0c7a1b345b684d30e6a14cc65ec5c916f132ce2908e5f16f6134c2a484fb16da13fc7178b710a4e17245b7853516f113fe31e863b029e0bcc28c84f285ff13fc1e3837705fd32be28f852116c1313e1508c4e80c70124016818900c532ae28a8c4a994b13ec19d8e08991f0a7c0904c878912385a642cda504c9223625682c91b49000e1b5800282ef22340bb4c7ba0b60e7262cc3af07562a22371c6e31cad060e0248182923f15e448f4c4f8d361962625c4870876346a623c2cb0d3d309614e856a8d970dac25c81130c6e1b2c0438ddb0b22160c2dd85cc982f0a8434c865a982b091c16d4bf78aa217625f2c5bb096a0e625efc635034a37a47a84bdd9eb617d47b0486590ca0e725eac4931f0d0af6340907a825b0af40964adb84aa2b6a5bfc25b20dd2b7614f90ac958302c482b4ab5890e3f8a294c0230a512ac60468f6a948b12647ff4a4189163e1251cc4af1f49034e02180d2941301547c849e18832267a281cbfb068a3032057c0af0a05277e2338471073d276e2ea839c939f12bc21343a388c60e8a4cfc055066525be007800500f923be29e84f2919b00d418b4883a1ee049a432cff5066520261c188088e530dcc7fa41ab89e606ac851455397f6154c606470997ca2f8419d8be28dcf135c1994693802e0024040457f829e15fa30ec4990cb9180e1fe831e8b43119c238839884030a6c6e94165854605948278201041915fe0a981c28aa70cec60145038782267a239c7010626366c28a8212883b12646b280651fb90fa62878e370b410f86062831484c3142c18c4227857e089a126c61714d9089e373822684030a8c1004241828206ee0a38854818b0a9406280350241032e24a8384816f079c13f81e9211902ce24b8384804302cc2818865004202cc34585b1096a1ca405b836b073201440658241037611cc72e41bb8b6212d41b5839900a2123c31c8b6b0376361c1eb8882848312d42d88fe906d60e642ac8da90aa63ae42ec90d50ae215fc16a8e5d21d605644b740cb8b6212d41b5839900a2123c31c8113202a3b5c1f0841d07d236a475c824d21c902de477872910ca008405985b1096a3fa4065804501f6098412d843f01ea01746ee8b1104820e64705846b05aa43ac05b808e8483011425a8241119a1c22130c2d7224d032e2d8869301660084432872911de213c25a8fe90226405404a808b04b610fc83088bb0456098483780cb210a34e429d86031a06187245dc14f1175032e12d80cb07c641ba477c02108961ca62d8869301660084432825b018634ac082805d109e12d416b90151f6a34a447787288197032c0b1803c91b30c5c00584f28e1312d431c839106660f8429c8709042122de1b590c51c860e6205bc1e7016d187631c81e505a219cc30e901111b222da4dbc4df09da16824cfc1e71d89264626b8fd692df16842478dbc9243001c002809687c3) (q (ReplayFast.packedGroup 6 0x3d6a2e7c2f705e63e62292c5cf116e14942674737828a1dfa2e7c8b709ca13742ad8dad091a12242e78737127905b60ca816c8e6f0eb449d45cf801a36b4244801b091a01fc27584dd0916166426786750a260bd41798361116e139409a85c30aba1a540ca81c515121efc2e787370e962e4c3bf45cf8a26139427585c3099e19d428985a5116e15042e789ea95131e0c0a287fa93d7251c3bc81450fde264e34a84ce928f044424683e6927b1dbc09c879292771e9409c87788f7f1efc406857b0f811efe2ba85770f7d22de2fb82f505e60d7c40043cb8796329a3d9c5f710011eae0a087aa8bef17dc19e82f30f660bd464e47b3868617de17985f70f651ed622c8d0a8f670bd465345f7866e327a2ecc29d1ca116fe25884748a8f0ce41a08bfc8a4f0d1c60245258baa144a28cc4891f81144e2548fe88a0312a423a44ff898a130c6a044f990960bd417b8813075212d441c84e18b620e621f3c63909563502180ce6306010c161e6830487c700a481943cb9962100c63a435389ae13842ce42ff853e3c2a174cf17223d0a164828435120108161f88f4707e5071e24384c8808715a48888598807f009c181403b8916313a012c04116810006012803f1d8209c413f81c7000200ec71783e5175500ee01284ff007614e417f403b804a13fc01f828508ce11b401d895912860ca4212403b86a6000401f8025038e00ec28c82f3050a18ec0a7894305d20d3c1838043040a40241f3435380760f8a174c2e90a02071a174c5a50b4108165d183fd198500060e380250a320bcc31e863b085a2c8c0004043974a2f0c1fe8bb08003009428c81c7085a16840128519038e37045b880250a32071c21684ff0a6600fc142800107962cbc10283528003009428c81c7085a13fc2998001007e3b040f8828500860ba41a943cb804a146431d8637079618145bd435396de2da45ad852716f9010e5bd84f916de2d6c5be80430bc214946ec85f68003071c01d8025007e00041ad83528003071c280803b004a13fc01f8ec11d7a0a143808edb0a262dbc06183c503e209c4233827f08da08447178b730a5a1584212858f160a2cd40008bae8a27009476d8701038e00fc28c846d05d2081407f8e58838f00fc576803b95ea00fc0128ebd0ae20a0c13881c70a26140401284ff007e3b0401d82f308e2119c13f846d029e0e6c2df804500ca025c6c782311c8e0292289c5a10a0300fc012834f0bd1106e1d58ab685ff14cc2d0416b88ce117c20d402595fe00940a782ff0a1a27ac5c6816b17460ddc2d0863d0c7614ac40984f282d700944f5816a85ff0bfc0128b6e82d700fc0b58b1685ff00fc17f850115d90f8e01f847108ce117c23683e28a03012c01682f515fe00fc0a7850102d62c4a280c27108be2c7c3da8b26887303d46424353976a05ac58e42ff85ea2bfc142863d0c76117c236814f0a2610e417f8b95176e0ddc29a84f30a2e2ee41a98bad07de0f1c5d6846708be132425e8aa686a7119c13c893c85ff2db401f827904fe0bfc1fc835309ef39a407a80ff04790d4e17f837706a6053c3f6851717662bfc01f846708be132425e894486a7053c17f87ed0a2e11b422f83ef06ee172c2b88aff06a617642808bb086a70d4c1e38b7086a700fc5c785b515510bfe1bb85cb0ae20bd457f8285007e18f431d845f08da053c45b853509e6145c17f8b6506a61ecc5b1435396ca117c236835301f62cb41fb8e7e85ff14841bb85cb09ee24ec2a383530e6235b417f8b70927b0d4c1cb8b8a88732bfc01f843915f1144e2898af906ee171c2d2857115fe00fc45bc5d9128d1ed60328ddd003e02b4685451395fe0a143da85170b8e16942b8845f08da2db42ec8b7b06ee2a241a9851316e11ed62e385a50ae20bd457f82850c7a18ec0a784f316da17641bb832715111ece1f783c71555144e1f78501878e2aa2229c5750aee264a1f3c63d0c6e448a105c4711bed00960128b6c840f17542d0402595fe00fc21c80250416081a1f1cbaf02d6114a103c3e3014e009485c831d050a00fc103854106be24f41e483cd1765081e1f180a7004a42e457f8285007e1402012c3e315fe0a1401f8025040e0f9c280c8b7079a24f43da8b77007e18f431d8637029e05ac2898b1d09e6153c2cc43e787c600941038285194a140445b42078c7618dc1f3402587c6029c57f828508be11b41fb802508ce11c418e8399029e119c31d84710c7a00fc142831d0a2e1ecc103839b064600fc13c863904fe2c844ac896b0c22185c11d89348f6710f421d87b3127624fc27983a9128216bc1cc4b239b9e1682590c03f160a05ac59186391d062dca582c639176a3a0c6614025878a009427d83031ada1cc465248b7807e2f040b58b2088730ddc4a443e387c62bfc18e863d0c6e10e41bb88b70a1a2ddc2cc85d10b412bb65828aec916f0ddc45b8b2915da00fc582c16b16092ca61428b0f88ce09e4583c0ed190922de18e835f01f60d8a1f1c3e308732bfc01f894887c700fc1bb8b3502d62c3a000c3fd000210e2117c63b0c7214ec1178628866b119c13c8c848417145c1054205806e0812105c03f0c7618dc10590b90c090a1619a83e3116e1c041428a3f866e2be2142c3e3050a2bea45bca3f066a00fc2338aff1d7a13fc76d852b0ac2163c45b4aff807e11c422f838702d6) (ReplayFast.packedGroup 6 0x8b40a58376864318ec31b851506410dde1bb800116b62d342908cbd06920d1427e854515ea2dc45b687311c5e1b1c5bd852901fa2cba1bbc38506ee0e5c592438596e62d6c0008b4d09fa14842a4872f1b6a0e141cb86cc845b08b4592832304aa14da116c14b0b420f1c116818b15e908b62338279045a32121f7c7350a850f1e13c827f16e60ddc1a4853d15ea2dc44ef818b09ee40ba1bbcb73067e2dba182c34916c5090e233827901e63212117c001050609c40e086d109fd081e2338279087106361e285a2829700345c0863d0c76081c0a88531031a08bc27985611fce38a427a850b0baa00045a68b7916ee2db45bd8b7d0296009c2b2837705d6148c2f084d50d660c1459780f915e9081e5c08243040d0e1613c84671715090e297847108be11b412185cf1c863f9c71483ef070a2dc45bb8b6d16f60ddc1a183c71509090e12185cf832e2bd2121c6fb1c4214bc7218fe708be11c41c2827f04f2090c5ad8b7716fa2db459f8377044628da103cb810b9e081c0cb8b6f0c7a11c4233863907323a14295850b0b8628fc2fbc13504c9173e10385608b83132434f45958a5a189a19ace5b066914960cd89348a33135c3134513813e35141348d0a89df0dac25485c11b3240d480283990c461894049833288770ee421d83ee89d716c476b427b84f609b410644e58c6e18e435044e1801a1654588439b81763d4a006c39b1062052400687f689bb12347a043e7895619b21c4c45f08ce133200ac4b905ed00361cd88310efe0e6c4188015001a3444593424b858a092a0ecc49f1ea102161638d5e802b00341cd883109ca13bc2708085071218a41f382c91fde34540ec8aed19960054063877e87cf0e6c3d588308713309400642f9853a199a042c00d010a163434c85da85ef1a3c6d042f58cf23d9a125c24b1da50bce1608bde803703fc079842a802b21143ed85f5103d00360068513010a13ac27284dd05ea13bc179801b0712125c14f8d0b0f3203ec1b1855d0cce005200dc08505e6144c17a801b21ea369a00dc00d073620c42898c1705e60be424b829f17aa34cc68584e107ce029c04282f505ee211423d90951cc605043c5401586020e72006c0150a26021417a800d05e6006c03e8da6802b144c40082f7053e125c2fb808509ca0bd400a801b1a16398c432809701fa374a289c2f5010a0bdc1cc84b71bda003400d8081073620c46b48b2289ff0a0c59a439b810a144a0ecc7e11096185c4134085810a0e6c4188525089a2002042c519010a0e6c418848d022214940ec82f505e6175427f82710e7603ec6854519873620c47bc8085873620c4042848903b214642e98e16810b07641cd88310cd61a7400a801b010a3cd488682c9012e173a042c66b001a006c04281d9073620c434e852505ce1c9e07f8bc68cd71cdc3fb45cf85ea0bdc6e6458984a6355a1cdc3ab0736204a27cc29d1aa90e6e17b82f3073602cc3bf439b89f207642e7839b03b2138442544f989f2051c0ec858f0ae2173c27085a50b12125c3d887af0cd61d6c3a5847b0c8e0a4c14b8d330f7519ae24f81d90b4a3e3433282c10b6a1e1a2c4c7850f061da43b2847b052e14162c48f8c89f3051c0ec85d30b1e15c42e784e109f244bc282866b109a1a1c3fe466b8d0219e43fd450583b2173c2b8858f028e13e42e9912f0cd614140a487fa8a0b11ec28286468cd707642e785710b1e051c27c85d3225e13843a487510eae1b6c33587c50ffa3e7c82f87cc8cd707642d2849f0cca0ae416085b50f8d141614682970f7913e60ec84e10b4a1e143c18769093e19e423d82970b6a191c3b5874905823d121f3c84b073719e442241d983b218e43d9839b09560f9c08984ff15110f9e33583e7090e18e427f8a8709f21464255894709de113413287270596271c3378505053a1dbc3bc883d0f82203440c82950fa91dbe1d288128e4f1c9c1d2876f0f2604ec3f247278ef21fbc09d87a48cd7139426e82f505e611342ad8b9f04c913e627584dd0ae21664244815907cd0e6e0ec839b09f22c7c58286510e4d13e641882f705e6032c593439b83b220c431c84f90cd60e6c5898b2689f320c427584dd165a13e42cd8b290b312cb60ec88310e4e2c8a27cc1d90cbe0bdc17980b309f11dfe0a3877e9073097459047af82821eba393c4b9151114162218eef0e4d0e6e3bf81471061076641c8b2d09ca13ac2e182f505ee2cdc25484890a320e6c2b881d902b2350400082f505e62dbc5a68b6d0a0a2d6a59bc3b310612cb63d98b2d089a20041d383b110192cd600081c2965b2c9c4184b039f56300239dc73b16052ca617b82f3092e01ec1c347b182821ec23d9c7990f650e2627584dd05ee0bcc87a8387071212542cd4b2787660eac4064b23828e05043b2479985ea0bcc3cc4b21853e0b823ccc36109ca137417a82f306be01842ae479785961a3c6b8478b8f321e5c3c58433076e2f7258fc4b505ea005417b801b1b860e6258ec3b318b12a266ed8d2915112c160898b04962f162c7b44b138222125c6a044e185ea0bdc25a84e0960b18e48594aff89320ab47b4865b15fd173e24a85ce95ff16347ee4aed89ba13bc303860b09222aa634c8aa78b1a3dea094c2ad02512a2627284ef0c5a18a44f5c2d71f6924f6353804c9277096417348b7851a3d2a3dfc2931a92))) (q (q (ReplayFast.packedGroup 6 0x2c42290c2c905423542131c29d0016054c0a780191fc215fa0dcc7510eaa1b6c35881b904c60b6a112c0cf0449147e27684df1a220aa42cc857e8a3b1e042bb876689ff044431b82ad1aa113be277844d1bdd13f6134823888cb15f427e867108b211946b7826d0add13f613482751ade11742b7415f80ba057c0cc43f98b6619ca042c3f9010913ee2a38bf880ff003c002807e89eb12bc1928e1089e70b2439644e585a61c2a269cc6518c20ffc631447189720b5c6a9820706d63512190c3210cdd10e614f848d1de210e468540e78782039c21444678c42186c0464439911a0d2c8004437859244a21f7c325139d0f1e2558695059619ba1c2c48d1f150dde2dd85b70119087e29685eb0119086e10f821b1919087663c821d18d90d4602f805b003d0d2e03280310019049e68e8269024d0cd624584ad055a342c7788fc50e163694032800c864314cc6b7856901310c7e2b4853501190c1631683510c4d0c0e01a88090636145432e400d801a347a141c00d0d9509fe00688d8835700340d54231801a08c20edc00d03b509260068e4684870034853423d801a16e211dc00d0b5908be0069008845b003484c422b801a3c9a105c00d20e9023e006808e840f00341154089801a02220efc00d163106460068580831b00345224179801a36020b6c00d1f7d05ae0068fc682b700347de40b5801a02d20a5c00d1bad050e0068dce81a700342fc4099801a3672046c00d09e5007e006801e80a71a7c0264025805e012c1a78333085a1b2418b4023805a05b2000c14b02d6008c01280530a820004138827f01a6023472d89e109ae03d40cf83770696083419083c704750236069827904fe08e4124808d064202641a28b9881330c8404c819104f209fc11c85410002149204cc34516bd0236069827904fe08e4124854101322d745b38b3d043e0234578409981a609e413f8239049215040a18377011a064404c8b88811b000413f8271041e09e411c808d0336248a0a1c00104fe09e411c824908ce36940a1819f02020f94000827f04e2083c31b892d12d224d44a981910bea2f120a1c00104fe09c4107845f01f6342c1e3887b027223a2069c00104fe09c46e5854107de38bc107819b125a023607d83c680a700940b58541029600040cd8942804b00940298025040e008a012cb81029605ac011808d0a8200941f7822f04e209e4170862f041600bc07d830508920c547a69002811b2e040a5816b004600946e5405382d615040a580011c6901061db802788fe2f72012c025004d00fe0178314804f003429e8d3900ae09fc13c89e111de105c11e8d750a820544000828308da068c0ef808d01f602947f6402584fe34e420b82790a7a278411e8d750b6a0622011c00d004a10e40a1815102960004138846704f209fc23680230fda34e402b8515041e009c2148a03078e00e404d801f04ca022c5c54027804610e419a402382862dc4011846d08e20004233845f16a6009c21c803f0c2208b201fc00d02862dc4011846d08e20004233845f16a6009c0b5843902a218f431d8b590a7613cc27a831e804f00041fd83fd07fe2d6439e8b3a804700340a5816b0286009421c8151000218f431d827108ce18e413f846d09fa009c28a8e7909e6083428e853b0a92109439886c7007e249450289fd02b605e401189e90c2e2ce201fc00d02d613f40a58143087218ec31e8151004a009c28a84f31cf214ec5b8803f0c062e0c0fa8b32807f0e145c44027801a052c0b584fd02862dc4012843902a2119c13c802709ca0f1c28f8e0900721cbc6da8041007e2c545a080530136090a01fc1f7168e03b45844027800209fc138814b041e10e4501402596e210e40b5814b004e034c5b6803f1706147c27e8e090d6e2bdc3978b3101da36d4012403f9b7e0c0c27e863715f62c247618e0903e21cc46b6818d007d0c0e3628b0f165d034e000847108ce117c2368b5116a6147c27d80011c121adc3978aef165636d402080ed1675009e0008b4d02962da40b5814302a21fb427a843902962e0413882790c6e18e45b680270606056c363873101a6134a181c16b0872052c0a181510fda13fc5b68d39170207c41818b7a81a717140694303804e0fec27a86370c72168c1e283030dfe35b438e8731086e134c25d85c50d3d13fe000827104fe17c40fb820f140510e6681816a828705ac0a1872302d615040a580010286067c4a1430584e2117c0148d0b1c01050e0a5800102d610e427f814301da17142918b4d16b62cbc27e85211f9a1ba20a1c27904e20b8400085410336119c13f82391b4a050c182852386922e12182c30504360d245a2414388ce117c49888cb0286132449944ff84f2052c000816b0a82066c2338b0702960004138827f041a24941e384f78c76117c31b846d0c0e168c28a83f0887310e45c044e5974e07dc5c144d589aa13944b9857512f113962bd857714151356507897d0af2288211dcb0b15ee09e413f823b15e110e6233845f0c6e18e42e0416b95ea2dcc5c0814b04f209c4170816b1702052c13c827105c2139423885d508ce0e6431b8b810c721a8c2218e76878f00041e38b4f16ae07e459543c79b9207dc0fd8b30870b00045ac81f5167108ee11d8fd28487007c0328b8a845b1094548414b95ea090c0a5822d16e50dde1a28af8845b) (ReplayFast.packedGroup 6 0x16022cdc13b0ef9166684a86691c39160641b8f83102115be09d856e8aff1894215456f889a36b4246877c8acb11347aa454d86de05e22a4c5751725151634a84ca8a8712d4840416182c215540d143f7a1be0fdc343868115d50fde86f8a7f0cf22a0205ac493016a0fda29ec58d0d163da229dc2ef05e21bb21ddc2cd1c710c1e183844b091e02f45ea84df0a9a0ef41dd816b00e60d442a783668a6f0144697451394322b0c2fa8ade801b12dc1b58497040e144c13c82711b4a003468545138222144c23a4437853e10da20ec2ad0839002e16582a1092a002a294c1e31ac10bde2548e608017002c17b434b80160d2a1a8c00b06a10c7e005831e86ef002c1bb44678016119a238c00b08e110e60058438801b002c006428380160a0a292c00b0d6906ae00581aa8a47002c2e64231801608c20abc00b02ad139e005861883b7002c0ed424980160922121c00b048508f6005823c8477002c11d422f801608ba116c00b045908ae005822a8417002c105427d801609f2047c00b011d081e00582068113002c0444191801606420c6c00b031905e6005817882db002c0b6416b801605aa0adc00b02b502d600580b483bf002c0ef40d38016034a04cc00b01310236005808c803f002c00f4235846a196226fd01b08d643b2091c121024609a4179c4591b49098e25581fb891a13220a8c495221500662468e548017002c0a4801880171ee40fd800b0fe5053e1608d20803300643dc81fb105a123413182691a16053c07e8e6c829f05440a7819901f639b2131c4ad02a2053c6d28de320ca03d40cc40198f7207ec00582f30f4d002e005801904ba002c14e857f02a2053c85241fb83f61ee43f9825d0f7207ec3f9800b029e098c27384df02a219820e3c449038d00860108b9a83a706940e945218b6241b21f5ccd5068a336a188c3eb062236ca28fc4950cb914763da8da489ff13a42ce44f186e60faa276c4d7062d13ae1dd800288cb0ab430e443b84a618aa1fcc93910ba04ec46a411d823a39021f0c11309d5006600c851e83b319f40ec421f8d1611920aac155043d039e25980e6866b13fc19a42d585aa0fe21ebc48708750f362848dfe80471434011422b80ea08aa0abc63702ad09f6089907c82cb0a8452040bf817e05920d5c22f035502de13e80b6836f0a5c0db43879eea0f821aec25b20d50c861d783b312810c061dc843d07dd0bde347832105ed0bd6345865a85e704fc3f9427f889a378a12bc44d1b59087622684ce803300643f9821d029220b2111c24703c607fa00cc21d0032088c12b8ff10d32305c1508499154e40b212bc21d0446095c27f827f02820ecc3d0427f858e3c0c27684e70596170c26f84f10f92410c41985a718a5095e111821d1fe6088c7f2421d8032122c12b82ad043a3c6c34b865b1fb909de2208dac843b095c24584e709be05440a78a3304ee087407e8de284ef09dc09f87a684ef09dc34d87f284ef095c24587f31e3e3c1a133c44320f1095e3bd814502721fcc3d38223822618dc290421d8cc21ee210dc4491bdd07ee0a2877a83bb11246f141538d222e6a094c4ab1f35009622084ce803b1264094400b804a096400540138026007410e8c6e803b088c10d8c888027326410d8c7880171ee40a7800b04d200940aa820d041e137c278801301861812009c8bb004a007400582c705960b2427684e709be004c00c8f710b86156c1aa809707390096005802505921e9a012c00b058e004c00c82c9012e009426f84f118aa04e430585e70ef500962f880250076002c16487a7028220b2012c00b0f86054c4db884102a60b2c16282c705921e9c08787dd052e18cc0ee85f105621f5c42387cb03c6069413382570d82009441681fb025a208a0fdc48f04f209dc1dc843b094e0dfa0a9c2cb058a0b1c1648153106a210414b87a70fba043c3eb88470f96078c33b84a505e5054e16482cb058a0b1c0fd81dd056209e413b815310821e9c17a882d0fba09fc42342f58d3a3a8c8018f6509520f5c1c0427f8596009414b81dd058e043c3eb87cb034a095e31982b104f209dc0f186ef0ec63c14364882282a707ec0a981dd0be213b427384df09e209fc12b882d0876210427884e70c52203c2bd8cc3108e1f7430b882284af07742f38fe483f7077424384931fe1054e0ee900d03ba13c42738629108218cc14b880f090615ec66187d7108e1e9c3ee87cb021e078c30b81a50dd6208c3a4843d0c8e0bd433a89c51059002e005827105c209743dc40258cf2211a00ec2572229002e005815302aa0a84180400b804a07ec1ae829f053603e426f84f101fe181c00581dd003a0fd2005c4df09e2181c005801900fa30aa00ec35d03f60b7c012829f003a09742738dd501fe15c42ef84cf106a20b40a3851c86bb054c0aa83018a460a1a0fdc7c305c2007414f88410aee20d4706877b028e20b20eec84103ba1f5a012c0250f7107762fa881a804b05440a7835c803b05646a8829f0016006403e85251852354414f800b003201f427684df0b3626dc0a78c211aa20a7c14d84ed09ce137c0a8800b02a600742788c1d178e14a40ee8301004a0e446138387091e03343068c1f18560f340fd87d08a53174c1738c2f098209743db45258a4a13b426f859b136e1a7464345258016006403e8c288a47002c00c811100fa)) (q (ReplayFast.packedGroup 6 0x12dc21b841d1a3915b60398248864f163425b86370226352c24a856d06d6032c6d5851507ba01e411781ab06320c9c73146038d2a35da2dac69d05fd168680a8397169514ee168862508f10e9628a83128017002c0a383a481a712440698654843f16ac10f44058c4a0b52095c30d061e0ddc2028e4c801704ac005882e88f312d423c42239a86088a27ac3b909ea0dac876834b1b511306156853b1f66130400e459981c6359403bc07300ee007a2c0c5090a0e11922bec32f139d159609282691f69002e25e800a85e30c9c0b542ed80ca040c8338029003d0bae33186650c2216942d0413b834a053a006c08b0019002e005877d05da0e9417588250cf205043d48fef1f6a09a409281490fce04ec3e7838f05e10fce24983b907e514ee01c8e791e9a1192175c77d0c0e14ec3fa800b104a0bb431a83a5093e029c3be80bd1fde20743d4810f05d514ee0a483a48983202423242ed80160bb2242c68b1ed215f42c2861a87e710f41f942ed904a21241d2814105da1fd47f787a888f319bc33985b10d510bb60958149027e20844f5879c80171df400582ec85e30eac3f142ed874a0eac408412f849204ba005c00b074a050417885e7074a0bb40a4878c85db179c09582ed024a2f3c727826b04d201cc5608249003e368c0978051008a1a8c1fb8c0a85e30e9417884790f2a2f3c0a483750fcd11e61d282f108f20e3c5e78149090a130409d44858f9e0dd43c444798f5a101c0a487f8880f2f3c1bac2c904150bc60a083a485df0b4c044812e827711fc09d400b86ea121416c85e7074a1274005863505de10b420342ef9466029c087881d05d70bac17882ef08f2180a005c3a505b20dd40058141080d002e0058848890b04ac242882e885b28cc6b28fc5085912160a487f488af09246d1442d80e61782202c4050005101e3c8878d182e0ecc3d14405877a081a005c4b900150c0e15684990606007401c83ed0636144423243d180961b9c21643a5825620ba125cda31aca28cc1a58d5283f710d41e8412b8cd204ac0fd847f04961a6c421424b83f611dc70b41fb83f619a434e860c83f715943ff8e17099e10c40fd84890cd20e9c40a899b074907ee2468489090a07ec12584a1074e2012125c407019e1df409582f105d60bbc31a84570e220f4405485810a761844334812b078a07ec202824b0fb116060fd8824880f07ec2038824890b04341d3876c825704ac3fa8485103a21242438e528a770bc4176853a890b19a424285e7103912163be85b50cd2197c40e8599090e11243a2810d0c6a0bc417786750d361a74421848505321c843a98def0b0116d633481fb111a3c5c067881d104a1f7c55a84a10b6a19d4356875d1e09101e31a84a1080d0e961d383b1101507ee22184a703f60e922ccc5990f510e9609587f51bde15943be8139112a19847f783a48cd304ac3fa44cb89161a6c265466182723fbc3d1440785e20bb42034647886237ba310d0970ab516b66a9839711ed166e33a8c86825704ac408859b095a183424485ad1c1e210a2d6c59b095a122426685ad0c1a1a4442484490862188440e4627806a349a310c1450cf611fc09d877d071e1f622d6c12b0b5918765e7861985ae082a306c8370aca0ec43ff45ad9bde20422cdc13f0f5104ae1d68837025618347a444c7862e0f5a095c12b090e18346d6449b8916131a09dc2eb05e23d6c2fa8dc6825704ec095860d028a16b209dc13b103a126c24685650ffe10d479788248937166c3d4413b909218d41d6849b102e1e8c252861902761dda30cc2eb08fa0bc4177810f0e3e1c341e880a7079e12348038a330fa617d441d449b8c1a126c3ca813b1bd61dc224dc47d109218d430682eb05e20bbc3d4810f094a1c7c386874907a2029c2cd848d0936210c33d8f5b200e1f62263c6970995126e246810f0aca0bac17882ef0d2e0ab47d185f11f660f3c5c8870d0e3e126c263460d8c1a212430e877d0c3218845cd813b0f5114ee29d8ee48c430eb434888368c3b006430c461b88ce385230cc3ad106d1836221863508620dd417582f105de20942508449103a11f42028f170f52043c09d871f0efa1c3454e83cf07a21f6405385f50c0f28cc4214405903a2094250865f0c6a159417582f105da0bbc31587df0c2e1014389870f0dda0f440868b97014e1df474b86d28c0b0c5418980050dcd180e76583d08bf335940388fc51466178605681da874b1e3c1d287908b9f110413b84cf0b9b122c35045b9864a1bc22cec48d05521aec1a58d0a8acb11342b285ad028a16720c0c325139e40ec0c083bf07821754240822f0616081a2d6c7a91cda1df2203c53b0e26101a2cec59d0fea1a5410e459d8b721fd442185cd021a0a642e784ad0bc211342678f571bc619d434e845b08ba16742d684a1106e0eb440280e91c3a425409a908a8bc3173c25686091039173e2b287a88b9b15943d484390ef91706256848d099916e67be87f48acb159424582568b6b0bc417686170819168619287072129166625288488adf01cc03b804b003d1596226856f0aca133c34e87f48acb210c2b7844d1bde159422684a91b5a1824267845b08ba12342d084a5094616642d6c5ad1029166634a85990fd116b61d6883e8b43043c2d08139075a1dda2d0c8030eda0a642cec63305e20bbc23f871f0e92) (ReplayFast.packedGroup 6 0x9ec844431b805e0c6a3dac29d1eb11ece2c0855a8f63243433e89148f0f1e1c2154793865215722e8c73b0f2515a62b4852b0ba2170a3d7c25d03411eb60bc810a8f5718dc2488e9e82ff2e3c0bf857f81ca15fa2dfc6390b7d0ca6194852d08551ea622c8e3c8f4f12c484147a586ca0d842858db88ac7136c2b14787877e18a21f8c02f00560fc235ac15d0d6917ce6ba85f2873b12bc1ce8e1f1bce10ba2f9c5f303421e1c0cc450d834206642868e848f470cb429590928f43013c02281a08f3b069c14e8f3f1a9d11be26b8eb088db11bc2364085872e02123cccefd038911b62368ec9050d19be0d4866e8f2b15548924793888a0fba3c8c7910d121a1c572479194f21a0c53f4781950219f453c435f86be00bc1b2408f8f02023a3c7c52f08551e361d983ab113d1e2e1d588a08f13189411f44058962101239ec73d12251e1e286855a8f0b0eac55d4723888a1c8a3c1c02f1c651e0608a90da8eff00bc01c81028efb092c354477b8552342a3bcce1f085d1dbe07180d90edd1c8e19287228e7b1cf4480441b8766106a3bbc15d1a251dc64fb8a7f0bea29923b7c0751ac914fe29f879e8edb116c76343f39f8637f41f9453f9e8e3862198c20707820e544e7406f88ba01ba0bdc33102f614fa2f7c3bf0bdd1dae038873a8ed30efc70e473b81c61cea3b3c3b3141501d603880748ecb297c52b8f5b13e11d8e13a90a102950cae222832a8e5f038c79e47078282051c383872f10a91cfe197842a8e7b17d4474472d82823444396473b81b2007a39cc9130d06243239bc73712221a0c48b47378cf219f44874735922a19e4489473181b202b4082472b888a1caa397c1411a221c1c396c3ab11f51cae00f83511e651c8e70580e320751c860a0814911e11c761648b208e0f1c1c36c870f9f6a09cc7db80df0116076c2f08f2c87370aa41cd470b9f6a09cc06f8ac104851c1e7f78de08d9b10b408c869b0ce616d456746b584f63cdc1094673823210b424c86730d6a1b348988e17119e05044ab46cd885a046433986b50d9a1bfe51986fb85ce12a407e84ca8d9b1b34026459583da165235bd02d00ce0a1c04e8eed08ca13fe26d84fe8d6b0464216869b0ce61b34567467382321264216863705923a347e285b3896e3b4413e442d8b6610b448345f98d2e2bfa216c1190df617e419a824b1aca0ab42568113091618dc518842d083a40b434990f700d211d436b82570786222471d83a28bf3241c2fc81188ce343247b2433585a60cd22a6c011066508ee1b58dab0475137e74d901b09be25bc2a6407580ea007a2dec25d1c1916d60a388b281130b4c0d382a90db214741778089049242ac68e451d81aa02b428e41ff9a8607fa08cc11915a915b626d8e6e876b011c0754119823216d41da4119826a0462241d06505cd04662b684830232122478c83b50b6a15b408c84890906044c25682c9111a428433980d50b7a1874000836b1bde11d422483c3111238ec17b461d889a3d5a08cc3b50ce216d42b684830d3a0ed408c82c9111a3aac55a8f93010619ac2d184cf01ea2f322dac13912090ed62b684830c3a1ad445981111efe179c54e829f1e0e16d42de8667014e1224254836b1bde095c218800108ea0ed44a68027125118762b684830d6a187433988b31e0e02b47798a9d0bce12242548f1d06d6095c2de8b6b000238ec79146b5916615b42418f1d0ce32b441d68aae8c3b10e4459448394da120c09a86708b6719c4536448394da051453685b30ada187445984830ce304fc48244838ce23c5c54e8f79001a39b433a84490cd6120c45b866d0dfe091c51e466d891a1b6415481df1a16003c2f0448388fe120c552461d8ada006445943e387c6377230ccb6b0d6516ce48386190b661ad4535867714dd16ce30c856d0d4216cc643866c8b6715b424686d91a220aa40ef8a6d1a16003c09f85e10b65186630c86b714d9186630c8a6d027e241430e866c8dff26b45038a0112e9186636c8a6d027e1864482456d959e050448286fb05b204d42b646fb8df62b3a338c2b90ce11bee0a48a6c8db30aa436c46f987ea04ae31c84b909d604aa2b6ca6d0ada2b3a376c6f90e721cfa334c6750b4e053a2b6c1471166050448281410dda19a42b6800d0cd919a616486690d3e35ca334c2c90972368c85080d50cd21bbe03b8d6a8cd319a4336c9d70cda2aba376c6cb12091ba66ac8f5a88e3125c31c84708dcf01c422d81db04920292335ca150bea2afa2b6c99b0cd5003625b8bcf092e0034739856d024d16de2478533022612e431c836b0b6e148c1868f648d9b050448246cb85921b0410546c78cea1a0c02646c581760412360c0b900ea323a03ec07d0d651aee31d8d948d6f1a1456846b58cf61a14569400b80161caa359d0031e9a3622339c695190d17ae14b90128b7b2b4433b8ad68b67240c1d688f48467069c16981130c7212e416a85b30b7a0a1c6af85eb046618b2338c2b513b1190e04486428cdf0dcc8544305a0520c12336ca01133919ae33c8ad68cd31a0c568401585ae18dc08982a1002a1a3c355806b1c92376a330ceaf050d139616984e51b4a0354044465594660d2c6b2461ba13e3c04032824885e7427c6998f010176116c038824905e609cc05281da84a30b141288b208c1b1264554460789123a4a21bc2c90c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e32064c1d9010603242278147113622bc3838fef0766229c454813510da280445690c10d3216643158c448193051c0648455086503262a981d901920eac16488a5096e43046d286e110fd154e16c843289d3091c37b44559fde22ca10cc599118d07660a381d90d6a266c21941d983b222bc3838fef114e1f844318fef114e0b2424f813d10ee12dc09a90c11b4a21b444080cf1e0a185c3ad875d04321ab422a41d9886607648608fef182e046416488c7026a008425b8da5019e166469e87130d5a1d2c3ae8f5b0e3a221a0ecc4331fde22cc86084331fde13a409a80210aa61c847ad87490eae0764782886a8e430ecc46045538766154a274c4331fde0b24089813d0c6e12541508135096e0dd41b58d4508ea001c1e181ef09d23b7a219c149111d010621980408e3b22d478288c88e0f051c0a4888a827b07c4383813d0e41166630b8884827b07c4383813c8aa7051c461444f828e218a09ec2410176323c699845d08b20e3c7ba825903e212ec35e813d209a0fec51585530b320404823844e8e0f04d401046cb84b23e2235ac3b3117d1a4e09a88f08d0700d47a340b381661ea473345539e020e3c34990f701d5151e07a8da28a4f22fc34188c4811f12bc1b5808e89f7154c27d85470a4d19f624c8d0f08c918c63c3842689fb136c26b8630874318e425a83a08753243434488f0827b19f41d4813d09fa046209ec3a90cfa0084482813d0d6a22cc25d893b188e096459046b5920a04f454988b2875319f432d80210d6a0ea40a080210e0e237432d8021218e1b2439a8a0112251b2654981ba87530504364814707511b263648a930e0e244c50088dc8d9319d412c8a930f361cda1d4c3a910a51ad60a0802111f60e3c0dd434b86960422343c8f10d0e244a282c577052e141209dc5a7027519f601087208cb700840a088e28043052401089b1217e26fa300cf051369101e3418a2287a31eac506402180421c741e8814900421b2c203814710e117b630b89ee880f34441d589f087a3008420385ed0e3a19d40a484bb225e27d433e83d113f6092c4fc45ed80421c742038675004218044cd829f15ba0bcc32d8a33083a03bc745440780421c7436485ed004205241258725080e1ad2392c9f912e2280400689f08bdb1804364872500421c720f7c5ed03dd1c9625d912f086e1a7a364c0210d921c760a3887a8deb135c6c146c98c020b2414f86c914661a6457f8d65215a003c07781328d931804010800d0e3a097448c892f1402249a35ac3ab0ecd11c614f872508e119e6512867d143d1806010814913ed0bce5128679144501ae6a984b905ae40640358d0d2029008636482d71a2a00840a482f28187180406182a304b61ad2179c2f31bbd008636482d71a2a1b240a48021028e12ec4f5888f09720b5c54982a51a521bd2010c0210d9305240a390bf0d911f8621988aa8d9312ec36483f71526223a364c88f15020bcc05d900708b234a4549838f09761a8c78086c90c561eb61268c1b1c56317a364cf01071e3edc7158bec84130b24104443d85163982180c6c9000210f4180430d8d022892145c5af06d613ac117816b061a43120dac28b036907660ec8a491e0a22c238ac0291c011bd623c86a921de1ef2370c0cf0c2e3c1438a8d3c894b16947034227894a034430b822683fb10fc3d641b383c60a3c37a81b30dc207f20d9c6330de61bd4375874b036515b62b683c28fb3035c8874649852617d423f8649076e10d47b046498bea1922281c7d90a051f7e1358e948fbb09ac05247db8012001407547d986860d245fe44d39056134a3ebc4af0e7610ba345c1ab045e2fda299c73b1f6113f634c893a83d709ac27e40b183d602c47a140d38d16087c6ed80870a66034a3eac4450fa9005600a8d52803b0ab424c8f6f00391ef60898d5305ae376c04390190f7916162c2860a8def0ae437b474d8d4e1d323eac25b1a111f4e2898f948fa3126469986d70e9b3da47758fa286e30dc43a647cf864a37b413b46c39e0a1b0c09647cd8af63d9c80787508f970e4c80a47c99c760f0a282c5a70a091df649e877d00991f1e29b839e8bb71a74755426d8bb617747678dec835b09b40d6902c8883110483944d39dc607221e4c3cb09a60f246388401194513ee27d85528f8b0d9c29783608f8712ec1fb43a38746231a22ac45508111f064628679118d1ef629983048b6718dc24c8fc50b6628ca126c24d145110162fe84050d511de62bc8a7a85830b043bc47bb91b615ec48747b982ea067a3d5ca231ece25ea3c0c6751aee0af625d8781057a1a2457343a38cfa22fa175c2bf05d5049e31b84af063e36ac23a8127045e0cb41d147918af23c3a3bccae70d062baa160c67d0cf22b9210cc2c10c6a0862362c5750af2237a27ad0e11fe9045608a9132887b10f427a45e1817217820c2ce3b030904ae089812a8b330964362439b84b60e6a06cc0d90b3113ae31d84ea8d8f1e4480b4491891a095a1e8c5c50d8d0d3e1a783d08457069c73a41b9851606e20dfc1bf04550a0e248828282af0ab40ab46598556163432e42b7856a0adc47142a7856a0ae415b88e482df12bc3bc4127854e056c32c406f9a3a09d40378126803b05bc01b803300390c7e25787ab1e2906166fc831e810b0b1c0d3857d139e02140c247b78a5e109213dc02d0056) (q (ReplayFast.packedGroup 6 0x5440ab82e5059205043d841bb828e0e8a0d8c15102ae0b02037c1b1015a1784037800f00e906c636c820b04e60aa409086e71a1501be25b80b9015a1784103806e82a306c40a8811102ae07c433a84bb07ee05240a084991f463da457f86d71aca143c30580691b5612dc47841b182a20a7c33a812502820bfc08881f1036212647d18f691aca44c4287860b037a04f416488d48363054433a814102ae44bc39a415182ae087c17a81f10cea05440d8814710d106c68868eff04ea073a0a8c15105ea0a8433a8eef028e05040d88083097e055c19881bb05923fbc85684b7116618ac832859918810cc61508857215a097442f41518cea0bd40a88c17109e2dd47fb823a85eb055c0a387c0843f051c10f42ed9f6e1c3c06f82ec8477125425b90cb0475087e4478681118d086610c88b282af055c33a84bb043e1b1c1988773028e0bd2198c157043e05041d442f5917e1a24447421f82ae19d410f912f0f2e051c293421f8f2e055c0a0873882af266c33a8b9b05ea087c0f88675096a38544278fa302ae1b5c7dd42f58cea050417a432f8c6a18cc57543218e763cc400f431d880e287a157c2af15010c06124813085eb2e6c34342f18782174205ac47f01690bae33b8504857b3a5c26942b388fe14a2157c3fb0499035e14480d6851f0af485a428b853e374a0f7c65b135d028e05181ee8507124c1f9423582260cc2111c4af0e45073e1558656827b18ec11a403d8282073c01e85e7051d02a61a88d23003d010621f810a807b00f402081411201010601e813d05160bc4159804104460abc17a8f5b0e921d5c0a081cf053e00f451588ed0152394448a40a9893e1114175404185e2073c01e813d023202a417a82af0082050405383ab05050bd60a0891281530bc409e803d028202a2178c1cf007a0acc898814111a90ace01e83b302822432157c14111d10a3e01e81ba851700f41d7826485073a9c47d4229865e1f5a111c03d0481075e1a5810a815323a4480890510aa244c054804083ab299417d8a50839f052401e816b828223c20b4c57b0ef104ae29d86a28247039469641078446035e1598c14819312c40648639022210fc70c879f1b1a0c3c6fe836f0a65034e12a87b881930ab417a40c19e0a17c478640b58bea3d6c6e283d48163035c05840959d66061470f408781c615f201ec13d0192048c04380950bce266c1ba8083016a2c74060830900be00f40698366816b025409180c9010e179c0418547178d025609182d7097218e40648113027a041c8808543012a15942498d291aa64284727820b1a1a409c04580351bfe02d4235852309ce2f9204ac12305ae041c2a19101027a0abc6a9809505ae3ed416b86390226368c82580d5039d041e043841a81a7042c0c9830907ea05a401e40cb833a097a043c12305ae12e431c80c9022604f42478087002a412c5aa812b074213ac4cd837500d6075c06086ab050e0b7c06583f502160754014838c8197021c091811309720324275899b16aa1aac16b8639027a412c24783a103ae01ac14382df210a0dac2a3844b0b5a0e642868320810f0324006811306020324247812305ae12e431c8113027a12ec5aa812b074213ac01083bd01960abc069847902d61aa404385bb0b6e361c31681bd01ba08a4083416b8c7214840e78f650c4605aa069c113091e0e8416b84b9089641941ec83db07c21aa464d8c6903f23332065c123019204f40698da3019640541418113091e0e841de8b5505ae12e431c80dd01b639340e7808b0c9e05e437c40cb822612e4275812b0195034e0918b550192034c089848f074212e4275812b05ae151c6a9844b20ca024406590151636368c16b84b90976037481190271aba0684384885881970dac1bb85910195073e87781cf217908b606e90fc81a7162c06941238192048c11685e71fde16d2116c0c9024610b421f83b901be15f409e8fb7011605e40748103020a1c2c02e825e82470a2c11681230192393c2f386d707f612ec35190c10c5605243d642259b4a078c12382248517048c06485e702922a02116c00d0247051c3c5814710d2051c11681231bc2305c06483af086e0a3c17890c108f60b24247849d0226166425e84b706d60a2c1cc83751b4a0c7418780cf1eca102c2b887170e250bc608982f1096e0a2a178c113113212dc1b584eb07320bc42194437a0be0082116c147118d041e11680c1061e041c73e44338896137a091c41b001a051c35a411f851213a2064c0c9001a047c1d58aaa823f032408f800d1b46033c16b89eb049604f433981231336106a091c4bb08f2184469e87130e9605241d58764823f048c219811f086e2b245558a01132d10de09181350866047c0648437089e11547f7867288ab25b44e689d31ece1d2486087570c01113e0a489ba886f2b344cc8aad14022752091c0c9027a12ec2278433026a008408f84370ce63fbc06f85a30d461c3c05c8123005211540a48a7e88ab17d460c42ed801202e41768122886f008486083ab15723d6c3a487571e0a28da08fc0c9086610747db8d65055a12648168069146602b47e28637022604f425d84b7086e090c687867d023e1d347d185d31d650bbe5e782ef01aa190c12442ef85a60bbc6d280ad0a3a118c3ee444f8f0a10ce00680c883b3091c44240c9828e03240ec84331336) (ReplayFast.packedGroup 6 0x10e453f40dd80de0062058c015003204ec0588adf003218dc24c8a330dae35947e280dd0cea06f206ec01500320b640db828903e20fec08380dd029244246db86f30eae05442508f5c81bb28cc0538d650dae0ab431b828903e2044416780dd1f7204cc027841d0b16433c3a185f11f763abc38c8287047e078412281f4820f005451980a70dae126416c81b7051207c41fd86590be23eec0838719148600546b282cf004225720fac1ff1b6d06de00a877c827700640db813a837b06f47d141b7802a2b7c037800d14660ab424c902b007a0b2434c8e8b01de0b8a09dc015003201347d680b1027506d66b282ad0932044435b413b8b66014a058c01504962b7a03dc6750b81019e0fa81b4803302c4033801905e604ec48a88e30cf601ec4808449018e06da03dc13b003224542508067016219ec179848d054e0edc2fa847f1eb61d243a787570e2219942d28491095236b44798431079e0f4c17d80a711f640f4369401985e6006409d82f300ce01ec22480c7070a19d447181b791ba28046f788fa80f704ec05882f300ce0fec48682b711c6240434283b70f7e01ec24888f280f724047ad87510db61d3c388847f0bea0a1401383cf014e07d417d86d3036e23ec03d88dc85e70054484813b827e02c605882ff1e3a04ea058c2ff091a3cac17940499c9e049405e80b100ee038408180490fbd0bfe09d803d002a179c0f880670c7e168c2898a2b07f6266c17ac62b1996052600a90fa827704ec17a85e700ce05245638f07014e0edc17f859b0c8e009a17fcab709220e9c54d42f58276019c31f82f30892031c7278def0b3e413417a8c51130e15ec52d42f58c7e167c8268c510aee15d44c142f380ce18fc0f887710b460b9662a82c198562fa40228df4853712341548d0b014e344452e85750c92053e2488a508277019c00a863f14e6014c165883912b9019e033813b1462053a147c01517b5090609f8912829f053c033c913027e019a104c01513b9053e24c80670276053c70b813f146602b41568ef103e219d408f890d11da2354104801d1f3a0eb403b88fa841334440ddc3ad11f5053e033813b027e2a1c48a413b802a2f6c033c067029e04ec0dd8f1d028d06ee78e8015146602b414f86991dde0fec6b28c170c1a43dc075913111a21a6460b860d09320a7c81591311dde005432f83fb21f218ac62480d1126504ee0a78067041209040dd89e5041209046438241029e19d40338209037634442508ae5027626920ddc4971d1a02b46b585e70cbe0fec0888637037509060a7820900ce00540a089dd1a2219d400a84a115b204ec4d04209829e082410d8ab9075a2b9210dc69b0dfd082600a8ab3002a0eb456c41cf802a2b0a0a7c06709420fec0e78bcf1a22082401e821f1316321c33a821b138206940a785a506d612442548618843f1a5c58b42099a222f3c24b865f022208242488def190e112433a86b30d42000489d81ba841300544de8985010229c40d28668839f073c104801514ea297c24883a714a50826518803c839f29e40b4c3ad14b9052624883b104c9019e033816902922bac6b584971d1a02b42f383fb022218dc60b81bb02a1052614f8f39029105a600a806702d229d45418f77095629ec30e83b114a505a600a8067092e0fec0888637055a05a453b86d71de228cc03980ad0bf2005453b81bb86d612a423a81b18f922daa0b4c015150e29ca0a4c0151efe2b7a0a0c0150da9020600a804c80cf00540a0814902d2019c4cd81b080cf0a7c08886371aca28cc7e28699226202047d18eef00ce027414382cb1e3a00544b04169802a05a400a81bb146229da0ddc0190079052600a81490bb218340d8cf1d15c5052600a814902d329d400c8a828293005478d853d14ed05060f881410292179c0d8816903762b320b4c0150bce05a40b28ac4836300542f381f10362167c0dd8ae313522af45748ef30af212448268e9704ca0bec62d41bb802a167c2f38f7f2082168c2898c43209a31720d8c5e703e205a40b2815082d31a3c3e84149828206c40a48a670b3e297c4c58e4f02d241346284149802a1b5c531814914d106c60a081f1078a06c42cf8a5f131605a43b885a3198106c600a83c5060610740d88a7714c2124452a82fb189906c601e81498d1a1f420a0c141029228cc79d81510d361bea0a8c01515c105260a38f7f15d5051e00a8ade828329fc01e8a8714c20eb453e403d94e600560a481470282005401e8151036209020a8c151002a1cb401e41b189f221720a0c88f02820544478416b86d637ca0abc61711d9054600a806f0079008612a87d900ea03847d4401582ae050400a815107521e04010415782ae05ac54981b082af055c00a821e8363055c0dd416b8362055e0a4801502ae05aa0ddc01502a20c344fb41b18f8600560a0828f039e00540d886750f6208240dd428f839e1b2c00a41cf8362050439c80150536054433a81ce802b19d400a829d0282054447481cfa1e2008200ac1cf028206c40a888e9002a19e20e7c1b102a20c720d8c1b102820a3c0a881cf00421b22147c141036205444748ef5004106c64cd8151036205040e780210e69073e14d86751e1506c64cd815105e5055e0a8867520ba00820a8c4bb02ae05440d8828e837b02b408984b70486178438780691a1d06c60d886750542))) (q (q (ReplayFast.packedGroup 6 0x2a0416184a1065e1fc453f877114ca0edc23f8f5b0e921d3c3ab871f0e22199433185670c2618540698a5d0b8a07342488def0b5217dc2188733079e0bf400540d3874e053a024cf570092118c6be40d1891a044415686d71e36087c34b81ad027a3e8c2c28f688127006404980d301a204d409640d181a6034431f86a10126054c53c8a2915023c143ad874b2232321c52e40d181a6024c0a980d1029a292c08f8aea829b006419a812d827e245406bc11f11d90346069809302a600640e682af14fe28a454083350dae078c2508f0511e22994113875d01a20edc356840d081210d40a640d382a6123454389cb02a62a1c049801901a604b409f80d714762404123808905de265c0998aaa81af3d6c3aa86b1026a035c476412d82a6024c54380d3003229947ad87490d261afc0968a2881a7006453f813f026a244a049c1531e2e06ec06980930c7e1a842d1817d027e24042fa8ccc82fb054c0dd80d3012618fc2d186a10ee229e4532829b131215dc6808c870b3d034e24681d2812706ec0a98f17003205f44898d650126007406988d481273c5c0ef809311a905f609f81bb02a612340be81d38dae1124350874482fb06ec00c815314fe2a0431b82ad1466359405380ad02fa0074069893882fb3c5c4788a65076e128c08782cd091a0fec08881a71a221aec52e83c308fa05f4386849103aa07ec528417d8c6a1c7c1b4850081a700641fd8adb04aa074c03b80591ebe05f42ca80d283a7006456d82ad0c6e0b3424683fb022206b481686bb00d20f0c2804093812608aa0ddc1d302a63c5c0dd813f121906ee0a981d3027e3c5c00c84ef0375074e0a981d302a63c5c47884a3021e077431984ab0c72123400c83fb022229941db847f1eb61d2438f836908ea24e456d817504aa1d641e141dd82a62a1c78b824102a62a1c53f41d38892098a035c5f508fe01aa0a9c01902a60a7c0dec667037106d62c3869f036a28ca0dcc01512b905c614982db02e222da0d9c015148505c622881b282a7005401e8019027e44e2099c57b03723d9a05cc015134101ee354808080cf005448440198032019c54e89b100ce2a7400c807b08723dfc05c88e9144a04cc78e8a1e8267179c509847f075a0bac5068d1112f502e60338a9d003202e451140dd899e03ec5e940b980ce086c03dc067153a006406e8f17017204cc31f807b1faa289425085ed1eba19b43ad874b001a0f42099c06701ba006405c8a9d00f6289451184a10266287c33f8f510ebe1b7c33681d312f502e62468a9d0c72092c6d18d5305ae054c03780d504fa003405c859f09aa1b4c7158be681bb019c54e801900f6031609f88e880f7019c00c8a9d13ed01ae84e864480cf00544ee801900f601ac164806680d7005400c807b218201ac0b8863f07ee03141c7806f1342280455940c5802a18fc1fb89ed143a44244f9828d0ded01ae0b8801900f60b5c0358d151336179c037912f0cea0372035c01500f60b5c25c8d531b4605c431f83fb022206f4152838f1e023dd430d8e2b1be201ac23c80c5060a34340b3852d0a721ef48698b7f0d52419487984fb127d06f600a8019143105c600a8019037901ee00c81710276014c03d801504b20b9c33a8909002a290c3618ae0837b014c5498ade82e328ac09dc015020f2f6c01e40dd802a18fc4bb8513142e0694874407b80320a3c01e82cb00cf3454029c0151431009e00a81f28033019c0138053003239b422489d080cf014c26e801900a60f1403d85f501ba07c431f85a3020e009c78b8066820f368c6a980d5001a081c05c86d31c562fa2033cf5b0e92279c84d89b8804f006403d8053020e05c4013813b091a019a09dc675156a04ea033cf171b5a1124565811f1475009e03d817101ba00640298f1709ba0edc2468dad0862009c7ad87510db60ad468287bf00ce26020b8c01900a605c4246843903ba29920b8c01900a63c5c21c83fb00f6041c157862b02e106de134902a82e307c431f83c50b4617d4665413b8cf62b2a083c4391e2e18fc0f88d5305ae42140a9806f001a124410580b90da638ac0198035020e04ec5328aab158e265c34287cc8277112408583f504be356c0ce41078c7e07c41e285f50163168c5f44053802a277403d863f00320fec05882d900a60fdc35190c10c56052466740538162014c03d8019219a00546d180cf05b207c4825910905ae0a4c31f8db70de61b9423c861102e2290a058c01500f602c431f801903e20fec01e85e70b46144c86082f48163005487f8053802a01ec31f8053002a01ec149863f0c6600640f8904b009a06dc33a84710bce168c28980b100de41042cf8db1177e1d2489682ba816300540268675146a2804037897e80f701ec4f28019016210e478b807b049604cc4df828913ce26e44f182470cfe1bda058c01513ba01ee00c80b1020e04ec78b807b1496137408f407b816201ec575813b8032003400c8a33015a04cc6b286d7055a18dc24684ad07f60444336841d205a39ec03484750cfa13fc1e141338d2e1702083c01901623c5c21c807b055e0fec31584ad14fe28cc6b28fc5020e02b40398077060201145f5410780323c5c1fd862b08720abc336841d18ad01ee00c80b1020e368c6a9859d019e092c78b807b14960ad406b86f30dba1b940b88611202a12944d241078496) (ReplayFast.packedGroup 6 0x322c01e82172062009c09f812902e2242a08ac0c9001619cc08a8073817a3864727843f0f3e01cc3414115802a04f4087c5a30a262fa2039cbcf02063a04039873a819304f40058673088a032405e83b905063872064c041001619cc064806104be03a40bb40c9827a032408783f7002a144c2d18c18821f002c33980c913d612c40408aa302290326020813d0042002c33981110c5e1aa435184b1021e032470c8e4f0f3e0c1c18490bb07b9043e22280f301f2018412f84050c4a05fc3b687df1a15032609e8041048a002c33986a3088a0324354810f0962050c16a842306c9050e00586730d4627ac35481158b62088a087c015001619cc4f58675088a040c053810f004e04fc48588ff056623aa087c01513e6298c53a82b3144d0326005867313d6010412a81768083005409e800b0ce6010406481150242043c09d4121892602f41dc8e4f087e0fc429f8731020a038c03b4115819201840dc40c9808204f40058673019210fc08a410f93d603a41fb9109021d045600a85130b4604541fb8c18822b005428985a30bfa054a064c015001619cc08480df020d010609e800b0ce61aa435189eb0082053408a8493077210fc0644115802a04f400586730d4627ac020814d0cea00842d18513022a14ec884812119b60d2466c4115827a002c33986a313d612c4020814d004203ec07a8143005e0c540bb84971d020dec02c81148287005407a85130b461a8c354867502c2050c88483eb0241050e7c787a70f1207b42e985ab0a36050a0b0c0150a26168c03187892212325a020c00b0ce6058405e804082c300540058673027a168c289812b02a744245f9413d801619cc010813d1f463da428786d709b2359424c81110102049e58b8aff083a01a4093414f8dae3e8c7b4850f0c160efc24c8111090a16fc1b587d0827b1b5c09e84c1146602b40108d65055a002c339813b13d603a47db80df0d4e10742c590cf00ee291c02880b28283359415684990c6e044420e902d00d228e204cc0990ed2182a09ec00b0ce61114519813d1aca28cc0568fc5001619cc39580651f6e05040a6c06102ed05066b28fc5146602b43958069088a126431b81110212107c1b2413d81f2446a096c5811ed23e8c1568499001619cc08886d10f3e3eec26c80991f620c7a094c01512ee268c3df899482430054527898d13fe2a5c516903102e1045608a8076823f1ecc6ae878e821f005408740c987e2032429f410f8b46144c66e40dd8c160efc2f18e6481af153c1aa835b08561e7c882861f0c15031e0308792816b005449b4085802a2a52010c0890d82002c33982a90042069c1638667145611b43ce80710e76021404480210552199c0058673088606e2010c00b0ce63d8c0dc8015016a008404486c1001619cc7f785e71072094412e872f04e60b2c5238731064201d43378d650a260b0205ac1b9001619cc0108417082a02243608fef1072097477f8273016a0c840388ebf1ffa382a05ac015004202242f38839059609445238eff04ba1b04688800b0ce6111418a84171fde004402c80b52262144c16089db021d02d634f8d6508ca164c6ae81be80430224360800b0ce6179c15480d70042168c05a80c7015a037408f8075029635a43b680ef1e7e3afa08fc0b500163c9433940dd801619cc06380ad1072097477f82730d3e17bc39780751ad23afc22d845903220cb421240b5816a022406b80210bce168c005867301ba06e425786c11072097413983210bde01c46478d691d7e03c422d85e5032102d60448021001619cc3608d11023e005400784450862179c114845b1d1a029c07e82e70cea257c4a2892b129e24fc17d80b4823f002c339808901ae00842f385a301ba20e412e805902c209cc2f781ab045e15440bd40dd8d3e0502010c00b0ce61dbc5198d65015a01d439f8015001619cc0448d65146602b403a860d01fa03ec3b7802101ba344489f895a81bb183400586731aca28cc056807500e21dbc36080dd1dfd043e384826481bb0cac2f984af073a08a4027846b0a1a0e62010c00b0ce60b1411f8021171e013c0b740d78112034e1658839037103463748fda818f1b641548d0b02421dac3b640c5802a2c0c49f4093938626ac4d982b313910226044848d00163cbc3394089802a01bc0834019802a1f4a005c00b00321af400c8135002a002c54e810680170064044829f0cce002c49640898032002c4fb8135018901ae25684e48017002c33a8f7902a50126024806b0d0a19ec573406b94f219dc540404995ca2bac33f8a7e8017054c00c800b053e179c3338f7f009202244b4896b052624d40358952811328ac00540499e0e0b1c34d8f291ee5002e0a98019012604a40058049027e031c044813501ad02265268915048e022417789a702662aea063c129018e03444898a4b095a0b4c11240d1866a035a063caeb066a2452024c00b02a6024c00c8129150228a4782875b0e960abc1fd862b091a012453f8f5b1e562992024c48d055a3c6c519821f0d2e40ac06e400b8032054c04981291e2e0b34068800b01a604fc48a84a1021e3d6c48080c7009223747b388fa821f04a448a82b905121d243aa87570d6219947ae85a50c220b6c12283bb11a9034e78b82408093112405e848d0091002e00c815301260b34068848d1e563c5c478810f0252)) (q (ReplayFast.packedGroup 6 0x3fbc2598dad036e04b4061848b0ac61c6c0ff823104be03220ffcfb504d209cc78b80df1fde040c13385e9042a097a048c4b3038d022e06f8fb71f6a09cc7f7808b02063cb4103805d1271022e0f98def01ce3fbc045844103fe2942045c1f31f6e022c048817904623ed413c82ed13d637bc78b80df1fde019407c802b046a081c3b6848b05e2291c3b88c330d9e07fe1d38a5c83e73fbc0f981f483f7017410341f5803201b20f9c1f301be3edc118810283e73edc0578fef040e00a4780806c81cf27ac06f877f01be3edc045820707820bc44e7832d01d2039c72580e71582158c18c41ed864e08ea08dc11b19a20d24669411b86860d1466b410d852204340d286eb0d72046a0f4c55d0f8a15820f3c1e5067e30320f2c349067a30120f0c639009200020efc45b0e05077670d8277063107561fe83ff190502de05b870083a7104c44441d18f4a37b20e4cf4d062a349c28f41bf88ba3a3a0ddc45d0a9506de3b68f2e835b12ac2a241ab894e110c26541a9806a3a420c8c24d055e29ba096c4cf0b9a1322093ca1f024217ac093410f821e04e4096418d826a02ca0c2c36b095236140c2839e83171224338900282ff25bc7388d8482fb135c873417b89123d920bbc8610aee228a0b8c6c511ae15dc47e416f8f7623e20b0c8670f22227a0afcb1109c20a0413781590ae23b3204ec09d09b2198209fcfef027b002c339410785ae4154040404d848a00f4083813d037204fc036804d1e02019c00580bb071e19cc7db80df1c560402083c03d020e00640aac14500ed041e122810700c7079400580bb054a3dd454986731d6e1dd40728ff9047e04042228062820f430442840b5816a0514083415384ba06e20a7c26b212105361ad802f0631005600a85128287005449e4141802a410209ec015221104ce00a88e0825f0054559412d802a239a095c01514b104a600a8976824f00545084125802a27ca090c0151435047e00a8984822b005444e410f802a21e2083c01510b5037600a893e81b3005456c40c98dc60422061c6310b5e40ea05fc44d021102de2238ee280cb0194889408d891a34cc00d400f801e0dcc18840758c7618f40464073802a26f40a2886e80e3012c199406d802a22e40a28a72809b005405e807100e6214402680c9127a01d40368fb90c5643e405b87770b1a1a8c1fb8cce816f09d40d4812e80db01b403ac2a304b6445c05f835d0aa207a40c8406d80ea09d4105404d817a01c442880730546096c6a98da30972412c06a804d046642140af876300e9013600a80bd00e221446d180d5209612e46a98639022601cc151815d04b6013435480c3016e17fc326864b0bf6343c7f583c300da0e4c84283710492405402e8d1902aa0d7205bc0c30972354c151815d04b6352c5bf820f208a377422b81c900da194405b40d7802a15ca064c015117a051453b40c7992a324419d8c92817b13e403880b3802a108204cc01503a101de00a88b880e70054151807304e60d7413a807110a23edc4f5893d00eb1ddc1108d4680e701c46bc8fb510a101c6010800b04b60e6c05d867303ce3c0436c807100ea1cec02c810080d30e4420940579eb61d4c357811a8083002c3398fb7036e3ed2013c6cf14a2263c5458133153d006e00586731ec600660058673004e010402b807300d20fdc00c8111017a386421f879f09ee0f341ad8af300360482034c01500e6009c0208057001619cc2fe8069221201da039c015004e010402b800b0ce61aa435185d50f4e4424039807780ee04842d18513192d01de0cb825e80e7002c33980270082015c35189eb0299015e010800b0ce628cc6b285810dae03ec07680571f46053c09680d7018d015e2c080570bae037423240578b02031c08f4041801619cc020805700e600540874057804e002c339844500ae01dc05e810b02060204072855904bd01de02b800b0ce6010403b89eb07ee006203bc057004e02042ac817680d3009c04085590371015e00586730082009c35486a30ab227ac0bb4041804e00840058673022212646b285810dae010402b8fa31f76136409387b280af010401385811aca008400586731d0a015c23285d70d4e1ecc6ae89eb09620d4c6cc903c80af1b5c01385811f8a010418c800b0ce6192c30583bf0bc6015c03480d90f5210a2034c00b0ce6009c2c080411d0a00846b282ad0932107481680691fe9015e01380410dae3eec2c0860b0bc6157c3258fc5063228cc0568021003a3594005867301fa03c40cc814100ee015c05940418dae009c2c082ad0932002c339844500823e8c7dd84d9013101060058673088a009c2c080410d4e175c2a7874308ca02341df85e31c3901060058673088a28cc36b80270b02359401084b10082119406480ef0652041c232837d0319041e23282ad0932107438284f48193002c3398445146602b47e28d6502121cac06c865500d21c147fa4041888a136430584670ed1009e0058673027a0104064811501e603fc07c8027092638641dc81251c9e1e7c1f8826b0a2a37f418b8f2d0ade10aa013c0150082045407f80c9048a04f42d18513004e041c1fb8cff19f600f41a489ff152e2a3454c82b90f7d041e00a800b0ce627ac08340278082045407c80f3048a04f4010800b0ce619d435189eb0256097c0c580150a26168c6338cb918ee) (ReplayFast.packedGroup 6 0x8120a5c29d029501ce09c8072848715542ab824303ea142c2aa824301b2141c0bd42438aae07ca0fac1f5156d09065ec81e717ad088e244822320061acc0be800506660bda11ec2cd1a7228246fd423b8886048a114c64b1df505de0858d9b036d02de2568181024211cc05b906482c308a44ac40e982c221a42bc8176816f02dc1898ed90a2a1faa031c0e91dc23c5c031820481d3018c03b813901d2019a11ac17f028d02b610481e908ca3da4163868f02fe179c515813d164228cc52381b501fa03bc056873f0ddd07a60bf802080fb005c004807c834b069437641e18c560524616417393b605ca0eec1f51291031e0638a1e810b021461f8c3d03ba30e2042c085186e078461d408583d2021461a423397fe0754604412f8342068c69c812e8037006c118c38f0015052e0a581c2845f12a41158e711d1108ae2548e111d0e3732112ce69044908a649a861712d506460c881450431089e0308192844b34e411f42239ac60e2a0fbc1f70255088629a899e8437086c4b14193832603e40dc8f0701e6223410fc8d50272217210dc193037203fc44a42178d220872102ccc5042d07fe24382048327064c0ff83f8842f21540a288f083ff02340dc419381f203fc07981b903fe24e407c80ff01e606e42568da51cf60064216802d00be00bc78b82b104d209cc0228da3042e0854315821b0326132210dc5f1048a36b423b8487099e059c33a8333116e0f244aa421783723c5c12f420f8b3e081e0538c2883ff12b46d282731b5a201c12141fb864a15fa042c347010907d61d3808483e70ec404241ed868a02120f4c3410109079e19f808483cb0cf404241e1867602120eec3390109075619b8084822b0d2404240bb822a02ea083c357020d053616c801a80eb142c0a6400380720c5c18c83df000600041f286751d46058c03a85af1cc214942ee41718d220f9a0b7c343010904be76d8180823f0f2c1ff83fd18f104560ea8c81080633e2083c4491b2d035e63983cb080232a2062c1a7053a0b1c14340bb98fe33bc2008cf480e705c40b7400b825e0314039825902fe002c08c8f01054a02ec68a8273074e3b9c3ea8084818b01cc09d817f0016006408c4073818a047c062885100e605fc06280d7022a280433a817f10a2041c1fb40c5a17e02ca050c0a10189076626881dc814317242e58cbe813f027c0508102838307a40dbc50306ce0212034c39500d2222204ac095047a3aca0c9c48b02fd062e2888dc082430d94090808483030d8c384808480e704d4039417f952601b485f8a930165033e0c5838b02fe401203cc36b0c6e352c2cb82ab07163d9403c83dd03910216042818114a1021604280cf1536064c78e88968327033c54d80850326263c2ed82648327033c54d808503262a2c30382648327064c54f8085019e2a6c34e813911e60b247498487151e0a547c98a028327033c54d8a310109033e04280cf153e13cc13240cf83262a84042867704ca12b409f888d112e033c6948fef145e2a4425086171e0a1d6c3ae874b0d5a15245458f570862112420483b7151d064e04284ab04ca0b5c0c08a510d2a120c2674181810a0b640a2808d112d05b618b8cab0629058e33a808082b7169c0a840bd817a06e20a1c37500be2f1a09bc13503dd04ae095873d002a288c0a1866b001604da0a1cf2f091a04de09c887a825700540958137141a12b430e8a030c0e0ec450f41378256005409b83a7140504de2268895075a287a096c69d043904ae095801b10f504ae0a287708047008c0dc411f823e051443440238256008c12d825d00362142011c12b028e03647b8802310a104ae0a3812d003210b4005806c822b04ac0a28114825b0a846aa4063849e018a090c1e503ce300a08dcae71e222922073ccc30b8e331a061c0c312d1037630788c481a3136c28c40c984a63832063c8d312ce25440688964816b02d409440c5996a171c65b40c392a617d449640b5824215dc50f40af89120dac28040a7814e02bc48f894a815f15dc2ba891a814f2adc48e857b12c9024e2978fa6812318dc0f0408b898e0f5c01c8c4a809b37b470b4033917e051453c40239526006a00ccfef0046110c0fa8fef0046110c4f5814300323ed413482731f6e02bc1188215040e058c0198f01016900667da826904e63edc4f58023088a10fc2218fef00320fdc35185a302ce02bc103835d1c5202d41c78f01070e00a406240198046110c7f7804d15260062026c023088a10fc08981ed074a044c7da827904ea3edc7f7802308860134196840f072e0e54329903f02b607d2026c11303da022c7da827504d23edc7f780230886013422280df096610bc23583bf07820e6410385af045e05b428485170386020c5e380ff00ba031c06e408b81d227ac011843f08863fbc52390dd152601b2011c02303e627ac7f784b30259008e04980c9018607cc048808b026e037c7db8fb504ea09a417680e71fde008a049c0c901863ed41398fb701be040c79681fa8047133c33a8a311bde3c5c053823100460424122811b0126051443e889910e63414449411b8a06064c2eb81c3004f020c5e3402380ca03e401380230302046c1d3814503b221d20c0c145112d009e26786750382009c1d38145114103260f989eb01be3fbc2e781810049030e0f9809105da3edc4f58f1701be)))) (q (q (ReplayFast.packedGroup 6 0x53402081ff04c900960bf814d008207fc09481b7004a010e00c8266804b04a40ef813f008203b4213823b0a7203e40bf8095013205f4118859f1aae00942b18ef70c51010609480df048a07340bf8095029a035c05c809904ea09bc0be82310b3e355c02182770082423c0a9427781be04a405c817f0132025413a814d01ae018403642758bae11bc7528061004509be06f8245039a099e1238204848b091c0c9825d0489037e094817f012a0534133882b01be446a065c0d30195037e133814d02fe144404a882b0252042c08180df0172077c123813f069a175c212874704ba0812133c129017205fc04a8099036e09962eb850708de41cc2ad41ff807202aa04fc7db01d60c5404f81fe84c7098c66f81e719cd098e0ea81ed19dd001e24d800681930324003417b82f6001a035c06b000d096e3a08006816f02dc003406f80de001a12bcf79000d085e10b800684ab16f4003412d825a001a0ffc1ff000d01f603e8006845f08bc003422b8456001a0b9c173000d06b60d68006820f041c00340cf819e001a128ce99000d05c60b8800682db05b400342479ec6001a045c08b000d02be0578006809b0134003423b9122001a0d5c1ab000d07660ec8006837f06fc00341df83be001a0ddc1bb000d06160c28006838f071c003423584fe001a118c993000d087610e8006811b0234003422d8f9e001a111c441000d082e12b80068413187400342018c06001a0fdc6b3000d07c644a800683df132c00341e985ee001a0f1cd85000d07867ab8006839f28c400341cd84ce001a0dec3c7000d06e66438006836b0f5c00341b385d2001a0d7cc4b000d06967838006807700ec003418da00a001a0bfcf2f000d05f6706800682d72a1c00341659caa001a0b1c761000d056e7a7800682ab059400341539b76001a0a8c6f1000d053670d80068293134400341478c12001a0a0cd89000d04fe2538006826f130c00341338892001a094c443000d049e2548006824b121c0034123889a001a08fc697000d043e3488006821b12ac00340e58d1a001a06cc4ad000d034e34e800681831a6c00340bd8d2a001a05cc4cf000d02d626680068167132400340ad898a001a04ec48d000d02662458006812b1224003408f9bde001a040cbff03da304203dcaeb0c2e292a03bc00706d612242548223019e25bc6b1817d1051019e801800680a7001c00086750711013e6d6800680830104003403d9c2e001a01bcc7d19d6100c67040238ac2090c2ad401d858a345c2b5401581820842006cd2f000a3a42005c1d51945001e0068007002a002c8608fef133605243158bea802b0034003899b001643047f782c90416052431580291859002e059800d003a04fc14f800b0bce008c00a85a31ba60b92005c00b0019008e0a9800c800f00dc00380d30045001e03b800721820262003c037010200f434780bd000e020c03b813900ce3fbc0f0403d806e02f400380830b3e05046144007807a001c0278077006e02f405c8053039e05440d9863503c60afc086818d041100f603b8037017a02040b180d90d1e00f40594053a18202ca003c08102c601dc01b80bd009e07c406c8139000e1a3c033803d828e00f405c4007891e02f42c3869f00ce0a8408982c9026a0dd425b8da509d6001c187822d050e06bc2c18d06807b04d40d28208806f00dc01e404f809e18fc03d8053017a08c403b8139011e058c02780d9034a02e2047c259217e08040994053809e00dc0b180d9024a02f4094805300ee043c0d2813680a7013c31f8037024a02f405a812902c60a7c2f381270ea21b6c02981bd03dd014e05e8129052e3db2027c23500a500de04082d90d5205fc0a6815480470204353801d0d3d002e1c780bd001500860cc81a1006e3c8200ec499003a18fc70b802301010076056801d012a126431b829f1f8a40ac047813c803b1a6c09f802102fe02b400e80950c6e0a7c0888a331aca179c5158df5013a011402782dd033206e2010c69b02fe126414f865d004204fc04a868f09320a7c6b2902b1bea0dac1c18051008a06042b49093027902b634d81e8812b1a6c34c80d9012a02b40e6846502fe1a3c2f387431f76170c0ad8c52812b1a6c0bf868f0d321264088813d017a025451580e4812b18dc2c8816b077e0252072c29f06a640b40da8729058e380a06bc511063502fe77181c50a2238c2031c3130301009601280d7023e048c350806301ca02fc44880610dfa3912091c2530d41047e031844503f5035e031844501ca047c312857f04a208fc06b8b8e823f1a7c01240d780c2048a012c063004a0202031c25b1c36096c221811f1bde035c3da823b00ba09547fc805900323d8c0418063019a005c56d80971839047e123825a81af018c12d84431bde039408f81091ff21b8c72b848d011a035c14f8882823f096c129824680db047c036425b801a28ac00c80b284a3094c006424d83ca05bc5fc424b83f204aa124c255032507d62b082431ab907ce57e81151601072601781c8827718841218560823f05bc08a8ca081af2a74010406d993e07b4656400d80da003409d40238b8a008a044ce0504863a12037c44d089211ca020c5b909021f3a00dc11f01ad0036006813f003602242468040803701bc09f801a80d7017403540e983e607d2039c07301d1091e04682458032) (q (ReplayFast.packedGroup 6 0xfc0018108803300140dd80b90052006474885d71b25000e09081f30006267a01fc03901da416c73982048017042c0179052800b010c09e80050192077a002c043026600a400280d3021e18ac5e3800b0316010c0148005178e043c31580ad01a604cc005838b034100160148727000a010c09e80de800b010c022862b000a04cc06c80b502fa026404a842d001600fc6c58107074a2f9c11f80b7048a00da005c043032200140058ca8808b0134002c005009601445e84005808634bc7388045066614e40b88127000a04cc09e807f010203fc07a80fb044a073c0b3820502023694139826904221dc4095814501b901fe0218d2f1ce20114199853902e20642022c0d30bb90016021813300520d3c30281fb027a00146978053033a06e201bcc0f03ce301a014c043027a011401b808b00ce041c03f8029045101fe6ee822a808b00dc0458133008634bc09e800500fe25bc13081d4806f014c0458133008600dc02280f903961b440e681b90222067207cc045006e022c02180a501a6095409380b504da083473840a5827a081486085ad0405011601b8053011604cc02180ff005201c4025817d1c5a02341178065012a063201bc08b0266010c01b80a50da200d418c816501a2011405b819101a6177a022c133006a0c6426b8043027a03fc07a817d040a03647398da5008a432482d81870f2900de021813d030203fc07a817d040a43046d1862b006d022e021813d03da03e4014808b045601140af8064811707b40b1808b011e3a5a0b1c0f9005205ac1308173012a058c3d480b282e703e40148043027a05ca0b5c0f90052010c09e816b02e701fc032822e82d703e40f68173008a057e0af8127087903e602181ed01f204840b580b881f303e40d4812083db010c09e808f00fe0ccc69784d7119a06dc0328029045d010e09481f10085021e085832502420d8401c808683ab163c0bd419d81a634e40938edb0012044c0ce83f882d702240b54037885a064401b418d809639c41a781db1b0e06342c78714806f07b40f381d5006d07b667281ed19e901362d8804c80cf06e404481e8801302540e6837f1e9a019c004800503a5032e11080ca83f300040fc8c010c0a2c340e641f983da304a0b5c36b024e1f1c0f440d783d2078c01d83230471032e76e8e230c0a11a40c68411012a014c1ca403b825200ec09e90c1043d02de06b8c10807704a401d406786f220aa01dc247026602dc01d806706d60e92033c24d048e04cc06583151e9a019a065c133048e3b6c07880f7042602dc01d87db06d606fc3028313204e05ac065811f01d105ae3e58d52816f091c07a8133013202540568605062a0c4c1d287db09b6135c05b862d1bb6032a01dc053048e04cc01d8d270fb6044c06c8d0e8077091c02980f701e204f407a81331db6084c127803b02d618ac0b083f90226036406d80d508ea22245fa80d7125a33f40fc8c6a849f03dc09982471db603c4109824d01ea030c5e6424d848e04cc76d80350da23a5c313831909b6135c20889e100a604a41268381021a04dc27e825b01ee03c410980cb81860584065424d8226044410f424781ea060420c82211cb6091c80a808121820582123c181083204f410f42458c8201ea11fcc1303ce302a11dcbef03ce2fc2114cbe103aa2f8a10ac149009d083604e809500fd076e0bd81330252073603380af006a0c6426d84d70a9a0f0a0e5c133025218120d0c359007d035e0f38c08819733dc0f38cfc8007135c0938002814b049404a8e9680db14bc011406b986e075461d40598a56008a018c1370ac204ec6bc86a0804b03a408f810f0bae034c018806d015a009409980f101ea03dc415818113c234e472d8991034202043bd81df02c100c6036813701d2034c2eb810f023e174c0e58025026604f401880ff01f6032c06b8059039a081403580a4832304f40ef8190839b009407f813d1a7239a411f819102bb328c0f68cba8203064467681ed19f9035e07d80ff027a04cc06b8d391cd217a411f821302c2030c66540d783b607341b680d68197143c71385a307d2059c13d82a300e208340ae8c7a806303a401281cb019604f45e3807f0062377411740cb804a175c09e810f01a60404065824f040718ac0c88080819700942eb81811a7204f406981df0196080c5e341dfa18208120edc1db03da075467941db99c6079c67441cb80da04cc41540a581f60e64705846b06e6369413980a500ba076a036c06d01d1056e2d6820480db056c2eb806c82b71c0428886d10f0608540e5815b01820b7c3cc859e82b71e0c0e5882b024a056c0ef82288397175c0e542159df21e0c08541d9918e051454041cd826208120a7c14f05be0a8c12f414f829e1e6410a80c104bd072e0db8075105506d661b81ed187d05b661d81e7187d058e2eb80b88117022c13140f9849a2fec0ea8c0280eb0494027401984c201d401c810a801f03e400c806100ba04a4047816d062a0fb407681630cea003a08bc117039506be094808e82f3023410240f9803204a403081bb004a0944021825501d100661238019043d037e0be820481af084c061408b822a07940b78ce0810f142c0ec400f835e06d41dc8129027e021c1f781790002003c04540418082008c23587a2808304fc01181f50f6d009609480b902fe026404a802504ea) (ReplayFast.packedGroup 6 0xdac23a841103a638ec0f4401b80260b9a007c2c901b202f40de813b0b5a409c0dc8062801b001c0918003001a043405e80b5012a03a2006c00f001a006c00a800f0016001c0918133000a000c03b80e880371ed410f400d800a003c006862b003a1504009821f0042000c77f81891fbe006a010c0130016001c0918133124200840fd87a11be9008600a8013001e002c0038123000642c40108eff004a3afa010c59f00e6330a00ec005000e18ac007800d0016048c0998003003a1a944908021177a2eec0748127015e0dac0d881fa8043001c09180050a6e019c010401d800e048c001801d004614bc0f18021800e048c00fc00301d10076002862b001e00345de8bbb0037002c0038123000603a40f1818503b5006604c803c802b0264060803c8027001c07b8ebb04ba087c007c0050279002e003800b034a03f4145400b858e001c09980030016030479a8f9303720552005c00f000e048c029800b012a0b1c0998005000606e468a801305be0054067817b034e3b6c0e140158ae2056405780a3018a01f42b64013812a355c7ef807d019e15b4057400f8ad6001c0918005001e004c129800b058e09ac11e80d68027094c00780071f92199c0ba80f503d5003e16380070246000c011856100b214c46a686668017080409a8007024604cc002800300160a746ab858905f2069c15e843b001a15840ae400b8106007a003c08f000e049c0054007800a001c00c82e70d9a02f409e8003223a020c032829d1aae3aa42b5862b076a006c6ba801314920eb451b400b8016001c00c82e70006003c02e805f005a00ac2b08025038a0414002800700320b9c366801d010a0b142b5826b1411003e002800700320b9c36680c1027a000c00780251d7e0074860801e801f01d4007800700c2001400c82e70d9a030400180151daa167c00e8ee10b46029c6188c4303ee308a00fc59f00e630a200ec0c10006167c05e80050c5630b461480178236114c03d4015800e0184002801905ce02f414e856b0c560052007c00700c2001400c82e7017a0344007801582c230b2007c005000e006417380bd01a2135c03082c50fb200740548ab10305002e0028007027a00bc05981c701560c54771805b00c2002c0e2800700320b9c0608003041d002e88e814b0105001e0078127000e094c2b58ee11456042c0848fdf04e200e404d80e1003e13c40664007800e005c00581211e26005200bc08f001e00143159027017a06b410e81250625002e0038121001e002c081877f1d76001c3d7801504b206f409381ef000a000c05c804f038e19d404e81ff002e0332005c00f000e1ebc00a82591d82049c0f7808f000a000c07781a500420dd401a80b90016071c013830b0b46053a010c01501de069402a800f000e1ebc12c81bd024e07bc0478005000603ac3ed809f043a013c0e386750156005e01083970142046c00b4021824e071c0f7808f001e000c0a9911d017e009a00ac00f000a042c0848039013601541ba80ea801f06dc003c003000e003c00a8253021600742988023009e00841b0824300720522010c1d1009d0056003800f000a02e4366808f000a06f40018beb02360eb400a400f800a000c11881f501a210ec1b0810b00720852003c0050006003c1a68231000e10ec31580d10216042411b81c1184a3b840104007801e00a40848055024e071c085809b0172001c2b58ee1053a04745e34007800a03ac09a80068053097412981bd000a05845f5401781ce031a007c52f0006008a002c017000600140948040800b000c00b802904ba003c002822c8053003c0948086802f003c00b401984ba064a00bc01704b206ac09f8019038e02c200cc01704b209740d5814d0185005e09481af003204a408480e3002e04fc09283b9022e07f200cc1770252003c88d401788be05fa00aca370c2e2aea006c219027224140ab8914800f048c09e800708c2036416481e105c20a740418142800f00340918ea9000e042c04d80eb00aa0542006c123027a003402a80151d5203ac047911d1839005609e81230182034c23080d90592078417083e3053a167c5e38061040d0036091835f02a20dd423040078246011c1da8017012e0d540a840058a56008c6dc850b0445000e0028003025a05e2002c0050006010c09682170322048c06c800703c2051c11a8477043a19d4006801900c20054860862b1859005606c808d00ca39ac0988d3b01da09cc42e90c1011a05145328a7f0532015c0ec89f7002a28a200cc00d0006085c02190c10c5604b40918bc703ae06445e9400d8006085c02190c1025a089c315819117d50016001812d008610b2001c003000a07c401480430b8a02e4087800d178e10b410d824901e6065c315803e801b001405c811f0006010c2e28019001a086c038808f09c6135c29a8093004a1a2a00cc0b90a6e02240a9400d808600140db808f001701d4302400382fa010c0018019001634e40228701001a067c01784ed00e10116002808e807f02ec0f38115032233c2005c01900060014014803f008a06540c7800a808b05b40f28115187900fe5e581e51791002e00c80030332002c0cd401980860014014801900d607940b78c34803300640da811502de30e200cce770a6e2f42001c003005205040ee400b805e0062001c043000a04f400580390032))) (q (q (ReplayFast.packedGroup 4 0x1c350815b0301003e0008133001203dc091812900060034350813705a204ec003812f0075003600481bf001e03dc0788007024604cc001812703720e6402c8181048201bc006400f8012001c0918133025200040018e2113c2088472d81b9203a11bc02481f8801b08ec2d1824b006d002609180090006016403681e901d1002e0fa80070466000409481908013002400381230252000404682052182368c0c8862b016d002600381230252000400481cb0149002609180030002024400381330252049c0078009015e00340058080801f000408981110409002e0c885a10015001e07a8006801b2c6c0088f80801700040bc4007800202341028e7301b236941348da3000e0004001800b035e082409e800d0e2a003c09986a103920502007c08f0015003600580d91b46044c0038209012a000400180790d41002e005801f0132082a005c0010006001c6d186a0800f000412b820501b202d404a80030172048c074400583ea016480e40018026002c003812302660014001800d0226430475d8ea901b6035407a800f003619d40568001003a01a400a81071db60c4c01d86f5033d0056003800d1d7603d4091801b000604cc00582c901b6035400290c1001e02b433a8001003a00945f381b3002a04640c082330062005a00ec0d90226) (ReplayFast.packedGroup 2 0x32002c003024601b4099800500ce365a002c00302460034002806d001500160728004801b0024091813302520004001800d0d42003c008801300b207d413090150fb5004e00481230266001c07b80111db6068c01d40118006048c00680010d420234008805903ea40541024011800202340018123001a)) (q (ReplayFast.packedGroup 1 0x1404a8168800b049c059800d0012001c091813302520004002800b01ca064400790c10c5602dc0658080801f0004006800901e228cc102400b8032) (ReplayFast.packedGroup 0 0x8003000e001404e8032800f001404a8007028a02741d688a0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23671 : (runProg 6 (evenMask 217) (s23671,get4 s23671 0) p23671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h76 h80 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u16 (R u8 Z362 8) 16) 40)
  have u6 := (R u40 (R u16 (R u8 Z368 8) 16) 40)
  have u4 := (R u40 (R u16 (R u8 Z371 8) 16) 40)
  have u24 := (R u40 (R u16 (R u8 Z373 8) 16) 40)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4580 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1342,Z5613,Z1342,Z1342⟩,⟨Z2199,(R Z6847 u4 4),Z2199,Z2199⟩,Z2991⟩,⟨⟨(R Z296 u72 72),Z5131,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1496 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z7377,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3274⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5295 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1735,(R Z6006 u4 4),Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z7847,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨Z984,(R (R Z5451 u60 60) u124 124),Z984,Z984⟩,⟨Z1968,(R (R Z6492 u24 24) u88 88),Z1968,Z1968⟩,Z2764,Z4182⟩⟩,⟨⟨⟨Z35,Z4675,Z35,Z35⟩,⟨Z1375,Z5648,Z1375,Z1375⟩,⟨Z2233,(R (R (R Z6947 u6 6) u24 24) u88 88),Z2233,Z2233⟩,Z3042⟩,⟨⟨(R u65 Z447 65),(R (R Z5162 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1530 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),(R (R Z7646 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z718 u80 80),(R Z5335 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1788 u39 39),(R Z6092 u6 6),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2579 49),Z3735⟩,⟨⟨(R Z1040 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6580,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2785,Z4238⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4722 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1411,Z5698,Z1411,Z1411⟩,⟨Z2273,(R Z7020 u6 6),Z2273,Z2273⟩,Z3169⟩,⟨⟨(R u76 Z500 76),Z5188,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1568 29),Z5843,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R (R Z7679 u24 24) u88 88),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3462⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5378 u20 20),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1826,Z6252,Z1826,Z1826⟩,Z2628,Z3857⟩,⟨⟨(R Z1142 u88 88),Z5540,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z6680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2833 103),Z4356⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5093,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1473 29),Z5724,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3233⟩,⟨⟨(R u76 Z546 76),Z5230,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5867 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z7735,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨Z922,(R Z5411 u20 20),Z922,Z922⟩,⟨(R Z1866 u104 104),Z6416,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2679 u124 124),Z3885⟩,⟨⟨Z1254,Z5580,Z1254,Z1254⟩,⟨Z2174,(R (R (R Z6819 u4 4) u24 24) u88 88),Z2174,Z2174⟩,(R u49 Z2895 49),(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,Z5620,Z1349,Z1349⟩,⟨Z2212,(R Z6854 u4 4),Z2212,Z2212⟩,(R Z2995 u124 124)⟩,⟨⟨Z340,Z5139,Z340,Z340⟩,⟨(R u29 Z1501 29),Z5757,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3284⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5304 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1753,(R Z6020 u4 4),Z1753,Z1753⟩,(R u113 Z2550 113),Z3649⟩,⟨⟨Z1018,(R (R Z5461 u60 60) u124 124),Z1018,Z1018⟩,⟨(R Z1973 u104 104),Z6528,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2773,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1390,(R (R Z5660 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2238,(R (R (R Z6977 u6 6) u24 24) u88 88),Z2238,Z2238⟩,(R Z3047 u124 124)⟩,⟨⟨Z478,Z5174,Z478,Z478⟩,⟨(R u93 Z1534 93),Z5798,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7658 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨Z722,(R Z5346 u20 20),Z722,Z722⟩,⟨Z1799,Z6172,Z1799,Z1799⟩,(R u49 Z2591 49),Z3763⟩,⟨⟨(R u93 Z1076 93),Z5508,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2044 40),Z6596,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2810 u39 39),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4727 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5702 u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u76 Z2281 76),(R Z7066 u7 7),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3183⟩,⟨⟨Z504,Z5192,Z504,Z504⟩,⟨(R u93 Z1582 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7684 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3495⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (R Z5387 u20 20) u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u40 Z1835 40),Z6288,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R (R Z2652 u20 20) u60 60),Z3873⟩,⟨⟨Z1146,Z5549,Z1146,Z1146⟩,⟨Z2151,(R (R Z6722 u4 4) u6 6),Z2151,Z2151⟩,(R u40 Z2846 40),Z4402⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5099 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1484 93),Z5737,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z7237 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3242⟩,⟨⟨Z557,(R (R Z5244 u60 60) u124 124),Z557,Z557⟩,⟨(R (R Z1658 u80 80) u88 88),Z5871,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z7756,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨Z931,(R (R (R Z5415 u20 20) u60 60) u124 124),Z931,Z931⟩,⟨Z1871,(R (R Z6452 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2708 113),Z4132⟩,⟨⟨(R u93 Z1287 93),Z5588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R (R Z6826 u4 4) u24 24) u88 88),Z2179,Z2179⟩,(R u113 Z2933 113),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4611 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z5633,Z1356,Z1356⟩,⟨Z2219,(R Z6872 u4 4),Z2219,Z2219⟩,Z2999⟩,⟨⟨(R u103 Z344 103),Z5148,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1506 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R (R Z7633 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3298⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5309,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1758,(R (R (R Z6054 u6 6) u24 24) u88 88),Z1758,Z1758⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨Z1029,Z5476,Z1029,Z1029⟩,⟨(R u103 Z2016 103),Z6543,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2777,Z4219⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4700 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1396,Z5670,Z1396,Z1396⟩,⟨Z2242,(R Z6987 u6 6),Z2242,Z2242⟩,Z3051⟩,⟨⟨(R u76 Z489 76),Z5179,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨(R u109 Z2420 109),(R (R Z7671 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R Z772 u80 80),(R Z5352 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1811,Z6192,Z1811,Z1811⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨Z1095,(R (R Z5518 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6640,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R u103 Z2821 103),Z4252⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1444,(R (R Z5714 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2301 45),(R (R (R Z7113 u7 7) u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3198⟩,⟨⟨Z531,(R Z5203 u20 20),Z531,Z531⟩,⟨(R u93 Z1592 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7690,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5399 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1852,Z6364,Z1852,Z1852⟩,Z2661,Z3877⟩,⟨⟨(R (R Z1171 u7 7) u24 24),(R (R Z5569 u60 60) u124 124),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z2158,(R (R (R (R Z6736 u4 4) u7 7) u24 24) u88 88),Z2158,Z2158⟩,Z2867,Z4442⟩⟩,⟨⟨⟨Z281,Z5116,Z281,Z281⟩,⟨(R u93 Z1488 93),Z5743,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R u76 Z595 76),(R (R Z5265 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5980 u4 4),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z7780,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R Z959 u20 20),Z5432,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6468 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2734,Z4163⟩,⟨⟨Z1307,Z5599,Z1307,Z1307⟩,⟨Z2184,(R Z6833 u4 4),Z2184,Z2184⟩,Z2946,(R (R Z4541 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,(R (R Z5644 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2224,(R Z6882 u4 4),Z2224,Z2224⟩,(R Z3023 u60 60)⟩,⟨⟨(R u1 Z408 1),Z5155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1510 29),Z5782,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R (R Z7641 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3305⟩,⟨⟨Z671,(R Z5314 u20 20),Z671,Z671⟩,⟨Z1762,(R Z6074 u6 6),Z1762,Z1762⟩,(R u113 Z2558 113),Z3725⟩,⟨⟨(R Z1036 u88 88),Z5493,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6564,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2781,Z4232⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4712 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1407,Z5688,Z1407,Z1407⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6995 u6 6),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z496 76),(R (R Z5184 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1557 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R (R Z7675 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3451⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1820,Z6228,Z1820,Z1820⟩,(R u113 Z2615 113),Z3830⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R (R Z5529 u60 60) u124 124),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u109 Z2110 109),Z6664,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2829 103),(R (R (R Z4302 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5078 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u76 Z1451 76),Z5720,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),(R (R (R Z7117 u7 7) u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3207⟩,⟨⟨(R u76 Z542 76),Z5217,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1606,(R (R Z5863 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7715,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3530⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5405 u20 20) u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1859,Z6396,Z1859,Z1859⟩,Z2673,Z3881⟩,⟨⟨Z1193,Z5576,Z1193,Z1193⟩,⟨Z2165,(R Z6758 u4 4),Z2165,Z2165⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨Z292,Z5122,Z292,Z292⟩,⟨(R u93 Z1492 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3267⟩,⟨⟨(R u76 Z605 76),Z5281,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5992 u4 4),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z7821,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨Z971,Z5439,Z971,Z971⟩,⟨Z1956,(R (R Z6480 u24 24) u88 88),Z1956,Z1956⟩,Z2750,Z4176⟩,⟨⟨Z1323,Z5606,Z1323,Z1323⟩,⟨Z2188,(R Z6839 u4 4),Z2188,Z2188⟩,Z2978,Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1343,(R (R Z5614 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2209,(R Z6849 u4 4),Z2209,Z2209⟩,Z2992⟩,⟨⟨(R Z297 u72 72),Z5133,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1497 93),Z5752,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z7386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3278⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5299,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1736,(R Z6008 u4 4),Z1736,Z1736⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨Z985,Z5455,Z985,Z985⟩,⟨Z1969,Z6500,Z1969,Z1969⟩,Z2768,Z4184⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4682 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,(R (R Z5650 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2235,(R Z6954 u6 6),Z2235,Z2235⟩,Z3043⟩,⟨⟨(R u65 Z452 65),Z5163,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1531 93),Z5788,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z7650 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z719 u80 80),(R Z5340 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,(R Z6096 u6 6),Z1789,Z1789⟩,(R u49 Z2586 49),Z3737⟩,⟨⟨(R Z1041 u88 88),Z5501,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2029 103),Z6584,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2786,Z4239⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4723 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R (R Z5699 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u76 Z2275 76),(R Z7028 u6 6),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3180⟩,⟨⟨(R u76 Z501 76),Z5189,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1569 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,(R (R Z7680 u24 24) u88 88),Z2467,Z2467⟩,Z3465⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u40 Z1829 40),Z6260,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2640,Z3861⟩,⟨⟨(R Z1143 u88 88),Z5544,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,Z6696,Z2133,Z2133⟩,Z2835,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5095,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1474 29),Z5733,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R (R Z7229 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3234⟩,⟨⟨(R u76 Z547 76),(R (R Z5232 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1655 u80 80),Z5868,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z7738,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z923,(R (R (R Z5412 u20 20) u60 60) u124 124),Z923,Z923⟩,⟨(R Z1867 u104 104),Z6424,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2680 u124 124),Z3886⟩,⟨⟨(R u29 Z1255 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R (R (R Z6820 u4 4) u24 24) u88 88),Z2176,Z2176⟩,(R u113 Z2921 113),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4607,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1353,Z5621,Z1353,Z1353⟩,⟨Z2214,(R Z6855 u4 4),Z2214,Z2214⟩,(R Z2996 u124 124)⟩,⟨⟨(R u103 Z341 103),Z5141,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1502 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3292⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5305,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1754,(R Z6024 u4 4),Z1754,Z1754⟩,(R u113 Z2551 113),Z3651⟩,⟨⟨Z1023,Z5462,Z1023,Z1023⟩,⟨(R Z1974 u104 104),Z6534,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2774,Z4204⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z5665,Z1393,Z1393⟩,⟨Z2239,(R (R (R Z6979 u6 6) u24 24) u88 88),Z2239,Z2239⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z483 u12 12),(R (R Z5175 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R (R Z7659 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3328⟩,⟨⟨Z724,(R Z5347 u20 20),Z724,Z724⟩,⟨Z1800,Z6180,Z1800,Z1800⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨(R u93 Z1077 93),Z5511,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6630,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,Z2815,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4728 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1440,(R (R Z5705 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u76 Z2283 76),(R (R (R Z7107 u7 7) u24 24) u88 88),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3195⟩,⟨⟨Z505,(R Z5196 u20 20),Z505,Z505⟩,⟨(R u93 Z1583 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2484 u80 80),(R (R Z7685 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1846,(R (R Z6354 u24 24) u88 88),Z1846,Z1846⟩,(R (R Z2653 u20 20) u60 60),Z3874⟩,⟨⟨(R Z1147 u88 88),Z5550,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,(R (R Z6724 u4 4) u6 6),Z2152,Z2152⟩,(R u40 Z2852 40),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5103,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),Z5739,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z7281,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3245⟩,⟨⟨Z564,Z5253,Z564,Z564⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5872 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z7757,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨Z932,(R (R (R Z5416 u20 20) u60 60) u124 124),Z932,Z932⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6454 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2714 113),Z4136⟩,⟨⟨(R u93 Z1292 93),Z5592,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R (R (R Z6827 u4 4) u24 24) u88 88),Z2180,Z2180⟩,(R u113 Z2934 113),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4612 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1357,(R (R Z5635 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2220,(R Z6873 u4 4),Z2220,Z2220⟩,Z3011⟩,⟨⟨(R u103 Z345 103),Z5150,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1507 29),Z5779,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R (R Z7634 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3299⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5310 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1759,(R (R (R Z6056 u6 6) u24 24) u88 88),Z1759,Z1759⟩,(R u113 Z2555 113),Z3718⟩,⟨⟨Z1030,(R (R Z5478 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u103 Z2019 103),Z6546,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2778,Z4220⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨Z2243,(R Z6989 u6 6),Z2243,Z2243⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z491,(R (R Z5180 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1554 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z7672 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3413⟩,⟨⟨(R Z773 u80 80),(R Z5358 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,Z6200,Z1815,Z1815⟩,(R u113 Z2612 113),Z3820⟩,⟨⟨Z1102,Z5522,Z1102,Z1102⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6644,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,Z2822,(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5069,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1445 76),Z5715,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2305 45),(R (R (R Z7114 u7 7) u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3201⟩,⟨⟨(R Z536 u12 12),(R Z5204 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1593 93),Z5859,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z7691,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,Z6366,Z1853,Z1853⟩,Z2666,Z3878⟩,⟨⟨(R (R Z1172 u7 7) u24 24),Z5570,(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z2159,(R (R Z6746 u4 4) u7 7),Z2159,Z2159⟩,Z2868,Z4455⟩⟩,⟨⟨⟨Z282,Z5117,Z282,Z282⟩,⟨(R u93 Z1489 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨(R u76 Z599 76),(R (R Z5274 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5982 u4 4) u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z7784,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩,⟨⟨(R Z960 u20 20),Z5434,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6472 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2745,Z4170⟩,⟨⟨Z1309,Z5603,Z1309,Z1309⟩,⟨Z2185,(R Z6836 u4 4),Z2185,Z2185⟩,Z2953,(R (R Z4542 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4662 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨Z2225,(R Z6883 u4 4),Z2225,Z2225⟩,Z3037⟩,⟨⟨(R u65 Z434 65),Z5158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R (R Z7642 u24 24) u88 88),Z2382,Z2382⟩,Z3306⟩,⟨⟨(R Z696 u6 6),(R Z5318 u20 20),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1763,(R Z6076 u6 6),Z1763,Z1763⟩,Z2574,Z3726⟩,⟨⟨(R Z1037 u88 88),Z5494,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6574,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2782,Z4234⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1408,(R (R Z5690 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2269,(R Z7002 u6 6),Z2269,Z2269⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z497 76),Z5185,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1564 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z7676 u24 24) u88 88),Z2435,Z2435⟩,Z3456⟩,⟨⟨(R u16 Z780 16),(R Z5373 u20 20),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1821,Z6240,Z1821,Z1821⟩,(R u113 Z2616 113),Z3843⟩,⟨⟨Z1127,Z5535,Z1127,Z1127⟩,⟨(R u109 Z2115 109),Z6666,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2830 103),Z4320⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5083 u20 20),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1453 76),Z5721,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2314 109),(R Z7132 u7 7),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3208⟩,⟨⟨(R u76 Z543 76),Z5218,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1628 u24 24),Z5864,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2508 113),Z7720,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨(R Z907 u20 20),(R Z5408 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1860,(R (R Z6404 u24 24) u88 88),Z1860,Z1860⟩,(R Z2675 u124 124),Z3882⟩,⟨⟨(R Z1195 u88 88),Z5577,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2166,(R Z6763 u4 4),Z2166,Z2166⟩,(R (R Z2890 u88 88) u104 104),(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z5124 u60 60) u124 124),Z293,Z293⟩,⟨(R u93 Z1493 93),Z5748,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z7342 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3268⟩,⟨⟨(R u76 Z606 76),(R (R Z5282 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1723,(R Z5996 u4 4),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z7831,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨Z972,(R (R Z5440 u60 60) u124 124),Z972,Z972⟩,⟨Z1957,(R (R Z6484 u24 24) u88 88),Z1957,Z1957⟩,Z2754,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z1327,Z5607,Z1327,Z1327⟩,⟨Z2189,(R Z6841 u4 4),Z2189,Z2189⟩,Z2979,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4599,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1347,Z5616,Z1347,Z1347⟩,⟨Z2210,(R Z6850 u4 4),Z2210,Z2210⟩,(R Z2993 u124 124)⟩,⟨⟨Z298,(R (R Z5135 u60 60) u124 124),Z298,Z298⟩,⟨(R u93 Z1498 93),Z5754,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3279⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5300 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1737,(R Z6012 u4 4),Z1737,Z1737⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨Z986,Z5459,Z986,Z986⟩,⟨(R Z1971 u104 104),Z6508,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2771,Z4188⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4683 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1383,(R (R Z5651 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2236,(R (R (R Z6971 u6 6) u24 24) u88 88),Z2236,Z2236⟩,Z3044⟩,⟨⟨Z455,Z5164,Z455,Z455⟩,⟨(R u93 Z1532 93),Z5796,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R (R Z7651 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3314⟩,⟨⟨(R Z720 u80 80),(R Z5342 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1796 103),(R (R (R Z6124 u7 7) u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2589 49),Z3739⟩,⟨⟨(R u29 Z1044 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2042 40),Z6588,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2787,Z4240⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4724 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨(R u76 Z2277 76),(R Z7036 u6 6),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3181⟩,⟨⟨Z502,(R (R Z5190 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1580 93),Z5846,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,(R (R Z7681 u24 24) u88 88),Z2473,Z2473⟩,Z3488⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5385 u20 20),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u40 Z1830 40),Z6268,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z2650 u20 20) u60 60),Z3866⟩,⟨⟨(R Z1144 u88 88),Z5546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,Z2840,Z4368⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5097,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1477 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z7231 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3235⟩,⟨⟨(R u76 Z548 76),Z5234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5869 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z7739,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩,⟨⟨Z926,(R Z5413 u20 20),Z926,Z926⟩,⟨(R Z1869 u104 104),Z6440,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u49 Z2682 49),Z4124⟩,⟨⟨(R u93 Z1281 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R (R (R Z6823 u4 4) u24 24) u88 88),Z2177,Z2177⟩,(R u113 Z2927 113),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1354,(R (R Z5622 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2215,(R Z6863 u4 4),Z2215,Z2215⟩,Z2997⟩,⟨⟨(R u103 Z342 103),Z5143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1504 29),Z5769,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3293⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5307 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,(R Z6026 u4 4),Z1755,Z1755⟩,(R u113 Z2552 113),Z3707⟩,⟨⟨Z1024,Z5468,Z1024,Z1024⟩,⟨Z1975,Z6536,Z1975,Z1975⟩,Z2775,Z4211⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4698 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z5667,Z1394,Z1394⟩,⟨Z2240,(R (R (R Z6980 u6 6) u24 24) u88 88),Z2240,Z2240⟩,(R Z3049 u124 124)⟩,⟨⟨(R u76 Z486 76),Z5176,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1536 93),Z5801,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R (R Z7667 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3333⟩,⟨⟨(R Z750 u7 7),(R (R (R Z5349 u20 20) u60 60) u124 124),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u103 Z1808 103),Z6184,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨(R u93 Z1082 93),Z5515,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6632,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,(R u103 Z2816 103),Z4247⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4732,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1441,(R (R Z5706 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u76 Z2286 76),(R (R (R Z7108 u7 7) u24 24) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3196⟩,⟨⟨Z510,(R Z5197 u20 20),Z510,Z510⟩,⟨(R u93 Z1590 93),Z5852,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7686 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5397 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,(R (R Z6356 u24 24) u88 88),Z1847,Z1847⟩,(R (R Z2654 u20 20) u60 60),Z3875⟩,⟨⟨Z1148,Z5552,Z1148,Z1148⟩,⟨Z2156,(R (R Z6728 u4 4) u6 6),Z2156,Z2156⟩,(R u40 Z2857 40),Z4420⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5108,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩,⟨⟨(R u76 Z593 76),(R (R Z5255 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5956 u4 4) u6 6),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z7766,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨Z933,Z5424,Z933,Z933⟩,⟨(R u109 Z1905 109),(R (R Z6456 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2720 113),Z4155⟩,⟨⟨(R u93 Z1293 93),Z5593,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R (R Z6828 u4 4) u24 24) u88 88),Z2182,Z2182⟩,(R u113 Z2939 113),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1358,(R (R Z5640 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2221,(R Z6877 u4 4),Z2221,Z2221⟩,Z3016⟩,⟨⟨(R u103 Z346 103),Z5153,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1508 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R (R Z7637 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3300⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5311 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1760,(R Z6060 u6 6),Z1760,Z1760⟩,(R u113 Z2556 113),Z3719⟩,⟨⟨Z1031,Z5489,Z1031,Z1031⟩,⟨(R u103 Z2021 103),Z6548,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2779,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4710 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1404,Z5675,Z1404,Z1404⟩,⟨Z2244,(R Z6992 u6 6),Z2244,Z2244⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z492,Z5181,Z492,Z492⟩,⟨(R u29 Z1555 29),Z5809,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7673 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3427⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5360 u20 20) u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨(R (R Z1116 u6 6) u24 24),Z5525,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z2083,Z6656,Z2083,Z2083⟩,(R u103 Z2823 103),(R Z4288 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5070 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1447 76),Z5716,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2308 45),(R (R (R Z7115 u7 7) u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3205⟩,⟨⟨(R u76 Z539 76),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1594 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z7694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5401 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1854,Z6368,Z1854,Z1854⟩,Z2667,Z3879⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z5571,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z2162,(R (R Z6747 u4 4) u7 7),Z2162,Z2162⟩,Z2871,Z4456⟩⟩,⟨⟨⟨Z290,Z5118,Z290,Z290⟩,⟨(R u93 Z1490 93),Z5745,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3264⟩,⟨⟨(R u76 Z600 76),Z5279,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5984 u4 4) u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z7785,Z2522,Z2522⟩,Z3615⟩,⟨⟨Z967,Z5437,Z967,Z967⟩,⟨Z1924,(R (R Z6474 u24 24) u88 88),Z1924,Z1924⟩,Z2748,Z4172⟩,⟨⟨Z1321,Z5604,Z1321,Z1321⟩,⟨Z2186,(R Z6837 u4 4),Z2186,Z2186⟩,Z2965,(R (R Z4543 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4663 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1369,Z5646,Z1369,Z1369⟩,⟨Z2229,(R (R (R (R Z6889 u6 6) u7 7) u24 24) u88 88),Z2229,Z2229⟩,Z3038⟩,⟨⟨(R u65 Z440 65),Z5160,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),Z5785,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R (R Z7643 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3310⟩,⟨⟨Z714,(R Z5323 u20 20),Z714,Z714⟩,⟨Z1765,(R Z6080 u6 6),Z1765,Z1765⟩,Z2575,Z3729⟩,⟨⟨(R Z1038 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6576,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2783,Z4235⟩⟩,⟨⟨⟨Z87,Z4716,Z87,Z87⟩,⟨Z1409,(R (R Z5695 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2270,(R Z7003 u6 6),Z2270,Z2270⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z498 76),Z5186,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1565 29),Z5816,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R (R Z7677 u24 24) u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3458⟩,⟨⟨(R u16 Z781 16),(R Z5375 u20 20),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u40 Z1823 40),Z6244,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u113 Z2617 113),Z3849⟩,⟨⟨Z1131,Z5537,Z1131,Z1131⟩,⟨(R u109 Z2116 109),Z6668,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2831,Z4328⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u76 Z1456 76),(R (R Z5722 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),(R Z7164 u7 7),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R u76 Z544 76),(R (R Z5219 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1639,Z5865,Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z7731,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨Z920,(R (R (R Z5409 u20 20) u60 60) u124 124),Z920,Z920⟩,⟨Z1864,Z6408,Z1864,Z1864⟩,(R Z2676 u124 124),Z3883⟩,⟨⟨(R Z1196 u88 88),(R (R Z5578 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2170,(R Z6805 u4 4),Z2170,Z2170⟩,(R (R Z2891 u88 88) u104 104),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5128,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1494 93),Z5749,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z7356,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3272⟩,⟨⟨(R u76 Z607 76),Z5283,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1726,(R Z6002 u4 4),Z1726,Z1726⟩,⟨(R u49 Z2526 49),Z7840,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨Z979,Z5441,Z979,Z979⟩,⟨Z1960,(R (R Z6488 u24 24) u88 88),Z1960,Z1960⟩,Z2762,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z1329,Z5611,Z1329,Z1329⟩,⟨Z2197,(R Z6842 u4 4),Z2197,Z2197⟩,Z2989,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1348,Z5619,Z1348,Z1348⟩,⟨Z2211,(R Z6853 u4 4),Z2211,Z2211⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z299 u72 72),Z5136,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1499 93),Z5756,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z7511 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3280⟩,⟨⟨(R u76 Z615 76),Z5303,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1749,(R Z6016 u4 4),Z1749,Z1749⟩,(R u113 Z2549 113),Z3644⟩,⟨⟨Z988,Z5460,Z988,Z988⟩,⟨(R Z1972 u104 104),Z6524,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2772,Z4200⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4684 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1386,Z5658,Z1386,Z1386⟩,⟨Z2237,(R (R (R Z6972 u6 6) u24 24) u88 88),Z2237,Z2237⟩,(R Z3046 u124 124)⟩,⟨⟨Z459,Z5172,Z459,Z459⟩,⟨(R u93 Z1533 93),Z5797,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R (R Z7653 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z721 u80 80),(R Z5343 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1797 103),(R Z6152 u7 7),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2590 49),Z3756⟩,⟨⟨(R u93 Z1070 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6592,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,Z2796,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4726 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1414,Z5701,Z1414,Z1414⟩,⟨Z2279,(R (R (R Z7056 u7 7) u24 24) u88 88),Z2279,Z2279⟩,Z3182⟩,⟨⟨Z503,(R (R Z5191 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1581 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),(R (R Z7683 u24 24) u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3489⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5386 u20 20),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1832,Z6284,Z1832,Z1832⟩,(R Z2651 u20 20),Z3868⟩,⟨⟨(R Z1145 u88 88),(R (R Z5548 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R (R (R (R Z6719 u4 4) u6 6) u24 24) u88 88),Z2150,Z2150⟩,(R u40 Z2843 40),Z4380⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5098,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1483 29),Z5736,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨Z551,Z5242,Z551,Z551⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5870 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z7748,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨Z927,(R Z5414 u20 20),Z927,Z927⟩,⟨(R Z1870 u104 104),Z6444,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u49 Z2693 49),Z4130⟩,⟨⟨(R u93 Z1286 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R (R (R Z6824 u4 4) u24 24) u88 88),Z2178,Z2178⟩,(R u113 Z2928 113),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4610 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,Z5623,Z1355,Z1355⟩,⟨Z2217,(R Z6871 u4 4),Z2217,Z2217⟩,(R Z2998 u124 124)⟩,⟨⟨Z343,(R (R Z5145 u60 60) u124 124),Z343,Z343⟩,⟨(R u29 Z1505 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R (R Z7577 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3294⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5308,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1756,(R Z6036 u6 6),Z1756,Z1756⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨Z1025,(R (R Z5470 u60 60) u124 124),Z1025,Z1025⟩,⟨(R Z1976 u104 104),Z6542,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2776,Z4215⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4699 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1395,(R (R Z5669 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2241,(R (R (R Z6981 u6 6) u24 24) u88 88),Z2241,Z2241⟩,(R Z3050 u124 124)⟩,⟨⟨(R u76 Z488 76),Z5177,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1552,(R (R Z5804 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7670 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3337⟩,⟨⟨(R Z771 u80 80),(R Z5350 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1809 103),(R (R Z6188 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨Z1091,Z5516,Z1091,Z1091⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6636,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R u103 Z2819 103),Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1442 76),Z5712,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2289 u124 124),(R (R (R Z7111 u7 7) u24 24) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3197⟩,⟨⟨Z512,(R Z5202 u20 20),Z512,Z512⟩,⟨(R u93 Z1591 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7687 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1848,Z6360,Z1848,Z1848⟩,Z2660,Z3876⟩,⟨⟨(R Z1170 u24 24),Z5554,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2157,(R (R Z6730 u4 4) u6 6),Z2157,Z2157⟩,(R Z2862 u24 24),Z4427⟩⟩,⟨⟨⟨Z244,Z5110,Z244,Z244⟩,⟨(R u93 Z1487 93),Z5742,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u76 Z594 76),Z5263,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5976 u4 4),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z7776,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩,⟨⟨Z934,Z5426,Z934,Z934⟩,⟨(R u109 Z1906 109),(R (R Z6460 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2731,Z4156⟩,⟨⟨Z1304,(R (R Z5595 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2183,(R Z6830 u4 4),Z2183,Z2183⟩,Z2942,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4659,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1359,Z5643,Z1359,Z1359⟩,⟨Z2223,(R Z6880 u4 4),Z2223,Z2223⟩,Z3018⟩,⟨⟨(R Z347 u72 72),(R (R Z5154 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1509 29),Z5781,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R (R Z7640 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3304⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5312,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,(R Z6068 u6 6),Z1761,Z1761⟩,(R u113 Z2557 113),Z3722⟩,⟨⟨Z1035,(R (R Z5491 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u103 Z2022 103),Z6561,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2780,Z4228⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4711 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,(R (R Z5677 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2263 u60 60),(R Z6994 u6 6),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z495,Z5183,Z495,Z495⟩,⟨(R u29 Z1556 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7674 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3430⟩,⟨⟨Z776,(R Z5368 u20 20),Z776,Z776⟩,⟨(R u40 Z1819 40),Z6224,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2614 113),Z3827⟩,⟨⟨(R Z1117 u24 24),Z5527,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),Z6660,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2827 103),(R Z4294 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5072,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1450,Z5718,Z1450,Z1450⟩,⟨(R u45 Z2312 45),(R (R (R Z7116 u7 7) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3206⟩,⟨⟨(R u76 Z541 76),Z5213,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1595 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z7712,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R Z905 u20 20),(R Z5403 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1858,Z6392,Z1858,Z1858⟩,Z2670,Z3880⟩,⟨⟨Z1190,(R (R Z5574 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2164,(R Z6755 u4 4),Z2164,Z2164⟩,Z2877,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨Z291,Z5120,Z291,Z291⟩,⟨(R u93 Z1491 93),Z5746,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R (R Z7340 u24 24) u88 88),Z2329,Z2329⟩,Z3266⟩,⟨⟨(R u76 Z601 76),Z5280,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5988 u4 4),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z7794,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩,⟨⟨Z970,Z5438,Z970,Z970⟩,⟨(R u40 Z1936 40),(R (R Z6476 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2749,Z4175⟩,⟨⟨Z1322,(R (R Z5605 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2187,(R Z6838 u4 4),Z2187,Z2187⟩,(R Z2970 u60 60),(R (R Z4544 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4664 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1370,(R (R Z5647 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2230,(R (R (R Z6905 u6 6) u24 24) u88 88),Z2230,Z2230⟩,Z3041⟩,⟨⟨(R u65 Z441 65),Z5161,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1529 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R (R Z7645 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z715,(R Z5325 u20 20),Z715,Z715⟩,⟨(R Z1786 u39 39),(R Z6084 u6 6),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2578 49),Z3733⟩,⟨⟨Z1039,Z5499,Z1039,Z1039⟩,⟨(R (R u103 Z2027 103) u104 104),Z6578,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2784,Z4236⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1410,Z5696,Z1410,Z1410⟩,⟨(R u76 Z2272 76),(R Z7016 u6 6),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3158⟩,⟨⟨(R u76 Z499 76),(R (R Z5187 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1566 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2454 16),(R (R Z7678 u24 24) u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3460⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5377 u20 20),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u40 Z1824 40),(R (R Z6248 u24 24) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2626,Z3855⟩,⟨⟨Z1140,(R (R Z5539 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6677,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2832 103),Z4336⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5087 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1461 u124 124),Z5723,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2316 109),(R Z7172 u7 7),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R u76 Z545 76),Z5220,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1645,(R (R Z5866 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z7734,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨Z921,(R Z5410 u20 20),Z921,Z921⟩,⟨(R Z1865 u104 104),Z6412,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2678 u124 124),Z3884⟩,⟨⟨(R Z1198 u88 88),Z5579,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2171,(R Z6817 u4 4),Z2171,Z2171⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5129,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1495 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z7364,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3273⟩,⟨⟨(R u76 Z611 76),Z5293,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1733,(R Z6004 u4 4),Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z7841,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩,⟨⟨Z983,Z5449,Z983,Z983⟩,⟨Z1967,(R (R Z6489 u24 24) u88 88),Z1967,Z1967⟩,Z2763,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z1330,Z5612,Z1330,Z1330⟩,⟨Z2198,(R Z6846 u4 4),Z2198,Z2198⟩,Z2990,(R (R Z4579 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23671 ok23671)
