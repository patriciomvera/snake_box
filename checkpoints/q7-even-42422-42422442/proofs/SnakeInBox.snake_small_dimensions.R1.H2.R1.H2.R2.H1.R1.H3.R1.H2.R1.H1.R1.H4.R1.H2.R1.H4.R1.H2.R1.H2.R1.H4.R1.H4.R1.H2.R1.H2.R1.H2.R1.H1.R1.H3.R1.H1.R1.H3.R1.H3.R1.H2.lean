import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8707908129171172032550) (lf 57349)) (node (lf 100617059360903) (lf 9297870661063897497616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 8265096203806836424750) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7969660047360073564168) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 3408225) (lf 1062968266563715152) (lf 110510650499205)) (node (lf 1071961176664260750) (lf 138548129792016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783528134) (lf 8855355999663247949896) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091621) (lf 8707836055084459556872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957263) (lf 1135014318145765392) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 138549069316126) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130522263121756172) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 747678906567671828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825377289) (lf 954868679756505152) (lf 3825377289) (lf 3825377289)) (node (lf 16980091053) (lf 1080981565829988392) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1153059504457252902) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227967) (lf 7305658340891777351716) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1062950674377605176) (lf 1335435)) (node (lf 3825541157) (lf 9297933711458680799248) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 8265060178308352278580) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 6789140484234552836104) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 8781713156148537688168) (lf 81000834017446539126980612)) (node (lf 7583834157) (lf 7527046288075924013086) (lf 7583834157) (lf 7583834157)) (node (lf 12396644407632368042000) (lf 9371900864724097204300) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 110621361578709332567834670) (lf 828739301813977100) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 918829986595848232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1130537656418992142) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 1071938082557263892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120958896734348) (lf 13423108168) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819292319) (lf 8855220876281263800364) (lf 12819292319) (lf 12819292319)) (node (lf 8657838169) (lf 138003205521476) (lf 8657838169) (lf 8657838169)) (node (lf 70927023743073) (lf 90165322743844) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 1044943972181000260) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 9371756716550672252944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 8265042165009354391606) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 7305739390291907379208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 3342711) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 7305649321597894688782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 116561319460904) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416630964) (lf 963870381587218472) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608356753915930) (lf 1130504671606538262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 8781388851895389683734) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 532497) (lf 14228414548) (lf 532497) (lf 532497)) (node (lf 140750441906360) (lf 8855337969871575646252) (lf 140750441906360) (lf 140750441906360)) (node (lf 942183) (lf 138004279394384) (lf 942183) (lf 942183)) (node (lf 1157564759124345056) (lf 1071946878650286116) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 1099005860212703300) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 7822338300747308433424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1107960283043233800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 878288798419763216) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859493557) (lf 7822338308443889827870) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 891790796914212878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963857191810515078) (lf 878307492130979886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1080973869248479272) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1130531060825522212) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 891795194960723990) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044026257412) (lf 16107724912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130534364192292972) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 7969822193439333613606) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 972878680487919672) (lf 548871)) (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 9298167915131978907694) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008067021611172) (lf 9076464691784659927048) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 109960357789828) (lf 3195235) (lf 1062977062656868432) (lf 109960357789828)) (node (lf 3154485265) (lf 783713199668396062) (lf 3154485265) (lf 3154485265)) (node (lf 130856783495310) (lf 7896161336625625464904) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104396091565) (lf 9003056017858387312648) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957261) (lf 774706001822973982) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 819749693805658152) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1130537656284774412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724904574675183108148) (lf 7969822183543728963604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 729097) (lf 13087801408) (lf 729097) (lf 729097)) (node (lf 4362592303) (lf 15033172008) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1130522266074546232) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 8707610890496253411364) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 8560262128882793775160) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 7084333429808762830864) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 116560312827956) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 7969732104954111623176) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 3244399) (lf 9003083094431732973676) (lf 95117487743115)) (node (lf 7583637521) (lf 94568603549726) (lf 7583637521) (lf 7583637521)) (node (lf 101553901350691461164236816) (lf 9298239989218691383372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192090799) (lf 9445561705045130936332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1135002771930857512) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1130504671472320532) (lf 123709622509769) (lf 123709622509769)) (node (lf 65428660084791) (lf 8781695095570539806740) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 105014031999119) (lf 954875276826345539) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 8855247897879028072492) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474265) (lf 138005084799044) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926889525313) (lf 1107975676206022692) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 1107994367903711300) (lf 11074183301)) (node (lf 7315234829) (lf 9371765723749927010320) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 8707691939896383438856) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 139654083887216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 8707601871202370748430) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 1597480) (lf 3691241495) (lf 3691241495)) (node (lf 499739) (lf 900825483422728232) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1130531059885998102) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 8781397859094644441110) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 614467) (lf 112161729380396) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 138005219033168) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 8560262117887677497380) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 972886377069412422) (lf 10134610055)) (node (lf 7449468967) (lf 9298077826646756917264) (lf 7449468967) (lf 7449468967)) (node (lf 120960038027404) (lf 117660629778496) (lf 120960038027404) (lf 120960038027404)) (node (lf 68726792478765) (lf 8707754990291166740488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671480967) (lf 864770297789153296) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 112160789856286) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 1130537656016338952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663541484) (lf 9445705821332718682126) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 188437) (lf 11678277678) (lf 188437) (lf 188437)) (node (lf 8389140541) (lf 954875276826345512) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719085) (lf 1062931982679932950) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810742502000967812) (lf 17046683715) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736542807803314182) (lf 7379562416274619760686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 891803990382641190) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1153022668267094072) (lf 1204357)) (node (lf 22542605918217) (lf 1008885487810969616) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 9372080992216517935150) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 675614716265152520) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3178857) (lf 1153049056546455632) (lf 9597722763)) (node (lf 7583686697) (lf 963857187447570462) (lf 7583686697) (lf 7583686697)) (node (lf 44535388905489) (lf 131954818023496) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 9076861008551869251592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957257) (lf 864777994370547742) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 954857684640038952) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 891794094777991188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 1144019866924638272) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 1135039055815114792) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7305739405685070168100) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 7046766601) (lf 8855220860888101011472) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147913) (lf 9298239976024551850036) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940485) (lf 3482023) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161132302352) (lf 7527055295275178770462) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 9003074034455920082956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 94560953106467) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 900818886352863272) (lf 3825655849) (lf 3825655849)) (node (lf 119311374647496) (lf 1130522263658627092) (lf 119311374647496) (lf 119311374647496)) (node (lf 13798700558169410289718) (lf 6125057705276382412822) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 122058542669966) (lf 13690830915) (lf 122058542669966) (lf 122058542669966)) (node (lf 1056833) (lf 7896071249239915102252) (lf 1056833) (lf 1056833)) (node (lf 140752589668572) (lf 1130522267014070342) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002305) (lf 8560181053094384680996) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 129749620490308) (lf 2617319431)) (node (lf 130303739125925) (lf 8855301925681393827856) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 7822338327135587500096) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542600) (lf 9445561702846107680776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 7822284265248361283614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1130481580922486792) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186193) (lf 747675608838094862) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985488019) (lf 900814488306475052) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 1080969471201902632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1130538756467507222) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 8707691947592964833302) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130534362850115672) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 9445705833427346587684) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 1107994367903793222) (lf 13355901063)) (node (lf 131403384971431) (lf 116557896908816) (lf 131403384971431) (lf 131403384971431)) (node (lf 129757137707148) (lf 9298167925027583557696) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792233005) (lf 972852292208951304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 918813493921603600) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 8855401012569777553438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1130484879725854732) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 6789077440436839301140) (lf 7986913395) (lf 7986913395))) (node (node (lf 188425) (lf 13087703092) (lf 188425) (lf 188425)) (node (lf 12953559221) (lf 13690830888) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130512369261789222) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 9076770944255903072278) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 9371810776238875213870) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1153059509825962102) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 972868784883367974) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 9002902921859335503928) (lf 1204359)) (node (lf 7046766631) (lf 7084324422609508073488) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874309) (lf 8855301945472603127860) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 9002686722688942260232) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3309929) (lf 1153051255569743952) (lf 13624270987)) (node (lf 4362444841) (lf 1144001175226744862) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192777) (lf 8265096220299510841420) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 7305649320498383061004) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724123619464) (lf 918821190502998046) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015642742935) (lf 1135001672419213352) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 137998239399950) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980628) (lf 891794095449096212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12617678988) (lf 954873077803057219) (lf 12617678988) (lf 12617678988)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 138001997414468) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 8707691955289546227748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 9003083065844430651448) (lf 2483200005)) (node (lf 11611234443) (lf 7084360451406527102992) (lf 11611234443) (lf 11611234443)) (node (lf 127556839325832) (lf 8265006136212335362102) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129453998121) (lf 7969741112153366380552) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758505101) (lf 3162487) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 9297942726354516951070) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 123159664394326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718439) (lf 8781325797102559870990) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 109962102112296) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 1080962874132037672) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1130537656821645332) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 738672807629848598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 794655) (lf 1144026463994478659) (lf 794655) (lf 794655)) (node (lf 1153027620231151800) (lf 9371810775139363586092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 1130537660177088582) (lf 876645) (lf 876645)) (node (lf 141304224686305) (lf 9445624768634053771300) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 1062968266563715140) (lf 4764852231)) (node (lf 846771849111306380) (lf 7527172381168909221904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 9298077853035035983936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1044909887320522760) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098997070630109332) (lf 74771354312712) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584161873) (lf 9445561706144642564110) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532423) (lf 11543273516) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 918844280247222312) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 137999715696676) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 891795194289618966) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1135030259721961539) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 139649520484396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 9445777891021384646692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3473755) (lf 9076843028238220197958) (lf 4899086345)) (node (lf 131403384938639) (lf 123154966773776) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 138551351017536) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091627) (lf 1098953083654373384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973577) (lf 10939924496) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 137998105083916) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 7305649324896429572116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 13087719478) (lf 5972877321) (lf 5972877321)) (node (lf 12685058221) (lf 1080980466318344232) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1130533259983028262) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 9003074039953478221846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 7084261372214724771856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503909063) (lf 109962840309806) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 8707502788712033533960) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 8560262118987189125158) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9076861025044543668262) (lf 90117)) (node (lf 819750800901554310) (lf 774698303698042896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 9371900848231422787630) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 8559955857719852957704) (lf 16443613413) (lf 16443613413))) (node (node (lf 79174032212100) (lf 3490145) (lf 1098997064119550032) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 139647641436176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122059348295822) (lf 112163608428616) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057823949) (lf 9002983960264349253640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 1143993478645571600) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1130531059214909452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 8560036929110215540756) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5972860937) (lf 1008911876090257472) (lf 5972860937) (lf 5972860937)) (node (lf 2072765) (lf 14362001448) (lf 2072765) (lf 2072765)) (node (lf 6376054815) (lf 138001057873976) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 747687703466000420) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1071957873766563896) (lf 1597579)) (node (lf 2751766537) (lf 9371720687753653223440) (lf 2751766537) (lf 2751766537)) (node (lf 57730333810761) (lf 8855355988668131672116) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 738665110243147784) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483274) (lf 3309933) (lf 9003074085033454960744) (lf 9887797121270329483274)) (node (lf 7583670289) (lf 7895981169550786134046) (lf 7583670289) (lf 7583670289)) (node (lf 12396716465226405969936) (lf 117661435084876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503521126143666995246) (lf 828739302619283468) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 82814444134824463330082835) (lf 1080950779504255006) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076626847213796245654) (lf 963865983540641832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1153059502846640142) (lf 6510288969) (lf 6510288969)) (node (lf 1135041811574325428) (lf 1098959680724140052) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7084360466799689891884) (lf 17114325175) (lf 17114325175)) (node (lf 8657838161) (lf 138004279394372) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743041) (lf 972867685371641892) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 1062958370958917700) (lf 11074084997)) (node (lf 1417261) (lf 7084369458605781860368) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 112162400469046) (lf 1679563) (lf 1679563)) (node (lf 13282160193960348811304) (lf 828737103596027912) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 8855247890182446678046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 138553498501216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 738668409583337486) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087049461892) (lf 131948911853603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12886417590) (lf 1008906378532012072) (lf 12886417590) (lf 12886417590)) (node (lf 1827037) (lf 137998776172566) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 9002749780780306956310) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 794641) (lf 14227767363) (lf 794641) (lf 794641)) (node (lf 1597507) (lf 109962706092076) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 138004547862608) (lf 942187) (lf 942187)) (node (lf 1157564759124345024) (lf 1098968476817162276) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 1108013059601662020) (lf 10134560903)) (node (lf 1062952877763625100) (lf 7896125277042280857616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 9371900858127027437632) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 891787498379329544) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 107212047712272) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1130531058946473992) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 8560181040999756775438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870386419851410) (lf 900827139535339566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056371) (lf 13422362664) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130533259848810532) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 8560181045397803286550) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413499013) (lf 1135039055815114819) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1044936275599589432) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 864770297587630096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9371954891426951331886) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 9445399573259522048008) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576454) (lf 3228003) (lf 1071984262045827152) (lf 109960827576454)) (node (lf 7583686701) (lf 819741997224230942) (lf 7583686701) (lf 7583686701)) (node (lf 1071978770662473870) (lf 116561655005256) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057627309) (lf 9076842994153359736840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957261) (lf 878296495940796446) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 864785690750451752) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1130538755796418572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101521842143284) (lf 8707691946493453205524) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 729145) (lf 1135012667535679552) (lf 729145) (lf 729145)) (node (lf 8523358271) (lf 1135030259721961512) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130531062167699512) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 8781397866791225835556) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3359035) (lf 9002983986652628320312) (lf 1089541)) (node (lf 57727112224777) (lf 7379481334988652527632) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 8265105214304626065460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 3285391) (lf 9076870070726705397868) (lf 112709673787531)) (node (lf 7583834129) (lf 9297933719155262193694) (lf 7583834129) (lf 7583834129)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 972854491232206860) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1144009971319816232) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 137998641954836) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975031351) (lf 9003074038853966594068) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 104464276177038) (lf 1008918473160097859) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 138005219033156) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889394241) (lf 1153011673150816292) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1153030364848504900) (lf 1105927)) (node (lf 59926403915789) (lf 7527136352371890192400) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 8781478916191355863048) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864341) (lf 7527091324072197799966) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 139654889193596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211025) (lf 8781388847497343172622) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838725143) (lf 138551552344104) (lf 5838725143) (lf 5838725143)) (node (lf 1007677) (lf 918839882200645672) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 1130533258909286422) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 828744799372115990) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 680003) (lf 116559775957036) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 140754333728848) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 8707836070477622345764) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1044943972181082182) (lf 11208351879)) (node (lf 7449468943) (lf 9371864802941729341456) (lf 7449468943) (lf 7449468943)) (node (lf 129756131049612) (lf 9371909865326282195008) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727060930637) (lf 8781541966586139164680) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1130538755527983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663541480) (lf 8707908115977032499214) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1543675913) (lf 11677491246) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 963882476215304232) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1153059504323035172) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 1071939182068891670) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026919682631049378) (lf 17047249022) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 91264834371622) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 891813886658396216) (lf 1335429)) (node (lf 57727112241189) (lf 1080943082922639376) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 100067638165556) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 8559964864919107715080) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3211625) (lf 1071986461069115472) (lf 11476770955)) (node (lf 4362461201) (lf 1008893184392364062) (lf 4362461201) (lf 4362461201)) (node (lf 62128917192781) (lf 9298239987019668127816) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 6051198665889813790732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 663569) (lf 878307491057238046) (lf 663569) (lf 663569)) (node (lf 135802102669479) (lf 1008900880973791272) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 1130504671069667342) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461493) (lf 81369229721620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221203) (lf 1144021520621748288) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 16912449576) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1107986671322202139) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 828752496758816804) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 8781695115361749106744) (lf 4630585349)) (node (lf 57728185999369) (lf 95667175669776) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 138550545711156) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 747672309497905160) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3195253) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835160998084624) (lf 8264925058224903012382) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 16309215443) (lf 123159530176596) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 9076861010750892507148) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704687637) (lf 94568939094056) (lf 5704687637) (lf 5704687637)) (node (lf 35737953542185) (lf 954862082686615592) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687688) (lf 1130531059751780372) (lf 123159866687688) (lf 123159866687688)) (node (lf 113039213249465437307715638) (lf 6789140491931134230550) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 999903581552427150) (lf 13691805772) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 1130531063107223622) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358904033) (lf 8707755005684329529380) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 134148203872324) (lf 4764803079)) (node (lf 103915460010125) (lf 105562780467216) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 7896125303430559924288) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957033582792) (lf 891787497708224520) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1130493675550572552) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657969261) (lf 828740402130911246) (lf 8657969261) (lf 8657969261))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 12885426216) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1153059503383511062) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 8781478923887937257494) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1130537661385048152) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8707908128071660404772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 8560262136579375169606) (lf 13356032135)) (node (lf 131403384971407) (lf 9371900831738748370960) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 131954281152576) (lf 16040681671) (lf 16040681671)) (node (lf 110016824881924623630630956) (lf 1044909887320621064) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973581) (lf 954842291477438480) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 117658348077086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1130493675819008012) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 9445408587055846572052) (lf 16577896691) (lf 16577896691))) (node (node (lf 466967) (lf 864791188510081078) (lf 466967) (lf 466967)) (node (lf 12953559213) (lf 1135019264605519912) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 137999850012710) (lf 1810645) (lf 1810645)) (node (lf 9445872513900345131196) (lf 8707908120375079010326) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 7527172397661583638574) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 630578719991365640) (lf 7315693637) (lf 7315693637)) (node (lf 3293455) (lf 1044926379995037734) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 9445624779629170049080) (lf 1335431)) (node (lf 31338833174537) (lf 7527046280379342618640) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 9076473698983914684424) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820592747806859) (lf 3342697) (lf 9445777919608686968920) (lf 909820592747806859)) (node (lf 3020234769) (lf 6420241643651337650206) (lf 3020234769) (lf 3020234769)) (node (lf 53331750363153) (lf 8855392030659290234956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 738667310071709708) (lf 1957999) (lf 1957999))) (node (node (lf 9731948684) (lf 918841536971112478) (lf 9731948684) (lf 9731948684)) (node (lf 135801968320663) (lf 819750793317302312) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1130522263255973902) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 8560181044298291658772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14765162636) (lf 954873085252239432) (lf 14765162636) (lf 14765162636)) (node (lf 12953575583) (lf 7379481350381815316524) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 16844980292) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 9002839860469435924516) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 9445831945212029468728) (lf 4630683653)) (node (lf 15772000427) (lf 7527082309176361648144) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 105565330604086) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282160193960349040712) (lf 8560036922513145774088) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 9371729702649489375262) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 6125057700878335901710) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 109964249595944) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 12080021544) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1153059503249293332) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 7969732112650693017622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4362330129) (lf 1144026468625399884) (lf 4362330129) (lf 4362330129)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1130538759688732742) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 972867685371740196) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 1098997064119550020) (lf 2617434119)) (node (lf 1062952877763674276) (lf 8855337954478412857360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 9371864829330008408128) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1062924286098440200) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 9371810767442782191646) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 137997836648456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657969233) (lf 891790796243107854) (lf 8657969233) (lf 8657969233))) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 954873077803057192) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 82468741349398) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274414894044227608610) (lf 1144037459110920259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1130537662458789992) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 9076861023945032040484) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 3490139) (lf 9003074066341757288518) (lf 4899282953)) (node (lf 855780147877691534) (lf 131951059927056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 139650862661696) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873101) (lf 1107960283043332104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 9664225296) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 9371954882630858309662) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 891789696731144204) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 738671708118220820) (lf 2007157) (lf 2007157))) (node (node (lf 172041) (lf 900827140743299136) (lf 172041) (lf 172041)) (node (lf 1548469) (lf 14227767336) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 9076861016248450646038) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 7526983229984559317008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 7822338317239982850094) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 9002983976757023670310) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 891813885987291192) (lf 286725)) (node (lf 1035927981531652258) (lf 783705503087001616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 8855446057362144362542) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 8707529810309797806088) (lf 15906676901) (lf 15906676901))) (node (node (lf 900799099506311300) (lf 3514795) (lf 1108004263508508752) (lf 900799099506311300)) (node (lf 3154485289) (lf 9372080975723843518480) (lf 3154485289) (lf 3154485289)) (node (lf 130855441318030) (lf 9298077857433082495048) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 8707908112678497615880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 1144021517400522768) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 783720896249823272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798452) (lf 828743699860488212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5973155861) (lf 12886237248) (lf 5973155861) (lf 5973155861)) (node (lf 1564735) (lf 1135024762163740712) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1130512370469748792) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 7969741127546529169444) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1098979471933440056) (lf 1335443)) (node (lf 7046766629) (lf 6641611572038928285712) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852041) (lf 112162266251316) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270329483268) (lf 3342701) (lf 9076861061328427384936) (lf 9887797121270329483268)) (node (lf 4362412049) (lf 8264916051025648255006) (lf 4362412049) (lf 4362412049)) (node (lf 12396716473473078755344) (lf 123158993305676) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13503584177088541540398) (lf 8707691942095406694412) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1008901980485435432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 1130493676355878932) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 9002983966861419020308) (lf 2023543) (lf 2023543))) (node (node (lf 2080563215) (lf 13423370312) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 106390194929471084095537232) (lf 138004547862596) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023611969) (lf 1044925280483311652) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1071965570347876420) (lf 10000375941)) (node (lf 3020201997) (lf 7527091316375616405520) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 117659958689846) (lf 1925323) (lf 1925323)) (node (lf 13282160193960214593576) (lf 7969822176946659196936) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211053) (lf 7969732108252646506510) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 131952334995496) (lf 1237015) (lf 1237015)) (node (lf 12886417588) (lf 12214255656) (lf 12886417588) (lf 12886417588)) (node (lf 1810643) (lf 137998776270870) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 9076536757075279380502) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 794689) (lf 14228676692) (lf 794689) (lf 794689)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 942115) (lf 138004682096720) (lf 942115) (lf 942115)) (node (lf 1157564759124213952) (lf 1107975676206120996) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 1099008059235991620) (lf 11208302727)) (node (lf 1433647) (lf 8855355968876922372112) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 8265105220901695832128) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930667) (lf 7969885227341442498568) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 774698305241579536) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 8265060166213724373022) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837160) (lf 1044913185855504398) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870385950048390) (lf 954870335063883822) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 1135017065582231592) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1130534359360454692) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 972859988790345750) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229502117) (lf 16912449603) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 8855256906177794457646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1130538762238869612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 8707691956389057855526) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1062950674377506872) (lf 1106053)) (node (lf 2751782949) (lf 900799095143464976) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 131953073193006) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 6789077433839769534472) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960827576452) (lf 3309923) (lf 1099005860212703312) (lf 109960827576452)) (node (lf 4362461225) (lf 864777994169024542) (lf 4362461225) (lf 4362461225)) (node (lf 53331750395977) (lf 117661166649416) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 8781713103371979554824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 139273) (lf 878297595452440606) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 900814488306286632) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1153059502712422412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 9002839851673342902292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155849) (lf 1135014321366990912) (lf 5973155849) (lf 5973155849)) (node (lf 4228309039) (lf 1144037459110920232) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1130533261190987832) (lf 15101321375) (lf 15101321375)) (node (lf 140204310388927) (lf 9076545771971115532324) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3391803) (lf 9076770962947600744504) (lf 872488965)) (node (lf 3825541129) (lf 7527055287578597376016) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906183) (lf 123157382692916) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3309935) (lf 9076897092324469669996) (lf 11610988683)) (node (lf 11215908652483279650832) (lf 9371720695450234617886) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 9002983962463372509196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 1144001175226966046) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 819754091852234792) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 1130512368053829652) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 65427854778423) (lf 9076861015148939018260) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 122056462221454) (lf 1080976068271767619) (lf 122056462221454) (lf 122056462221454)) (node (lf 532537) (lf 9297969755648862617644) (lf 532537) (lf 532537)) (node (lf 123709958095064) (lf 140754333728836) (lf 123709958095064) (lf 123709958095064)) (node (lf 70926084087873) (lf 891802891542118436) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 118753162035268) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 7822284257551779889168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 9372026953419035902006) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 9002839845076273135624) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 16844980251) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695761) (lf 9002749776382260445198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 864785690951942188) (lf 5838921751) (lf 5838921751)) (node (lf 516147) (lf 954868679756480552) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 828744800177422358) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1130531064315183192) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9002983975657512042532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 1062958370958999622) (lf 13355835527)) (node (lf 61026049777679) (lf 8265096187314162008080) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 8855446067257749012544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 9002902895471056437256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745353871) (lf 900799095143686160) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 8855392005370522796062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1153059502443986952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753663525096) (lf 9003074035555431710734) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3825393685) (lf 1144021519413788718) (lf 3825393685) (lf 3825393685)) (node (lf 8389107765) (lf 1008918473160097832) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1130504672680280102) (lf 1843421) (lf 1843421)) (node (lf 141304224653533) (lf 1098960780235767830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1026915284114751620) (lf 1144052856904466556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504384708614) (lf 8265006131814288850990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 1153059509289091182) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 1044926379994939430) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 8560181064089500958776) (lf 1597573)) (node (lf 3825541159) (lf 9664004112) (lf 3825541159) (lf 3825541159)) (node (lf 57729259986953) (lf 7527136372163099492404) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 8707538817509052563464) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3228009) (lf 1099008059235991632) (lf 13624254603)) (node (lf 7583834159) (lf 1080950779504033822) (lf 7583834159) (lf 7583834159)) (node (lf 53331750395921) (lf 138551887888456) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 6051207673089068548108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 900806791724818462) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 1080958476085461032) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 137998239301646) (lf 5973401685) (lf 5973401685)) (node (lf 139104664330421) (lf 1044916484390289428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684796045) (lf 918844286085726280) (lf 12684796045) (lf 12684796045)) (node (lf 8523341855) (lf 17046683688) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 1153059505665212472) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 7969822192339821985828) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 9003056044246666379320) (lf 2483134469)) (node (lf 3154485291) (lf 9297942718657935556624) (lf 3154485291) (lf 3154485291)) (node (lf 127557845983430) (lf 139650057355316) (lf 127557845983430) (lf 127557845983430)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3277173) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 8855220868584682405918) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 131955623329876) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 6051207674188580175886) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147925139) (lf 105564055535656) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 963869282075574312) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671304) (lf 1130533258775068692) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421719) (lf 738672806824542230) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 253969) (lf 1135019264605519939) (lf 253969) (lf 253969)) (node (lf 141300197728441) (lf 8855301941074556616748) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 1130533262130511942) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904001) (lf 8781541981979301953572) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 135247849717828) (lf 1543626759)) (node (lf 130303739076749) (lf 9298023783451228373008) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 8855355995265201438784) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033566408) (lf 74772159954952) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 8855301933377975222302) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 1130494775062216712) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584194641) (lf 8707691943194918322190) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145171) (lf 1080958476085649452) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 1135012667535654952) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 9002839852772854530070) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 131952938975276) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1153059507812696152) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8781695104366632828964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3391835) (lf 8707908146763358076998) (lf 1122313)) (node (lf 105015105872015) (lf 117657408552976) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 9298239982621621616704) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 1062924286098538504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898509) (lf 1008885487811190800) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 8855446048566051340318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1130494775330652172) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662547) (lf 6125057704176870785044) (lf 16443662547) (lf 16443662547))) (node (node (lf 729111) (lf 918834384642531382) (lf 729111) (lf 729111)) (node (lf 1581245) (lf 1144026463994478632) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 8781695096670051434518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 6641539514444890226704) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 7822320302841473335342) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 639585919246123016) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 1062940778772955174) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 972878680488017976) (lf 1597575)) (node (lf 57728185999399) (lf 8855211853688846254096) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 9371810779537410097204) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 9445408580458776805384) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3178861) (lf 9076861052532334362712) (lf 1155085)) (node (lf 7583670313) (lf 6641602572536254922782) (lf 7583670313) (lf 7583670313)) (node (lf 62127843385361) (lf 116561923440716) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 8560027917512914272268) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731948680) (lf 954849988058832926) (lf 9731948680) (lf 9731948680)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1130531059349127182) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513849524) (lf 1044916484390387732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14765490324) (lf 963880284506996808) (lf 14765490324) (lf 14765490324)) (node (lf 17114341567) (lf 7895990184446622285868) (lf 17114341567) (lf 17114341567)) (node (lf 8657838173) (lf 118753161936923) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841377) (lf 9076626836764408348708) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 108857020432452) (lf 4630814725)) (node (lf 15772016811) (lf 8855247882485865283600) (lf 15772016811) (lf 15772016811)) (node (lf 127557845983368) (lf 9371810780636921724982) (lf 127557845983368) (lf 127557845983368)) (node (lf 13282160193960349040680) (lf 8707610875103090622472) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11610988677) (lf 3277175) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 6789140487533087719438) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295408773) (lf 112155286634531) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897460) (lf 864791188308672552) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1130493676490096662) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 8560027923010472411158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6509813777) (lf 963886881576763476) (lf 6509813777) (lf 6509813777)) (node (lf 140750441922748) (lf 7822320301741961707564) (lf 140750441922748) (lf 140750441922748)) (node (lf 827427) (lf 1153059506604736582) (lf 827427) (lf 827427)) (node (lf 141304224555201) (lf 1044925280483409956) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 1153040260453302340) (lf 4764917767)) (node (lf 1062944631225090188) (lf 109960827043856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 8265096213702441074752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1071931485487398920) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 3506559) (lf 10671497359) (lf 10671497359)) (node (lf 103916265447589) (lf 7896107270340352737310) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854716052) (lf 1130512367248523272) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192107241) (lf 78070694838286) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 1135001672419401772) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 963880277192015912) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 137999715794980) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 1044917583901917206) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274378863047984037892) (lf 16107044899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 828753595465138214) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 9076861042636729712710) (lf 79791760605864921497911300)) (node (lf 1071961176664260774) (lf 9298239956233342550032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 9372081002112122585152) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 1152996279988125704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 139279) (lf 13087408144) (lf 139279) (lf 139279)) (node (lf 65424767508519) (lf 131951999451166) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130512367516958732) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 7969732111551181389844) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 466965) (lf 918839882200670272) (lf 466965) (lf 466965)) (node (lf 16980091061) (lf 1135023662652096552) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447)) (node (lf 70927023792239) (lf 6789149506826970382372) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 88859811120682653817520134) (lf 8855148803294062952464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 7896125293534955274286) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 666607516205088776) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 9076770953051996094502) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 101160439021624) (lf 90119)) (node (lf 1035923583015338118) (lf 810727101253877776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 123156980039726) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9002677715489687502856) (lf 16443547813) (lf 16443547813))) (node (node (lf 900799099506311300) (lf 3162467) (lf 1153040260453302352) (lf 900799099506311300)) (node (lf 4362461229) (lf 774706000279437342) (lf 4362461229) (lf 4362461229)) (node (lf 130856783528078) (lf 9371864833728054919240) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091597) (lf 8781695088973470040072) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 139277) (lf 89620801191966) (lf 139277) (lf 139277)) (node (lf 93696104730989123407757334) (lf 810742494416699432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1130534357749841932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781667380) (lf 828743700665794580) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 466953) (lf 12885450816) (lf 466953) (lf 466953)) (node (lf 4362592311) (lf 1080987063388209192) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 138001057972280) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1153022668267192376) (lf 1597587)) (node (lf 31338833158153) (lf 6715398548333900709904) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 9298077846437966217268) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 738665111048454152) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940491) (lf 3162479) (lf 9445795942803289505896) (lf 9731940491)) (node (lf 7583834153) (lf 8855211861385427648542) (lf 7583834153) (lf 7583834153)) (node (lf 12396716473473078722576) (lf 131955086458956) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194347) (lf 9002839847275296391180) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 11677319208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 1130494775867523092) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260727) (lf 8707908119275567382548) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 86441664369572064459407374) (lf 1135017065582231619) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490649) (lf 138004682096708) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926889525345) (lf 1071946878650187812) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1098987168514752580) (lf 11074117765)) (node (lf 7315234853) (lf 100065222246416) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 123157516910646) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 8560117987306438590472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 138554572243056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 8560027918612425900046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838659603) (lf 1335336) (lf 5838659603) (lf 5838659603)) (node (lf 499763) (lf 1135007169977434152) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130522263792844822) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 8560036930209727168534) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6510092305) (lf 1135023662652096579) (lf 6510092305) (lf 6510092305)) (node (lf 581699) (lf 8855355984270085161004) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 138005084799056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506746634698944) (lf 1153011673150914596) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 1108015258624950340) (lf 13355786375)) (node (lf 3154436111) (lf 112159850332176) (lf 3154436111) (lf 3154436111)) (node (lf 129757137707210) (lf 8855401031261475225664) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478797) (lf 8560181037701221892104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 810727102260609040) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 8855355976573503766558) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 1071934784022380558) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851398) (lf 1008901984982138926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1126004373065187498) (lf 1144024264971190312) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 1044917583902015510) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565637) (lf 16913031292) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027664485213765386246) (lf 9371765740242601426990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 1153059509154873452) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 9002839861568947552294) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1098979471933341752) (lf 1138821)) (node (lf 31338833174565) (lf 918813493921382416) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 9372026949020989390894) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 675614715459846152) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3342691) (lf 1108013059601662032) (lf 1006739467)) (node (lf 3154452497) (lf 900806791724859422) (lf 3154452497) (lf 3154452497)) (node (lf 62127843418185) (lf 123158724870216) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 9003074032256896827400) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435957257) (lf 864780749256523806) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 918828887084204072) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130493675953225742) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 9445561709443177447444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028832359645192) (lf 1144019866924613667) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8523341879) (lf 16107044904) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1130534360702631992) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106334) (lf 828752495953510436) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 9445705844422462865464) (lf 1409359877)) (node (lf 7046897705) (lf 7822203192758487072784) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125705) (lf 131953475846196) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472331) (lf 3342703) (lf 13758472331) (lf 13758472331)) (node (lf 11216124825265393434640) (lf 7084333437505344225310) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16309199059) (lf 8855401042256591503444) (lf 16309199059) (lf 16309199059)) (node (lf 17114734831) (lf 8707908114877520871436) (lf 17114734831) (lf 17114734831))) (node (node (lf 945853788350218387) (lf 1144021518340046878) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543159) (lf 864790088797028392) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687700) (lf 137998642053140) (lf 123159866687700) (lf 123159866687700)) (node (lf 13798732086116386390070) (lf 9445831925420820168724) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 122058542669974) (lf 1080976073842098252) (lf 122058542669974) (lf 122058542669974)) (node (lf 8657575993) (lf 7527136367765052981292) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942040) (lf 138001997496390) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002337) (lf 7969885242734605287460) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 127550328799300) (lf 1543577607)) (node (lf 95119232770189) (lf 8265006115321614434320) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 9076626821371245559816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196806) (lf 3441021) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93089501971846011145191444) (lf 7527136360068471586846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 1130480481410842632) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194665) (lf 9076536752677232869390) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447049751) (lf 878307491996762156) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 1008911876090232872) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130537656955863062) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 7969822184643240591382) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 1080987066810892384) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1130533263338471512) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 9076770951952484466724) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 1098987168514834502) (lf 11208417415)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 123158187999296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 9076689871766028861448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6420178585566483398790) (lf 900827137522073616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759972) (lf 116558836432926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1130481581190922252) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 9076861011850404134926) (lf 1990771) (lf 1990771))) (node (node (lf 5972877333) (lf 864790088998453300) (lf 5972877333) (lf 5972877333)) (node (lf 8389107757) (lf 1080976068271767592) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 137999849914406) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653501) (lf 9002983967960930648086) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1026919682161262724) (lf 711647908646338576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430052551) (lf 8855301942174068244526) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 1153059509691744372) (lf 7047258149) (lf 7047258149)) (node (lf 3211535) (lf 8560181054193896308774) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 8707755016679445807160) (lf 1138823)) (node (lf 2751782921) (lf 6420241635954756255760) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852101) (lf 8265006135112823734324) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 8781325793804024987656) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3260777) (lf 1108015258624950352) (lf 11476787339)) (node (lf 7583686673) (lf 10603528222) (lf 7583686673) (lf 7583686673)) (node (lf 62127843418129) (lf 139651399532616) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 738667309266403340) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724123619464) (lf 900806791725080606) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 11543085096) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 1130512367651176462) (lf 53332287348809) (lf 53332287348809)) (node (lf 134705544077493) (lf 1098959680724041748) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832279693) (lf 918844280247222339) (lf 14832279693) (lf 14832279693)) (node (lf 12953575607) (lf 1144052852273938472) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 108856349327387) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 8560118002699601379364) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 9076861034940148318264) (lf 4630618117)) (node (lf 11745468587) (lf 9371729694952907980816) (lf 11745468587) (lf 11745468587)) (node (lf 118760746303624) (lf 7527136373262611120182) (lf 118760746303624) (lf 118760746303624)) (node (lf 1908841) (lf 747672310303211528) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 3309941) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 95668115193886) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 138552693194836) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 6124994650483552600078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408787) (lf 109955994943523) (lf 14295408787) (lf 14295408787)) (node (lf 3825639465) (lf 1008905279020367912) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 1130534358286712852) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 7305649325995941199894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 532511) (lf 1135019269370642508) (lf 532511) (lf 532511)) (node (lf 106115624304824) (lf 105564659515436) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 1130534361642156102) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 9076689887159191650340) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 1044953867785797700) (lf 2617368583)) (node (lf 130304812884109) (lf 9371810759746200797200) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 972852292208853000) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 990910679573217428) (lf 1130504670667014152) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8657969257) (lf 9002839848374808018958) (lf 8657969257) (lf 8657969257))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 1144019866924613672) (lf 1548459) (lf 1548459)) (node (lf 1126021967398977738) (lf 1130504672546062372) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056427) (lf 9445561710542689075222) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 138550008840236) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1130533264412213352) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9076843009546522525732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751602697) (lf 3440987) (lf 9003056051943247773766) (lf 2751602697)) (node (lf 131404458746023) (lf 8855446040869469945872) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 9372026958916594040896) (lf 16040681615) (lf 16040681615)) (node (lf 110016824881924623227781164) (lf 1071931485487497224) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1140973577) (lf 1080943082922860560) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1130504670935449612) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 6789140490831622602772) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393673) (lf 12214362166) (lf 3825393673) (lf 3825393673)) (node (lf 16980123837) (lf 1008922871206674472) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1130531060959739942) (lf 1810637) (lf 1810637)) (node (lf 9445872513899808129212) (lf 8781713111068560949270) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88858040197222780681601030) (lf 6715326490739862650896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 8855337970971087274030) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 8559928836122088685576) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 1071947978161913894) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1044936275599687736) (lf 1204363)) (node (lf 57727112241161) (lf 94567664025616) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 109963242962996) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797105876965343236) (lf 3195245) (lf 9445831962804215513176) (lf 9887797105876965343236)) (node (lf 4362444817) (lf 7084324430306089467934) (lf 4362444817) (lf 4362444817)) (node (lf 62128917192721) (lf 9298113888429124780108) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573222) (lf 9002749775282748817420) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9731932296) (lf 963857187447791646) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925158) (lf 900815587817930792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1130533258372415502) (lf 6510288981) (lf 6510288981)) (node (lf 1103514964915290292) (lf 1062930883168305172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14765490316) (lf 1080973869248479299) (lf 14765490316) (lf 14765490316)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 118755510911044) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841345) (lf 891802890871013412) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 972886377069330500) (lf 9463472261)) (node (lf 15771984011) (lf 98965710602256) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 7896107283534492270646) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 828737102790721544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472325) (lf 3309943) (lf 13758472325) (lf 13758472325)) (node (lf 16308953267) (lf 7527082316872943042590) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 738668408778031118) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 112163272884264) (lf 14295670933) (lf 14295670933)) (node (lf 105565532897460) (lf 900819985864507432) (lf 105565532897460) (lf 105565532897460)) (node (lf 679963) (lf 1130494776001740822) (lf 679963) (lf 679963)) (node (lf 1144050111280365782) (lf 8707601875600417259542) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 6510092319) (lf 1080980466318344259) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922744) (lf 8265042159511796252716) (lf 140750441922744) (lf 140750441922744)) (node (lf 876647) (lf 138003205521488) (lf 876647) (lf 876647)) (node (lf 141303419248833) (lf 1062939679261327396) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 1062977062656868420) (lf 4765048839)) (node (lf 1062952877763674252) (lf 9298059812248247402512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 8855392024062220468288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 1098953083654275080) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 711647910458277904) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447573) (lf 109961766567966) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 137997836746760) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1044913185855406094) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 819742003734659206) (lf 1144021519279570988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 1008916274136809512) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130522264732368932) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 1062931982679834646) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88255274414891845003001860) (lf 16107044931) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9371756733043346669614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1153059508886437992) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 828753596270444582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 1044953867785797712) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 9372026932528314974224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845455) (lf 7822338331533634011208) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639725) (lf 8560262102494514708488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957263) (lf 1134986279256612880) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508503) (lf 9298239963929923944478) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 137998105182220) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 8560027921910960783380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 729109) (lf 918841539252813888) (lf 729109) (lf 729109)) (node (lf 1548461) (lf 1008923970718318632) (lf 1548461) (lf 1548461)) (node (lf 6510338079) (lf 1130538757541249062) (lf 6510338079) (lf 6510338079)) (node (lf 69826975227999) (lf 747687702660694052) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8855355985369596788782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 666607517010395144) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9445705834526858215462) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p31136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc7de8fad243647c2915d21722b948a67e2861b22b9489e0e5861f03f948963139128a437014c90b807d0fca20c442383c724223e0c90d8fc523be3ce431391292447061c7c9521f89760f7c7d0521b80a6485c03e87e310fa1f9441888af103e48447c1921b1e72487c189922182ee3e4a90fc627243b074c104521b8c4e074c894831b09fa3e4c105874304ca1dec90d8fc70f123f0432b86c50c2e1a8290dc6d3075e0ac2908c053242e484290cc07d242f00cc7d05211a42201f290ac6e11f8d484e13381faa31b0f1c3a2918d09be3f0430b83eaa4231f94418884722ed483e0c68f92a41b0f1c30d84e107d5482e1d492098b3206ba903c8990c8147968f28814a40b20c4423520389a648061738142a3ff21f440951f7908a47dc31d51fd8c521e248c691fb8bb61af28fcd1f50c8147de43e8898a3eb452444851f3862a3f128f8c1891f7547be13481faa3db176c38c51eb878a17dc25e83de8d6f459c158450b8e821adc2f245098a12152c28551e9897e0f7a8f3c53507de14ba8f2c831113618f28f1c4010c8247862f68fa0a3bf186c27383eaa3bb21f43f151db80c60222192c62f00ce0ffa191c32306b60c928ecc03f022a46728ebc5ff0ca1475602a808f001500e60e48038a3a71c6415d871ca3a305940b1801101ba02128e7c1cb04ce07ec06491cd9022472e45d87f0a39313ec1ff51c7802200340af42f78866022a179c2f706aa0bca8e2c5670b0e16b2438c07310e143ee2c485b0971b1654357878e97170e9c87d416782ce1eac3d28b9682cf2e2c3cf8b8c82c7059c00c81628e5f183c2f586f10c76224446288b90e5d470e0e8804703d1470619c8c1aa37f110c24147238ace14ac2d6471d8e46173438e4699803e02bc85f46958d32172c34a51bd8ad61ee42d848179162205a8ddc6110c8146e632c86bca36f0d4c8dac58d036146ce0718028a36304940b051af8b9246b62e586bca357153c24151a99062226a8d3c6410f9f1f3c44851a5824a050a8d1c13f05e1468604880eea33f163c2ab519d812203128cdc7530ea21f123a3c6f30e3d1d0e3a185d50e8d43268648556a31304dc8c44af5836a070c57a518b8386462a8ccc569227943fe1cc90fea32b150c8ca51978b1216b48cac5470901464e2cb81ae8b6b070c0e08c6e8b6716d42a185b2a32315b489e518f8606236c414c8c31051463631487890e81462e0da8af6a31315cc0ce50fd874a43f28c3c7410e7e0c6c282516ba2d622428c2c1b52307070456b5181918e22ca8bfc1d5047200a28aec05322b945f617e81fca2f70e641db47cf8f9e20fc1f45179803617928bbc61f07d30f1c1f45175878e017c1f548b5915622d26fbc0ff1bed45ce0e9862d0bc91f5e40987d7108a0fb28b8d0bb0fb904b609684f1097145be2c48482a2db18b40328206a2d71f3c41f83e8900b01f44029169918e1f7a8b3c895103b22ec40e51658c7e458e0fd9161a176224242ec87d10b920664628818a2bf452442b515d878e0fa403e883f118a1f728adc427081a33728acc23704f5455e6c882c71a7145560308482a2a7130c4678865918621928a8c5e50eaa1bdc2ab514f8c4219328a6c3c507b9452e1e383e4a293231441f514785fa2cfa0eec1c903b9451603180849de305ec0b881871de1450e0308067090545060d289ee8ebf1d343af47618e9a0db43b0513b8eaa44ea89fc3c50bda10641ee513d8b1216b289dc6f50aad00e616385ef0072077a89cc5ed083a190289bc237012e03ba89ac59907521e52388c7530b221cec3c9470d8e221c342f2477786de19c43b245398ea60e742c587b70f2618a41bb856b0eee19641e044618b1644d222dc45b0a72118289ac7530f6e44ce1ce8794a2631e6c662512f8aea1dda1e0c7510eea1ddc37986030bc90efe0e880430c0e0b940f7408d87820d4c1df408b811a0034045512d80c6022a3fec8c30ff944ae1d38796a253074c1888208a24f1b243068642a24b17bc0ee512389a614ba889c09704de03ba004c0090002444a890c2bf06cd447e15b831ea23b2314448511b824a05923cbc7530f2d229e46288a6916f1f5c45b5119a22a224a88bc87d1075445646388049017049c1b347d98fb2202a889c5ed0c8243841ef51118ad2443e2218468a21b1d4c105862d0c621e5a885c631041144260e9820aa20f04ac0af5105824a057a881c56d2161440609e8137005143fe11b8280a1fb165c07681b0a1f71d4c2ca86bb0f2943e60e98633041543de1ba83bca1eb12b426d50f3906e43c645d87eaa1df0ddc1de48a191762282876c7510eed43ae463883490e318cc104486b91ae21aa437c88510e11f6e3ed886ea1d315dc873c375033d439641d887d101142ce2bb90b2a1bf15e486f50e3801200042f683dd0c82438641a88c71125437e1c1819ea1bb196434850db9046230c46750d9846e09f286bc6230c9519562e487408ca7194c2e48654a1ab18a43a050d391aa2322868c373076d433e05f819ea19b07540eb8366a19708dc12f50c9825a06ba863c3cf07a2155a862c4ab09d5430e15b90c1846e0de41b350bf833e066c1bd8142a17b200c85dc8c51019221e3e788870b8d42e609280289197233446547ff91ae1ffa46ac8d711a942de1b883b6a16b171c44888c5110d42ce06190b186fe067a857c4450901) (ReplayFast.packedGroup 6 0xb7e16f80c8a43f081c90cc0df011520ae7c980c9080220ac79c8f930192100491092471c4d20ae7d084091c4e1f8e91e91da85bf10247d0420b91ae20ac1a8417988020222064cfbd041603240368ec300ce389c0388f3900e63e0c0258179085a072c312821701f2099c90c87e310fa204c90981f70c3a186417c8fc51f8213e43a187450d5e173432540c984163ef47d6921f244601947c1806100c63ce402592491d8603f479c81a504ce187c0e584330ca605a477d80c903fe0be4180834106863f1416f86230ca217343a0869f873a1ed41de40c9878e203c40a8811118e20c445d8835108e1fc41f580c909be000c34f8530a447082c71392231f063eb430f925100d23b0c025821701f2484c40688c50fba4862909c1cb042e484a928c3dd1c4d493e2c485aaa4831bcc39f45c38bfe170c7d052239c4e01bc1ee521fa43e018c920521fa446389a34fc69f243d47ce2db83e887cf0f1c1f347eb80820212105c7eb01e2082c7138083007e041c74d47eb8416389c7de87eb23e5492e0e98870903f136464547eb8c4a10c48eb86530ca23f0c7d086bf0bce17f41e28fbf011200ac020803f1df63a6c260845507be20ec41b887d1176228c3f582490cea028432b808f103d491e044804102da3bea920cf39247305cc7c944dd8082020a26cc4d90a8a13728f9cfad0416389c7de9239248e3ce49128f83248210cc7dd8fa123e6020c020920582fe3bea8f9c61f00be0f1c040817f1df604948f983eb1082231c41a92051d3600dc8f58fc305ce0d140a192458ae6439a902c05f022a3b0c1339205068649140af5241a48e3ce404480411df649040bf8fbaa48348947c18653011200fc74d80411f4200ac30f805f078e492c1f58841108a231c43e87e910264904926c2f906820d0c1b88198a483187c02f81cb244e07fc13482851f824904052524b89be14cc29885670335491e9238433249305d47dd5247811201040b48efaa3e7137c27091f302c949160b292438b2648fe1cd81b0a40b187c0e582f9062a07fc7e28815240a483291ccf93247248fa920c4550dba3efa91fc089247b010491dc17d1df548e6219923383163eea918c0cd245b472c421522b8ae6066a914c5510a9a140a90dc36104f525e641a88c700be25e290bc03f011148560fd82b1103320644065211a42a3f02105c10d04151a7e269869f1f41483e16f8344a3ff0b7c8f8c2d706cd472622184868e8f072c3a3518d8cae19d28bed1932341222631283cd085a47223b8c4b50a0d1cce18583668ddf47fc42245c389823f0a156c61707d1082e7de820b055a45f415685e70c4e19441168f9322523ce47d085f31f7e170c7d6842d02f11a7e2fb8fc28b7b014c90642ad8b7a16dc39988890ee216e42db85e70dde1ccc34f8fbb0c4a0ab490748b38ed21f0a3b8c5b70e6616f43b888899f06014445947718e6618940e987710b7216dc2f386ef0e6648c434fc625079a10b41ff864b09f213ec35f86dd0dc63f1479c8fc11f8e013c90c877d0fc6463434f47339f5a16dc91546ef9f7e17cc7d0420b9f7a1bbc10546a1918e22242e345c3a3e23f1430d8053078e17f432686bf0dba1b8c7e08fc70efa08b410b8f931f0644a40e98209040e3ce417c826523be139c422887d115a22fc35085c30e6547c6311822d042e3e4c7c18313243922de45b883a9173231445c518d90fa22b2377c22d1f261bbc8bec2171f052e360bd8efa92f321048bb46ef8c4e44a41eec1711e7105e60bc8fba84173ef48f8820b0c4a0f747e286ef1f260ab47c181cb00a21874459d2190fc621f4409923903f5207e7e0847d1d850ab67e285fd1aba074c104864d061a1b7437182ac8f23072c02887478c3a45f21eec3dd1f761e447c1805124321f7c4638835031a3e4c3a38fa08f2318940e986ef0ee33e4c382c31304111bbe1ee92308a170f1401983de87bb18941e6842d07fe13e47e285fd1aba192c36e86e3171a3f047e3877d192d082e1058f8324223eb2105cfbd0c4e074c8f885fd1aba082c7c982090c9a0c4c18686dd0dc63f14156c7911f823f1c3be8b94841748c47de862703a647c47d68053078e17f490b807d0fbe1f943f188c7106221f441a88b3108e207c4bc82f90416099490d8fa107be0f7425d84492452099417c8d5d0a163f0c37787450e82463427a83a71f8e1e541d78659055a090c34946ef8bb61bbc349868f04861d64156832b0e09142e379850b0e8a1c641e883cf09ea1dc42ab521b8d7e1b8c15883af1f8d25e67d68053242e01f43ef88c7106a0f1c91492170c4e074c2fe8d5d2436082c4bc8fa107be12ec2858fc309823bec0bb92331e71142e379922d0e8a1d0428584f5074e1e5290dc31b243548de8f6868ea46713f488d522d8de61da438c51f19f7a3efc8f8922d1f7648dc7c1805124663e4c90c87df118e20d491e923aa47348e41348fc0a47b3e841e2803307be0f748f584bf0e8e12ec22a8fc31df63f1474d82e7060201148d28f388e8f0f143a3523b80a2072c3f1887d102607f40fb861924723f023a3c03307be47ac25f87471f860b9c77d523988fa099c7615237a45a3eec31292331f2644a40bc8f38a46b037c08e5233a45a48c60c68fbaa2d345a441a522f806647aa3a3c03307be47ac25d8fc30bfe1d1a916c42d16c5486e0bb8f38a3e3)) (q (ReplayFast.packedGroup 6 0x3e4c31983cd00c60ffc27d92328fc71fb441941fd87ba07f42178fbb07de48141ee826300c601048d8911b07421fc21efc42f246507f67c180c90fc63e4c10c80c90c26072c1e683dd04c6018c0fe8fbb24e213ec1ff882b23a218ac17c887b1f8107f6064861303fa11f47e08fa1083a44e493488931df6231c41a83df0002458a0fec0c90c260f7413180631d86015c0fe8fa105f2107489c926911263bec4638041220a20d404281a307be03c400191ce8fc70f743f18262915f034401441fda4e2032445781fc9183107493448af883a3e8243dc2690d9247940fc482b87ba098c03183cd07fe18ac7e080c90c263b0c02b82190d92479441548718ae6050a1efc263024a0f7402080c90bda0f141ef47f18b2e0f7413180630106171606e81b083fb184c0e5926703f9098e79c85c52471097612e835704c51f462a384868b8b0f743f8806503a63ce406492771f8a183c43d8fbb115e08241e6863310e210bc10382f924b6022404583ff04ca486477d802b007e03c426f8ec302423e8474d808f078a03343f787f5118e20c43e888c123aa171439848af87ba21ec7dd87f100ca074c79c805d00aa3eb47618633085e487a43dc1751e711fc679c8f8310f63b0c064805b0fe23e842f684010c26072c10c826724ce07ea1efc3df23d612ec9008fc290f7016c10487f11f42032420085ed0c2611f48b28fc0905f1b0431d48158a820d44417887a8fe3016c10480c90c26072c10c87f11d8611f47e086c904d207ec40a8831113622bc35185b90c791fc6064821907ba016c10480670c26072c92b82670fe207ea8a0c0fd228149ce35986eaa3d300ec8f4516584324592935c0df0235483e21783cd09f20c928b5c543223b151c241480d8c22203488e91ba841303247d68fc724e208240648fad0c220f1c10c916aa1870e7c861420981923eb41048fc7880e3e82417c885105d08267c182091df649cc935884510fa22641ee80c91f5a18446ae92710c7649e47e3920f24ea1b247e0527580ca074c8b6862d04e209dc93a520f876a483a939cf9301923eb430883c724e249ca93dc2c5028508267c180c91f5a1844924926b108a21f444c8f83019249c431d83dd00ca074c06486c91f8218b4104831102d23ce293cc6d7019149ae1ee92771f8a01940e980c91f5a18441e383eb23be137c79c83110412080c316926b1f8149de0328704907f20c440a414f845e053a406c1cb078e203441f81fd07d60be426f8164a4eb08241848366a4e708bc8b55271a3c203228b1c2190396449c1349162a2cb072c13486c922c949be8b0863ea4db1964857526b84ca0f740b181650346004404180f101b63b0c15688432396033a3e7c6110f9d49a601d913921c247a23a3c21d0e8e499e8b08640a217074c18d910aa4cb08bc5b15263a3ea18fa930c3130685497e22184808d3315dc34c470583a61c1292ac88110c7233443151e9878a17b48f4524d89c23232454c3c71151491e1e283dea3df17ac32051e3839607f28b5d16b2375389e30883e887bb389c0c483dca353074c8d44b8d81ca00a2454c4e307d520ae319862b1f063f043ebc1cb23dd0f7671380c907ba10847d043dd9c4e2e344548fbb1c4e1f5c27d83dc8faf20ac7c988a91c4e032411881711e7201c4092816505f20c4418a8f831f8a072c309805103fa2054418889b16c6032411887d6a3530c44438512b812a155a7dfc5ed0c1a1b2431f4fbd820601f255cc5eb237522a67d68e27019218dc21c80c9111310541188b628e0b18c4382482b830e389a3c7cfc11f8a032431b8d5d1f8e1bac3c7877d19911f9687091ba8faf032430791e28f1b1f948d4863e8ee746a43f245c38d7644aa0a7c6cf0c7d032606484010ee6389c0a780671f7a496c77d8fa1078a18942e1925501111dce0a780c91f7a3e8420f8fbb02e23ce43a2c07111111ac6266855689eb11ec2ab42df879a01c428083fe829f20ac0258fad078e3ef416f8e2700c601940308f391f063b0c0e5861f029e18843118fc11f8a09b427383010fad053e16f8e27248e3ef40648fad1f4210147dd82f701e2100432885fd1f7e475c7e185cd0ca620ac0308ec300ca3e0c0318f3900963574133814f1f821b847e3875b11520be41a0834306e21dcc27a83011f8913d617c87450e8213d43c686b10366052455c48a984ce03c430f81cb03fe1fc640888bb0fe248f20a7c2670c3e072c1e3924d115222bc45d8831108620443fa83ed03fe053c0675247a48e3e4a926c6570d8a1a8a923c82b05be389c031924685bf0b7c7d6489f918e227a3ebc7d703fd12262218556890b12142a68488907717dc260870890573eb441d882a8fdb23143f65211917622a241dc3c7019210047de925f0ca6496c04486bf1df600fc7d08e9b0b86182c31386210c463e0c7e08fc5039609a402f924d03fe203c40a88c71062227c45786771f7e1b8c7e386a58efa1a9233bc2490be611548c645c3819210047de86530d7e19448eb85e70bfa3f0c7df824908aa170c41d887d114619d433b86570eb6484292fc2df1c4d497640c82aea42b072c90a482b90563eb292dc0410111170e7d085e70b8600ec1f05259a36248ea92bc0f101e6021492ac03f1d35494e3d992518b1616c2924c17d1f25491e0b98f38a47b06940675223875a0ac2910c595218d) (ReplayFast.packedGroup 6 0x69456e8917028e002c04781691d25226e5ae814b151d027e79e8f351d2a023c227809e90bf2d740a68b3e8feb1fd444d4811834a3a5a352c26703f509b613680c9240a4a1c934426d84da0c960328089007e046c045426d84da499c064832508064a447bf861f00b2022c07881a504ce033c8e5884310220fb40a681fe864b217c1929267011603c41368f371f02099c252c1a500aa194c35f85330b36032425280cf0fe622b47cf844d1f6617f436e86e3253a3eec7da8fb90d4a3eda74ec6b309093a5e8e280ce864b09b474e80c884db499c0648067064a230c90f83ff0c164a3c02a8089011600fc07892011d2e023c7d3826d1f52033418091cb24253ea67eb84191f513e9e7ea84191f4d442e133910aa53b188c3284fbb8c16194242fcfbb0191129606784a50fea217a94dc37503394a661cd81aaa19f3cec798859f219d47d630886d907d247d4321511da23a3cc27d0d2591f41447602b8f371e7a086488e5297874206aa94ac2b9025d4a4e2c486e10b61021e0328086a483188c9204fc583a618b490e8029057a04ba63fcfc51f2e08647be4915898231fa04fc09f230d002e065891500154a4679b84031e69002e8e5800aa51f3cf420c8f34a51b15342d6525790b620da04fd0f3013d3eee7dd80671186495c7d184191f91191644886438c8a16dc321528b8b1a06b2944c59f1f5d4a1e03388c2a50b188424252838b3206ca940cd5b0aad49fe0d28f3ca4fb165c0d65279834a3cc2938c44f229947ce8f9914ca4d33b042018ebea4cf018c8ed8011119944be8978f90a4b33ec410c8f80a42720440ff5177a1c248928b0d16124493a768bb92129d2f3a7420c8e96a4af108c20b8fa4a49348942f6803b112643ac9234fa19f623b047c08fa10c26489c85d8891244a3e7a91dc5890a6548e62238486a467475443d522780ae099c30981fa90bb129c42e8898a44b17b431f521f8c560ffa909cfb108323e7a902cec708323afa900cf8708323dfa8f4c0590b3e478630886d923bf0fa48ead15f094d473602b826703f6473406751d18db21b2c7ea51cf8dde3a6a8e2d1cd03ed461e227913ea2ef10342018fa4a2db016488e5107a20e21ea8b2c5eb0c893eb630886d91f59458e36c86d51fa544d609288cca267152c2a88482a25f08bc7d85125814e00a288ec87b0c3e099c88351138f7e0232886c56d0335442e06691cd03f5441e423883f03f543e63708652a19f21ec421885b094e3f1e35f86529f8b08bc10a8f869f8744f42c487d09f8318b41034fbb9f763ebc2018fa29f77105c2058f9e9f5b0fa4421885b094e166c2994fa18db23ec27c9c56721f53e0e2c491be9e730be40b148d78b2e0ea40d848cd82c205941d088c78b2e06c2462c63307fd230e31283fe917b44f42c4911c917718c48c343e580de0f92458c06923a122ae3099164829f17a40a7488f8c26458a3a3c6130e8d22360e9910c8cef1b1433b488b80a2484a442c3c723bd220e0e491248eef1d343bb45398a72118243ec577219d1d9e3a6876683b707240ed41e1839207820efc1c903bd0f661e283d887b70f141ed43e1878a0f820d3c191034d07fe0e581fe83ef072c0fb43eb878e0faa0fdc1cb03f507e60e581f88f0f1d3c3c347838e9e1e0a3b1c74d0ec50fb61e383ec8ecb1d343b247858e9e1e1243cc41d23d121a6442888290ab22144344831910a21523fac8310fe91f5643e87d4908b21f442247f390fa1fca429c8b110a5212e458884a9047230c41147d3919a1f4a1a8c8cd06a1048e4668122909f233442747f791ae1fda43bc8ab1179216e45d885a8fd3231c3f447cd918a1f322e3c88f0b8d21d644685c690e7222c2e3454190ee1502416c8790a811fde43985408fa721d42a04351905a0d42091c7f70245002e3e9800a8f9b1f3400547d58faa002a77dc5db0d210ab602c82ac9d8714948e24e9b80be489a192c3cd064916f620985bc9abb074c8b6412d87a204b243dc05f22ed20ae3a8912e807308a401c4795873243423c9c75322651e3e03591128df31d5437c424183aa09023bcc7530f251dd63a98794840f074c103420583a608120f8c1d103e107be0e881ee83d707440f541ed83a207b2101c1d3040519863ab86608e231d443ba43ff879a0ffa161c1d7058512e61e884b883d307440f445c38ea21de227bc06f22150f7e2ca85c285bf18bc16f43dd80de4892131c3a30e2108263a9913483fb01cc87c40c99aba03241ee826300c607f47d6820900b2017c7618f8303a60f7c27b822f1f260c4410180db04ea09bc883887b06cd13de41581fd1f5a082402f8f8307ba098c03183df2216016476180c90c6e44b4041800f008200fc21a84f71d3609e47e086c9045e1e3c7c9831106860ed40cc4e9b83a6080c0ad80ee90f70d041b88342906b00a42eb820687cb074c0b180db04050f7e1ef840103fa3eb4064882b09be47841f2482b87ba07f47d6820900be3e0c02c8ec304c6018c41a80dd236220ac0b1483583fa3eb4104805f1f060f74131806301060044020816510573bec18892488fe3143c21a43df87be137c0fe8fad019249c47e383e58c220f1c8fc83e487bf098c0fe8fad0412017c7c183dd00c6016476191d106223e4c1ef80dd24b10f7e1ee826300c61fac91d41fd87ba098c0fe91a91f260f7c1ee82632352))) (q (q (ReplayFast.packedGroup 6 0x81c06783ad090a12847e885b3011a1b6c3598c6c8943189c1038271243a0e7c1328d5f00b21b8474a8fcf0c360fa442191cb10b6211c25384a11e761b5422483171f960d9c2fe86590ede1a3a067c0cb00ca095c313820704ca356c00584331f2a138c02c84011d32210c8e580ce9d3301641f4861b1f9e3a5627b81731e75229e01f808284af138c02c80c90196019400584011d2a35847cb88a71d92020c08d8ef50c5a081c90e839f04e23a6427b83171fae0d9c30d83e91086216c25384a10d7e458c36d844904ae3f643b786949deb3f548e891d505593b26020817d1dfd229e2718059019601940058401114e0fa4305861b243a3f5c18d8e98914f016406580651086472c453862d040e0994067c1b9019d3a5627180590192002c200861107d245244488e950bda3aee36c863a9d2b032420080591f1e08bc74a4e9982e63cf274ad1f51f49356e06584e307c6002c28784351d2a356c1ee927700ca0324313820704ca0164200859f02ea3d1490688432396216c0678f41094d3a5607f80c89ab7032c032800b09c60f8c28784350c4e081c132840102ea356c27b818b1e65356e6ad818b1f39356e02c920d1086062c0bf91cb1d752a3e36c80c8914f0f8c24247f58ba61a3a2dcc6d90c85138e00585b91f46138c3fa8d5b01921b642f680cb00ca100445392771f6e183c31d889321d6051c74c84850c5a49d490e83111e6e05a40ca8ef8914f356c36c863702020194200912f1f22190c1d68893112a43ac40e814705620acc74c826504d6090c7da862d221205cc0be8f371df20c6418b819506ce1974049c09304811fd606480cb001618cc21786d90bda04040328401114e3e548d492771e76081c7e782650c1e211c3fa863a914f1b640808065080208bc1d68643112a20741588265040d16e606585b9114e3ec476483dd1f51229e065800b0862229c8d48e94914f062c7cb45b98016032c06481010db22a3c03284011d9249dc7db860f0192143c94484a71f52215c42d8311114e225490e82030c7618b413285b90d463ed2764c18b1f212a3e06486d90202032c032800b080218cc10382650b3e129c42c885710b643ac3f688950c8608bc54785ed10f218ec3078ebb235249dc0ba8f449d773bdc42391351e652a3e7c7884723523cd2423c0552479138e2718fb108663eba271c42f08623f221f3c147089e433a065c0c90226032c75d80c90016138c76283e71d8210042198ec70db23afc30f8219151e4892322c39b0779138e064800b0802032c75d83e71d82138c2cf923289c71b6436a86cb1d8e3b248e28eca87cf100421784311d8a3b1c75f861304321b64912889510b6044c56e40cb8c8a0164064800b080203fc4238f391f0e10cc7c28f7f0b3e3e2c253885910ae43ac3f6914907d20f9c90685b71f1a138c79880631f0a016488581a30196000c92384bf226a3bd2885c16323620c541ed4f8b81921b543658f89238a3e2a79cc0590802184436c83e91082210c87591cb10b6129c2cd859f1f0a3dfc2f6852f0976491c001803b01963bd40d18efd24f1211e06480ff0c8a016400584010c3e21ec4218847239620fc885843304ce033c79c9161034a3cea8b0c05910f6211c41f861f04ce210c8e58f39019e216c56e8f418daa1b2c7a081a5238a3cfa7a0c1a51e81442e00584010c8a032443d8847107e210c8e5861f01fe0164133916d019e3ce410c927e9e733ce40674fbb8be6023c01b8249014243cc8a64b818a322e027c0c2670202015c0478037089e03343f787ed21d61fa442b914d0142128c2db829d221519160058401019203fc3228f811f76167c21880671f0e3dfc36c84a710b243ac43c8ef5226a05d479846458016191421984311f5e3ea4005864500c610c42198faf02fe45828c3c4d50285458689a8ef88c8b002c06486450802461c2179160918f0e6c46346458016100406491f90c8a086474a46458c8a3a528fcc00b0802018c9009135043247e279cc1a31e7207fa900c0c90c8a44d48fcc17f1dfd471631085fd0dba19328b0d25922c1461e7e482190c8945863228fb0a23b113489f50cfa4ae128a7ddcf81085e3e127d1cfa3085e3e7a7dcc5fd0c993ece2498a7a9f5b15a42d54fa982ea3cda7d3c357033d3e862f486cd0c753bf603191b09d2f0c2c0b24e9582ea3cf2749d2270db2458256ec59f094d191691386d921761912564c3e90d8e498a547c891122f452443d489b8c220fa42f691f890bf16640d847e38bda19021edc3db1dfa062c77b43db82fa05fc7ca4325819a1f8c1ed400b864a002a252c08904db00fc08d4147806e461a005c4a500164a1c7608ebb24ce3ad4136887b1086216c04580f1019205d40a38ec4894b002c9439267094a3cc40ba8f85090a45ac32992930a65129625280c924ce09b4005808b01e2226c43d88432396016442f48ad8bee491a42fc1a510bd226e43d884310b6022c07890cf028f194c29986bf028d129600592871f02099c933808b01e23cdc0ba84a51f5d027e0a6814b1591002e136926700163ad475d8ec70432027a005c0c924ce09b4005911d00aa022c0788fa1034a05d444d8f871f5a3e1244dc05510f6210c8e5885f84ce033a0a3c59b094d002e13692670192019c045808901e200ac01f80410015027e42f92971135002e93e809f00aa) (ReplayFast.packedGroup 6 0x20a186c5ed007a077c88a8f3111263b14321425380ca0ca485682531fb60bcc11085f90619136688c8642864b00f42038f7f03bd0c360b7804124b6020c217843320fa4294174c611080246ec84b906711221f948a48eb3022a3bbc02c83e884a7379477f90a5045e019412982e92439094e0b7832902ea41f48568de51dfe42942f5822f00ca094c10382e98c5a42ac36486e7171d094e15b822f00860ca4132839f0642476c20080832376425c07888950db2207491141758086019421786332496476c10382b7073e0c820b7cde5213a05d47ed80430c9e019c79e90a520ce425c36c83252006492c1298633040e0adc1cf90c303da181c85684bd02de40dc1178b7b171e136437382e909c505be327909d02ea3f6c129832520060b8c8d4816e84a70c948018f3d214a193c84b86d920ce207c03381751fb6010c79980f11bca07a40f782430b92081c132830d0dce13847778843045e40dc93a8253104e3aca421c2af22ce190a192c64f1f5e3cf4852881f1d763a62186c64f1f5e419c84e81751fb6010c0f78607215a12f479e90a50b9207a484b86d91e66207c03380f11bca0fbc421822f043240dc80191a92496081c6368f7b06120c3413282371dde01541b38253064a3aca7d7c64f00ce05d47ed8f958086022279ec64f02ea3f6c30084310c4a1942764c0bb08d5207e327806702ea3f6c0bcc04302f1193e40f909d20fa193c85284111e6603c408a8eef23d2425a40fc81f02ea3f6c0218eb31d9207bc1bc8f3c9d93427483e864f214a10443088ec902ea3f6c021860720ce42b401b91eb1066452406591db1ef53cf640f90cb04be427483e864f214a10443088ec902ea3f6c0218fab200608647ca893b1dde01848bf90970db23cf43214fab80ca02227cac21904ce2c7a327d07d213a3e5484b8de502ea3f6c77f90030c023b2483e8f3301e242742cf92330d7e1b2c327862121553bfe02180651dfd3e8e30081ec903f3b2483e81751fb6010c84e81e903da18043039067215a101425e8fa305c6207a7d1d0a524ca40da764d07d1e6601fc0ba8fdb008642746f284351dfe180480181ef1f46419c20081751fb642741df82e3215a3cb42fb803b1d913cf6448914901963dec0928f3c9f534454449863e9eff445444991ba9d8f12b48cf41759d8e05d27a0c54b0b593b1e8338f33213a3d147a08ec71d6604547778f7f1f47062c81b4f9d807a17ec7c682c71f1720f43ec81de9eff419c84e9097082e018c7bf900323520f7421a80889eff3a4c8b690a520fa10c40444ec79e8a00f42fd824503ba202488b8ec7229a113c84b4f41a13a010479ec17f1e593cce84e81751e8241f47bf8f8b1fb63cf40158041007e419c7968eb3080a12fc1228f329f2b102c84b4f918bf6419a7c6c4bf248d3e2e0218f3c9eff3d147ed80431de93d16112820d0442429480183dd206d3d0684e8f3d0056010c020803f20ce3f6c7968eb3097e0914045840108623ccc11290a49e7b3bd40ba4f3b80ae099c30992149e73094c0f44ebb880201842189067214a425c10c8eba9e6f00fc0424f3580860972799c5fb03ba43949234f318db2425a0b7c16f1ef53bfe31386011df3487410381ef218607b20bacf7b02ea42720b7c16f1e593bde1b983b706ba097a56ec8471ef503fe07f8adc9deb018c0414ecf808607a2765c58f0a053b2625f8979248d3b1e84e8417212d3b1620c909696830ca419182fb16813b0601e85ef0c7e224c8759115229a0774224824323b13af623e90aa9d77184c75e8ebb1d7f04540414ebd807e3aee75986d907b53a6684b906704323a4c7774e95807a491c0ef84bb24f53a4e3098e92904f00dc047844f028e43cc05044718c26087c0fd4303904e0c0a235c46b0a8e11c26adc61f00be09a48834c6d8c66037c10348af94ea29e42888a7091531a2c37347e58bda1f940a346b184f218b488444f7824a22bc8d844e184f23f02268c02902a203ba1edd177028d033e26886b08017002c08980c881970174454400b819e138475a800b02ea3b12005c0c90016032c06783db1d82138475a805d080210cc7638ebf0c2217b427b8ebd24ee3b3c442914911223aea35bd275090913de06784e102e63ad2270c0cf07b63b0406580650016100406484f71d9e186c2708ec508663b1c75f85ed18da18b4103921d04ca0c4436c8ebd045e0eb435b863a98db0f6c24244e18802138476383dd1ab5138627b8ecf09c2167c30d806518da18b490e83111ab7062c75e4c6d9d961b1c8ea914a87b7032c067800b085e3b141ed81751d690f6e03291a9226a0f6a192c08f006e113c1924b81806e113c44bc4a310b2215c875914923e50ab602c82ad04d648c243bc631040d217631d873110ee225a421c64317022172271c27106cd08f611e85e4894343843214257912618ea067c0c901fe032c06792771ab6138c02c80650016100412b84330c4e0f747e782071e76099442142578196033c93b84e300b20324032800b0802095c250862d1aba4874132831123c23f5c79e8843908e48b444244a180b23bd48e8861123bd095e00580cf09c6016406483e3019610042d182571fb23eac30885ed0db247dc1f442578b3612146ae86bb0d661f043e48751076a49d2067c0c901fe356c27180c907c6032c032800b0802095c21986271f2a)) (q (ReplayFast.packedGroup 6 0x37948528f39206e0f747984e958bf63a527e5c06f22513ede024860705d607ba798c2f71ef537966f281211d223bbc026823101f2419c019807d23ba226479886429f6b17bc271478d8c22105401885ef0f193b1612083668cbb197412045cb8bb6172c38f464f8bde18343648fa909c513ce09282e3028509be279864f1d6642ac13790a50c1a05bc84b86c707b6419a3c6c78d00f937960908add1d2113ce0908e9104de2b7485244ef89e613bc2ab464f84de42940908e910c9e2b7621390968c9f09bc8528ec51fb617bc855860d02de193c56e91dd240d193e327907d02423a4402780511ef6400c0c391a9206d2b766f2816f02423a4456e807c9d8b3b1479ecf2d024205ec7484ec5808e07446f2864f20fa0f34855826f214a18340b781211d223cf4777809100da00a40928f7b009e2b7403e91dd1132425c3638ec495bb2b7484b4f3d9bca0484748804d215609bc852860d02de1b2407c807d23ba2264762d22520cd37960908fcb1d212b76090810f1d212b2612783668c9f425c0908e9100a642ac13790a502de193c3e647d782de04448ae47cd8c1a2b22137c1211d220434137907d0f9a419c855826f20fa185c0908e9102de00cc8ae426f82423a44137804f00a23dec762900284df09bc0c18f2c84df425c0908e910fae3f2c13747d782423a4420d906684df42ac56e90970d9601b41e6816f02423a4403e87dd0fc242ec40e885b04ea400c0e987d71d660244022826f005204947bd47d78946113c833426f828a42ac0b7827520062b74036862504de081a27ac47509e909d630c87d684df42ac56e90970d9605bc6f2826505620eac1d6903704de09d479e426f832a0114048806d079a43340148127026a0d9c1378327067d2b7685581211d223bbc13580f91f6a40dc7ea90bb0fda3edc80183dd15b93f567da90371faa048474880f9009a05bc3ee807d20ce1f3483e81211d22107c84e8745104d3f560908e91005600c40178fdb1e5a3f463008fcf85c607ba7dac1211d223ed47e5c03320cd3ede30c888a9f230b247c84fb5a15605bc13581211d2203e40268fb50fc2207491186cb212d3ed60908e9100fa06340bb909d1ef61d1475d4faf8bf645327c8c5f903bd3e062fd92709eff0adc1904f45824a06ba79ed0030c3207ea79cc121030e3a420bac07d22e207ea0b7c16f02e9203e300865082df203c85281211d22085c1168223200640dc7ed83dd009205bc7bd4f338c4a3bfe216865083070484748816b03063dec3a2909c9d8b048474883dd0e8a40dc0c6909c9d7b189c3284ebb8d6e41f274cd0670836425a413c1711ef5203e09082311d211f9e31982068f9b048474886b7881e425a0bac1211d2205d41118fda85ef04840b88e9082eb048474882f7206e05d410b900285ef04841168e9082eb04847488231214a18041ee81ef1ef60b8c0b7c16b1e5904866f2816f02ea40dc090803f05ee1f342178433214a089410c8fdb2006019404181150d6e0b7479c47cd85ee048401f808900ce01940309003041a08647ed90a50c024a1432842f782de048417b907d00ce00fc1f6c42f01110bde090803f02de0bdc308861f214a400c2198faa85ef048401f816f07da429421982f701e2045404491db1dde01947bd81a5239a400a1f6c64f07da019403090031dde489c85d88910fcd0fb6090803f0112193c200909720ce1f341f6880f11211f9e84b87cd8db2103431f4121a12e3acc08588271ef6419c1e28037089e3a6475d8eef011e0154090806700ca41f480184031f0104864138f7b1d66496c0448f2d008604847ed81c9048a1f343f380a09d77209c7bd806124b605a47964e9982de1004217843320fa429402e86d9112d209e759816f20ce209c2008433212e4294085844f028e1b6486748279d66419c8ed80431fb609747a28245212e113c2358b0e90234534870863e901f245c80143ed88321b641ed8eb3007e4894448914900ca0fa402c8ebf1ddd0c8e0308253822a02120bac16f02ea400c10a8253214a0c8c30f861920fa42ac3a2847d1ef63bbc02d82fb212e099c080881086470c8c1f644e3806a09140ee432386463e447ed432384a642940ba9003042a0ca40b7881f1ef60c8c17d8b4487db138c12990a502ea400c10a816f0e8a41f402f83ed1dde1a94407911520ce207c7ed8827007a3cb40ef8041024a0b14164814309a642b2413c03b058e077a40fc4330086476a1f6c253214a05bc3a2907d086605d48018215103e017c03180850056010c01f8fdb1d6609140ee88032176452474d82f907d9207e833816f08660454759846b212e113c2018c8287db22c426f83ec85d3016c17d91e284a705d4801821502de184c129907d085e3cc4327863d112242ec91382e91dde016c23e8f7b215613ec13481f905f222c2327c5ed20cd0ba6309922703f63bbc1348ebc84a7419c0ba900300be184c10a85ed080e469a0bac16f00ca094c852822f02ea1004217907d212e419c3f285ed1d660ba4453454190ca1502271c1731ef505d612990a5045e05d4032925b1e5a2cec16582c7215a3f6c021830d8c0e07ba129c17500ca05bc6f284331dfe189c92d8fdb23ae3cb411090ad059a2cea0bac16f04a605d485284330c4e475a0bac16f20ce0b140328329045e17b41868fdb008605d483e808905d2) (q (ReplayFast.packedGroup 6 0x3e403e52ff80a222aa974c04725fd22de2fe92e88e1322d4384483b916e20ea97fc60504aa07b297ec5fd1e654bee2fd803d100b20140ee52dfa5be077297cc0c709054bde2f4821f0c7d4bd631d90e1028d4bce54187a514a51f9e03987e6a5e31c1428351e1881a4782976cfb51037206c157525d84d2497413a47df807a17ec97687dea5df12f44e252eda1ca4532975c3cd0901001e2278006a5d31b8c32647e98086020a050c2c9160d001e201803709462e0442c80070fd20282973c6cb09454b9612c8694a5c34b849718a1905162942971c287052a2872970ca1714620a84514515d8c2e457296fd0bd03f54b761dc83af13114b6e2ed8696a5b308c4321478d80a61e32156c05f1155023e04780f305593ed61128fb487d7014c1f552d78cb245ca320c60f0c814b5628684e71399321e3be8c86a5a7174c34b52d1809e01f2596c2fd16594b3e04780f301414b2e12492caa59b433c8a652cb88aa2f22964d16900f93eee22a8fbaa58f228c88b914c9037445440d52c5903a4b0e1d682b2a583189c103481984d2186402882af103207ea95fc4f9064120d60e988349f5308947d48882a57b089444192bba22a224c31e52b98a3a297233dc67b0d06179295bc60309a94ad61f780ed1d394ace2b980990122155c1ac819ea563437c0229264a55f054c0ac8028a55b142428684ad0a694aae256852709ad4aa61e78466a54f1a0433c85e4a54b1c3c38985e4a5470e842c9815b035d4a862bd857d18d51c7e2ea85c90e3d4a7e1d0815703554a4e05f81a0a52315442a68506a51f0e6c1d487c8a513413c739840920d54a1e201841b1c81215642a81b715bd4a1606c83fb090949fe2778482a4f70e0c388485590aa313a8f4c57923d149962bc92648507176c390427f85060d7413f47778aba41f43bb52798d0e119a93ad13b097149c63cc90faa4d302e486f52678ad6162c3d785b0a4cb0e0c0ce51778ad645da931c0b9033532162b58c84a4b318c41025251813a066291ec37721d948ce1bb87bd077948c60358202a45b492c24252239ee606947755171a2e2233a8fcc3950b0a1e12759c39d0f620eea64bc4470135297e30281ec90ab2b7c7598a5f06ea06d40dc8c8f14ba2f0c2b688150a7e48140ce88551906325c1ca858523f232541b785650f361d9446488d50f0a0a2c34d8bf901be121408e806724b532163de90ec90ab15b41ba866d0cde21543de8c84a3f717548fd52138aca1d92903c201068148162b691f4a40315ac8fcc7bd21f5297e56f8a5f213a32428fac7b724a1297e0dc8c8e90ab198c336866f21da297c05c8c848a7715b487d445d88ba14ec2d2482581be0a0229fc0b921d1131e1688821104a082c42a853f098d47ce33885650ecd47a61c190eca3c715943bb51df8886119a8e8c701225d472e35980df090d469e38e903aa2ef1ee487d517190ca131a8b1c44722c5459e342867d0bc9400e06f827a8ec70db438087629d67400c56f44eb9d6613aa883c381220d02ce0599166874f08dc06f86bb074e0a028b6c69d0f09459e0548028a2c7034c04d446d8a9a11b28b0c5b30b5a162c3e1512f86da3f5c3b151078ad6441a894c62d0409419e1bf9066a23323543c2510b896204ba883c7b9212d43ce30281ee9f230dcc7c850db873a0dcc3d883bca1730dcc79e50b7895a1412856c0b721bd42ae05b8198a14b01ac014509d8ada3f6a84bc68921d941f646988690b49400e0dc837f2006323c833c56d1d2140de173871ca00706d452e4fdb8f7e43ea75dc3a51d753f6689d871e9faf436c1684fd185ea0d8412d4f91873a1edc1de4f7b827e06723c3ceb30f0d3cf61cc83bc9e730e641404f2d8ada4a6a777c72b0f053aee06d91b49d6721bc46e4e999062234a748c0b7033d379612c8add84761a3a456c397067642da445c4d30e39209e02481e883d718040f548158ada439a406c56d033d1f7e2fd84e28fbb010c0f6443188624a1a3ebd06d085a4202358c03d1f2243948f544e180d242e2137c61f03f505be2558814824301ac358402f805e09bc23e907d212e05bc7ed826f005e060c801861f15ba048474880310fad05be017826f02423a440b7847d1d7505be137802f02de11f483e416f82de3cf217bc4c1115905be0b790a500923f4474c416f82423a440b78187206d05be0908e9102de0b8c0bd8f2c82df0bdc7bd8f3d09c20484748826f005e060c801805102de012409281ef0bce2032270c1211d2200bc0348826830701ac270402f82423a446f29003005e060c108888b00923f6a2dbc6130c81060e6f2900302423a44777804d15ba419c019818300fa1f7485d86a51d322b740908e911dde01348338033030601f43ef911521d600bc6f290030b6e184c8a690a508923cc47ed81dd0486138c75980451d2a007c08e80c49d333ce481b4add82423a64748488b805e379480181211d22084410d821f1fb640dc7e890a48d6f011c0f6402f805e3cb20c1cfd71ddd00be0c190a51bca400c0908e91043e00bc777804d01f2489c40991dd15ba01f20c1c1211d2200bc6f290031dde01344458fdb0422060c83e861f01f21a9440991dd0d6e01f27ebc12101ee3a42445c60104de18840908e91005e37948018eef009a085c07c818320fa187c44586511fab204c20091dd00f93cc60248fd09bcb) (ReplayFast.packedGroup 6 0x437432c9400a81b165c866857710fa110c864937ea8170e041b354098c0a1a3a00dc021003603ba3b0c8cf0ec10cae637832b188d1f462a187d0896f12dc37c512f8e02158c099912ea80f1f0485c540586da484aa01c6ff0d4150062e486bc871f05341c753ff857a0c829fec37307790cae1958c2ca7030e8c9c053fb8c4a17928c7c5750d0e477a379c6f30e3e1d0232ec2730cb90e3e1c7872b231e3bba9fac60527e94fe602393f78c0207ba9fac04303dd4fce2ff871a8e17004400c8082861b011c1864707808e011417643bb86fa4f3c1dd45bb8e1616ec3835391a7e24e4406253f1802e0034062471586fa1c542b885c2a7df191c1f88438a7db10047d74e9988b63a648f142f38c0217fc17953c381da4f0a916d22d04fd4fae3018690a7d307540e9827ca7cf111476353d785da4f5c0f653e582ae054401453418eaa4d029f1c045008e0bca9f0c62d24394cce9998c6ea7bf151c2239346a79f4f3c93d465d812e19729c5d3df198508262bc91e92716196410452938aee0dec94953df998a1e7c63753dd8de6195438c537f8b2e431c9bf53539ef60dec2bb887d0d324d4c98f53db83a2075c17753d98b021cac77785150956053427546b7a7ae1adc17653d785da181c178532f856e4cba3bac39d0ee92bee317874087230e441c98afa8dcb180c2ff86e4a7ab38c470f82291c754f4e2a9854909ad1dd63da8774a7a3166486353cf85ce49929e6c57924ca0b9c2e153c9914222529afd35f27922d3a16dc36105b6096a9c5c751262208242cc862926ed4cee99d8b4f051e2fb2128c37905aa09420f1c37903c64e2a9e5c39b07754f261988c46a78f18b435e53c5815a026a9e1c6b304fd4f061168231042e3f8a9dfd1b324f94ef61f88484a777110c9d053b99f964d240d553b7880e398a128c25106cd4ed62cb93b3835e01a40d853b186f204ec05e8198a75f020c453804103314eb646493ab91aa3bba9d4ccd7045e338a9d3c71905dd4e96031815ea74744dc8d0825ea7430fbc9cfc58f09014e7638c82f4a6f7163c9bd539b8c461d029ccc00f01dd4e5e0fa83311c614e560318164a72720a41825391802205929c7c28104f618b4032921ca71b0b8c12c46ad8d0a1ab29c5c0bd04b1431628a90c4a713323c2908cb2a70f15942288764a70b030c2355259a4b207f4101806f0a114e0e0a6872b06094cce9998cc290bf16641d4885ea7031cec3cb537fa36606c29bec7a319814dee9a88504a6f30fbc21b5377a18e0f023bac6af0ee920ae343882aa6eb0fbc24253738b2e1acc07691c8a6e3075c9aa536f88aa401a236c54308d946ce07491b28eeb16543ba4b8d81d62e32860c2b921814d5e0739356a6db13f4297529382764a4a9b5d0cd0bc94da68d0800d23394d9e378883aa6cb01bc10353638a2a32ca9b0c135027600a29afc32f188d468e1bd91a2a6bb1304924535ba55e06ba42fc88d00d6217a9acc42f09054d5e070802885770aec37c483b90760bda4e8c2ef05e201240f649cf939e27442f25355857200a29a9c13500514d462a88480a69f09f49a48280a68f06749a3819e847b433411e8366a69b011c7d1534b80d61c129a4c06b24394d1e02280c4a68b0dec9a1c19f033a01148ce534185760d9a11dc367219a08ec2f252eb879e4baa99bc379266d4cfe0418438a67b007c0b2533b854a0a4c5925339812e090299bc25b266b0b541b353338f523302998c59907521e5a991c57326454cbe1d08366a65b0bc4177813b14bd3dee1bd8f7aa42719ac909532b83da010c21e53298d4e1aac2f2531f86f60672989c58f090d1ab61bc81e5046e096a354c6a90d5a179297bc4030f9d2e062018b80860f101c18342e98c3e0ba23e6c40d0f99478608091e0a5c7184c97b43258bf60c923f2c40d0fc93cee10c8f3a87b710641ed4e9388323a4a44dc40711351a660078698a2db0e4c8b64fbb8af64c4a417c60d105d3e362f586409f030a4c97140f381e63eea327c2250c9d1e36115878c98db01cc6364035806a3e0274bc03b1f191a960958e968327015c35241238326048a917c585263d3bbe1c78eee9f5b16247d64faf807a3eba137c05f04dd1d8e2b187629d670ddc7595227883e48ba17bc03b05ed47ce1b791f29d230dfc7484f7b8ae63dea442c219244d017602e8884a64f0e6c8da531d8b2e4c720f8c60503e132161bb8c84a4f715e493d48c580e62312992c19f25620312991c19d033e02448805321827a068298fc3950f053bbe2c08eeea63b0e9407681b289ff18bc27f83fea63734042ab529782b64a5a877c7bb21dd4c662c693178f7e16c298ac5970b894c4e28890c4a62316641d48778a61f1abc104530d83622152852c27d05020244852482d905a121a941c577033d20b68d0806d09010fae1d4928283e3011c12a81f0869b180c96b43078c2217b48dd8033112622448759149248e14541f54305860e0d34182434b86960d24416447180a211c274ad0eb222a3a52417c5e9105d4c2e2b784431d8d1bbe031911a85d3032c37782e8a613052c0a68acca46f180c91b5307858a1c723e6c05f0f9949be26082cd166507ee93781faa60b12f464553038bda107445550e58bf643927c5c5fb007a3e2a872c03d21c93e2e17b82cd1f154c0601e85fb03b945e600e9178a1cb453487281dc81f3))))) (q (q (q (ReplayFast.packedGroup 6 0x4d849b89446915f4ae49cf88aea42b4d442864ffda8ba4b32507ca0f289e2832416c82d045a08bc73f482d9c8a08c481446878f8a0dc490a46358c6a166c11d85350f6a0dec99b84430aee4a4c0cf86e725d21a1c3e288ad076e0e6c1cc882d2462163c1098c8d1ff94cde1bd9215264b15e486f8091264948563e283b706b61754373932d23db180c8f686968bab40b432889d10baa1c62816c5ff0c020bba5cdc21704623fe2471c28f05362e6a31ac6350b1e512c1b888e30902110c9ef48e38c6a163c975944b06760ecc11d806d28da0fe4925809111c627042cf945b25724d8498f8577233a011c064810d041a38da471d24b0b3614d447186e725d251740e18a1491c7492c328860128d11e3e30c92148c6b512c19d87b50e8608ec64683b30f760dc42cd8535205a46540cf931f01220b9c17182d7268e110c240854b0a9e165c15d90cd06ce1e3c94986e70c6a517433d81c311c54a4e3718466a05b0f3423a847b00da230c1ff946d0dce17642e492d301221194974936125264dc49ce4fe186fa4f327a7c72b18d11f5e7a7902d06023f8216dc397073207f211dc23b27764cdc3eb91950b3610dc297858f27424bac2aa8447263e04d416d8713a8ce0bae2cd918a85b70de4074839b22fe4d5211dd3bb0fae10e42cd87b50f8a1a248cd864706f246542e182db0e1e1c4c2cd8437263e0bac297825b0b1e0d7411d42db86f20b6a11dd2eb04754eee99b87d7232a166c1bd94710876067c8ce93bb0a5d51c61bd93370fae46542cd86471f46067c8ce844309024e842cb852f1962511445693491c524b3299bc7d7266d51ae009801506fa4f0695285c2a66f465409d931ea5b70bf45a252cd838627be0dc89ee9be7044c6f94e31a7824b3410c822f1c614b369e08e3b042a391a8e9c6e308793bde2e692da9d5711342f992cc8faf166c8f387d685e30dec9b882f105de07449b047d7887a1f5c1bd83ef00da11ec23a84010f6a166c3718cb123a61eec75593371dee1e541db8091073603ba99bc8ad249601b41d9947121b245f488d931f0a924cdc12794699c523ff650a8f65822604347384e299eca38e41068e289ecb088c10b8f8494c729ac5228a63145a1cac0fa8ffc9d5711d4a3788ad19620dec03683cd1f4646740cc813502ca51c49d391b328d203247558e71209a3d946f9824528d551c61d9946ca8df15dc233546d86f601b41e68199033e0b5c2a48367219a025c9b051d386f61f1493a8579026a4c7a3ebc59b23ce10f409d801106f60fbc036847b08ea0f8c20087b50b361b8c65892750f7622b40cc816523a6011c1d981af28d21f5c0648e71209a3d94123810d28d7013c11192faa8d3044ca33c1b913fd49d63e294650af249d42e154658f8a466c2bc8556a8c729742468a66894b047403384a4816b02d401454618ba2177c34b47dd8c0a1f72969c5c925a5323628c85231919517e27e853284770de411d539d85ea44ec9ce536fa6de40824e0c9a10a3a27029ead06920fe10547384fd186f23f4299ac0dd28ad3df609484f4951b2a2454642dd88aa2eea119c2dd2669089e3f4843c8427089c1198f7d042608ac9ea4233844e08cc10e93d49efb388410f8f7c844f517ca30820f044e4f52a30cfe30422391aa2fcf971f0e086c7154a0f89361234507545da8ba517c109822b1c71517e714821f1f0951767e48e7f04223fe2a2dc52316c55166306863ea8970714a1d543fa89631a2a1ec3ff0baa12e2645c51f0a46322a50cd43f14311ed6a1e87b528af0714a26c1b915ad510e1bd9355a19a4d541b353e380ce047295cc8af07de2c2e95c8a70915f166c4574a19a7c62864a268b0aa7c72e6458e829b1451474e38393e323a6180c2ff86e6a87f510ca1f54558baa172438c545387f632c29d3c1d103ae4e9aa28c51f15dd4a0e05c9282a74f178c2e893a6951b2a345578285153d176e1bd85db26724d025cdc5231735246e48d890b23c624aaa27c49516b1513614282891415512e2888c60a89302dc08f5447834200a42a2812ea88b46140dc81c513f14e760f6939c951351145448287150d511614682991535282619c832f141132c628c851f196150fea1f8a1705322812a21c29f05260a945825441a3c6287a99ec51918d1005e00b933ca87b0714a1e543f850e0a34501543d8f6a2e1ca1d4a19851e0a1450c543b8386294aa1ac37b02ca4e4409a8198a1e715cc7484c0587424c525c3c0dd11ad29de1ba942114ee43cc53c4a7794ee0dd479e943494ef0dd4a108a771e7a30145c390f3816e066487b835d04b22f4612f804921e52e1e5c3828517a150e61a0808ca86f15c43868710a35b453c31091aca86b301c1458bd2a86745b486992128b8b165c1cd85c4a863508453c542fa386209c0cc542d86ce0c2413d53778af24ddaa13c6070e35006e00d94270bc94e660309399010950ae303872084130ea43a98383219a08226f9c10d020e37caa14c70b2729509e8bc802301dd5086a1085b4a84b180c390542386e61912a10d4132315507e1b883bca6b7164c9ad541d86b61ada199c33318dd4c862b9837f017a4c82a0dc39b232550661098e729faf056c98e47679fae1d9aa0bc5731d8d50569f88f36a2a318bc8a84351846a0dac1a8541386ea19123b3c36d0ecd5046007801f0285503e1c18644a1bb) (ReplayFast.packedGroup 6 0x30423587b50b3604e40a08475079a1f148cd91e706fa1da43b684f51d8e4f6c257853327de4a9a0a0c1390182006c23580d301b21ed42cd86e30f8a0df43b4932d032e465421c85330b1e12b497584db02824dc209cc0c10dc6006c23580d301b2166c1b887bb027211d423d91e706e20edc15c835f019d0ae61b8811f283a0eda09cca0f087204e415c85328273238c8ca8139087214cc2c784ad261642bca30869700521c5c0a084da8183006c23580dd0f6a166c37382f30f8a030438a91950a6a14bc53186470c92163c38792eb215e17940dc81c5121d0bce1b8801b0dce11ac06980d90b3614741e6847b085a1d148f38533115204e42e882f3028200a228ec7bb06e2006c373846b01a6036406e87b50b36465428b83b7115a0d6c81689d10d6e448c26991050b1e4e9c9ef82508a2f047c00d4479845e08b41108e2a88d7047400d4445888a2674288899a888b145c28e89bc847f163c3128623242903063e2871523cd006e00d86e10182166c7bd8197a3ce283a00dc0c10036166c2428f7b23cd03be46284848183065c077823f115a22bc06086e10d56081471892cc818303bc11f80c1115e22b40cb92cd1ef638c4416925919610306060837901de08fc1db835b00360aec8168625088a194216ac54f0aaa121a077c01b01de3dec0cb82bb05aa2b24170ce3910a90b5621d82bb8dc21212077c0c105aa065c3da859b0f8a0aec37080ee85ab0de434493cc85773dec19d83b324960b541708ffc81df3dec060801b088a0f341bc81970dc6189415d87d1234202b4128807328a603ba222c3cd06f20fcc3e8819f263e02b49b091d323410b6e2c78504857709740f28650847701c41ff42278c661792060cf7b032e089c56482bb0dc203040cb89ee844f0aec35386ab0d661b8436f8197087611e4239823b115a07f411342bb8576006c0cb82e109090aee0608197057627ba16cd31307fd0aee00d87d1090a03040cb944506e20edc16d931f033e01149668fa31c5103067bd81970036030437086b305b245ac21d8b0b067644a415d42d981821acc370819705b20cec89492cd17360b8695c81bd28a10b6658580c08477166c3da83ef04750b5e11582111fe5030600d8485032e006c06086e30fa208fc19d922d2496089c15dd2cd263e0b8c235945c844f0fbc1f98227252508fe0cb9444818303040cb801b0fa2511419d924b047e163c64680ee847f0dc43e88487263e0b5c15d40c1847e0b9c0608543263d030611f82d905ce0b84373801b0f6a166c243854705761f1406081a08577111c222855507660cec1b3922d048108fe373864900364ef41f783cd0f6a166c7e8854b0a8615342a7846714c61f141b883b3067643343a182bb0bca4d1c11f86609fa30fcc1e687b50b36121c2a38555088e298c3e28371076643341284e39a73a395c9cf8e7e97372e6c73f82191c71298e1be85c29457111c241423b8f8a0df47f8802524e9065e00d8597247e512a060d1c9090e121422284470c4a51ac062401b9ef628ac06086a70d561acc37086df0f6a512c3dd837908fa006c0c183b7073638c421c945b14c5006e9c2837908fe11f423b859b07660cec16a812104b609741b2823b231e3f440cb8557087214d4304801b09664a4e6588ffca3e308341118e368477166c17393dd263e10e42a285350a0632c4a2e823b1eca4f5450651a183a24eea475c1c3038a23aa8c7d3b106f20b5412d825d1fa20d940ea8135032e4dfa7f8cff10f8944de2bc85c2a1ab166c3e24a2b9456030423b86b30dc21b7c86a8371115a0edc090839b1c6251bc9b48df3142943563da859b0f8a0df48c793249fe351942bc83d1278128ae7bd8a2b0182197423b86b30dbe3fc41b883b328de4da49a281990a9247c27f8c0c116171b7c3da859b1fc21f12515c0e901c6030432e847f08fa11dc37086df0f6a512c1b883b3067606bc9a090d528de166c9a394350a8a140c507c4390a69238e2a78555090122be1b8917a8573163c975413980220ae409c93d69153194494e8625255903067bd80c08c6b1084826446b91c6148c50f8285145508ee2cf945d141d03969d4822d0462362a060c63506f208eca2588af018203940758b0a818322a434584430b2e038c074839b035e4bac2409447018211aa585c8a90d16110c9d1929300da4652564d451037a2c2a16ac37905aa0b8c98f81990a922b22457c23b289e0394034806d115e143c9bd8c8c915f513c072806d232a08ec035806901d618d4a2587b501de22bc3718a638b3614d44f7cf65105a27ba457c37901de0edc1ad88ad0b361b9c81685350ca2188c42a85091eca27bc531848d1fe103be2cd85351eca27bc71482e3263d039631a944b115a0de407780e5073243649f4924b269246542eb8251a6c20672077c635226e512c45683790476166c9d191a101de1b8c9188df304b202644578a151c620ecc128853517363382a27c635289622b41bc823b01da038c074839b076e48c4a2781c31615513e2cd8535289e1b8c7b28a1528ba2e6c6708250a89f1b9c2cb81af25d60de49d89447232a120498f8555219a4d82a23c8c30c4a4abc2e886508f1f09a43c74ff19fe2085c73853df87a217842eb87410a194e769ce9057081241ca9ddc1d504b54e7e2038e64a73b1054210903ea6a3181434b533786f6)) (q (ReplayFast.packedGroup 6 0x47dc02e4fcf912620ba2e3c6070b8d2d5e5ab8b4f0f3a2d524eec0491f9d1ff63fe818e8f23224c4ee86a08437086c3c845c78eaa1d447db85c6a59b4c5442a52c784d22c7a2e3d3d30e3105e60bc85c7258e103c2048d9aa58f337c2018cda8b8f05e42e38cdd1b32106c6d752c58aaa152423492e908cd456e8ad8cdf082a36ba0bcc17900c2153c2e3855509054b066d98da308063702797c2fb075a2cf25cdc36506b207a40f7860504bd171e20085c725822e6a2e3c5c7257e368c2e38f2e8e131bc4384525d8cae1b0433a4b9b8b8e336a41fc6c90432015c92e45c79736106421084012582337a0ffc1cb0de20c042e3883f03fd2e6e95f8b9b19c61004960c0671f294afe0e886011fa12d063aa87530c5e2d0295cd24b257e2312956d2c511294a4e87082f6a4ff1b3431f889321d64964695816b1a8549d66c58d831b2234a4366935ca30f0f342a48553024a00a48c3854f06be13ec8d880e303614966019911c844f1d5c3aa83cd044d489e6c6802f1bc6190c44990eb244e05dc6e78d7f1a9548566c18da31b32183c6d581771a86140418d51e789aa4c128f2c667000a1a828e9c44925cd35fe27e8d3e8e9343848c7431b8eaa1d4c318831b0e9134fe3aa87530c621cfa279c04909e512862108033094235d48948d7d239235fc7c68893113243ac8ee918f05ee12ec693804905c6050c6b9812502224b4469f51c98eaa1d4c8e444a1879a10843ab85550a9e15240e891d31afe454430286071af235f436784a1244d47864498642a3a710842f680330eaa1d4430786411182224c69390eb05c6463c8f584bb285635f257dc7550ea62bea8e7ccdf084633828e4c62f238f13e439f518f8bda108428551758842366a8b8cdc51b5e459623e8d18a2531d543a891288ee718fc3b98660a2530b94a1351278c5636ca86acb9b1b4542f6362925ca14b356c6ec4ffd8eaa1d4c39f874109be0be48e786489fe313f439f4fd18eae1d541e693fa8f9f105402987ce9e5f109c6cd4e93879a454271cc7550ea21c62082d1e50f2100b6016810500f9323622a914c9737106c6e04b4189f21d2258cc2fd06023502585c35906be1d443a983b70f852b263aa8753273529662698718941f283c20e84231b35283e6d084191b7d27be4f7840d083236624f7cdaf080e366a4e8c6070e3127066b9805f1b5d266e2d6919a916310bc27d88b08be317c425e844d07b11f8e3f18d6d1b06184c4cd92248fc70f343ab875503a227042f2860b0c561f8c8938da69383181430389bd0c2635e46be86cf22c926f60a791ef1bc5267630886131ae1266e36c8d86910b35d44428d1a921f36cc6d1840919c517ae2f685eb1b5122a630f820d032642f498044f786ee13da0fdc21900be07ea44bc24703b920d602b821904ce07ea416c82d14fa19c4532482d8cde19b4534482b8bda101c8dd478f86ea06623b6c403089a17cc1f48001229907ee30981fa8e2f15a487d4711835e2152186c58d073606ba174c2e50619083e10782e88e0f018c92d46b7858e0b24797468780c20212330c051042e01f2324c61f22e9176e22a8037258e19da2eac5510a8e135224dc49b14b61234532449b8936125464044998932127c52c454b80ca081a28ec66f1631145e1cd935a89ef1ef4388438f856a0e3a16cc3770f7620aa0d3c7630e0245c2035c06b258105061ca81a682730b6424240c182820dec06087b50b361f1409c86e3279904e60a0859b0f6a1f141bd80c102721b7c9e641398282166c3da87c52336006c06086e70d121da409c851689a31e949be44cf80b2478225bc2191d2511ee1ba93ca85830b0425b4445a7d242921d9c58f24fd0c3e201889685c305145a042b980d213da0cbc06909a104e605880a70dce19e42bc837b0b360d0c97482b7180a0bd408e8f7b026a037c06c9339106a47fc0cb843d061e215415c825102722704a2e42b9887a0f441e682db088a38e20a0c0c100360eac3dd85c50a7e22b41d9811d02821b8423e84391ef6166c29a88550a4638e20a0c11f28923dec05380b1023a036417080df0bb648c41bd80f10d7e166c373934d02820ae432484370e324de41e68cb106fa43346e88d7519c238a4028878e85730ae42e8846b8bb2194215cc2b90a864654975862523ae0df215cc37b263e094415c84658b9e19420a0c52f23ce14d42c7814111c642bc32492eb26d50b86974946123da0b841bec37b26c24dc417a423f844a08347f941418b1e4bac2e98625047e090447191c726a9048606e811c8183006ca2480c10dc2006c08e80dd28ae22b40908e3102810d6e1c9890c847713ec11d41398372241a060c01b0f6a166c060813908ca0f3408e80d901a611d423d835b06fa15e47bd92b124ca519412882f1057204d437a84b90ba21da49bc86510dcd119609c801b266a121221dc1c50372244a1adc1390f6a4352170c5cf0bba1a5a15cc5d70bb24d8209cc01b06e21eec23580d901a604e415c83cd08ea11ec08f83b706b60d7c38393d7265a180c170846509ea44ec267871885c351849b042b982721b8c00d85c50f7603043da859b08760ae422184810b1e323417042f39cae106473f42b99ef61a1a09cc01b02720f3423580d301b21eec1b882b9027e4e9c9b0414183722a5a09cc0c1086e1b9c3dd8371076e0d6c7bd85d48183) (ReplayFast.packedGroup 6 0x19960c184828b8f00240038da30bd218440bc8d9b0d9a18fc44892c50eae1d543a887530b8e36ac9a486311ade25248b94631a29242ec1e381cb1d361924394872b110e2e5c3338b748b8f001c0048da30bd2366c3ab875503a225242f286310c5235bc3e68da6801305e40e8860100120f8c3ab87551276179431088e2801318040038d9b0eae1d540e886d50011027e37088e2801332345c74007a58a001c3a4809f0c02001c2f98009007604c4962817903a2171c71c84bb27a6491c89488331b0e45240c08cdf008610cc8ed929d1a8a01746e445c782621d5c3aa85490ea2154c26d8dc716c613045b88b7d128219ac2f2864716f1027e0038009007604c496281790a921d442a985c70c0e136c3328611013e371c2608b7d16d219ac924409fa23a438404f46659b82376c22684c116d1171e00385f3001200ec96283c702f21d5c3aa87510ea607442e387e51b8211345b9893f127a2dd48a68b6f0cca179441986c30c1642ec6ec888722e618a46bb8ddd0e4e3a6a3f2c5c7000e4b143f2844d0d9a2dba3f2c611000e00240bc87550ea21b3c3f245c7800e17cc004803b02f21d543a886bf1056184431f9249112612ec26090eb223a171a415c6bf000e17cc004803b258a0f8c0bc875503a237042268b59127e453421c8837008622840f68243231a4ca46ec400780124b140bc87570eaa1d440e880071b86181434786bf055a370430887e5a49212ec26085c78e32371a156c7570eaa32345b14007800e171c15647dd9b9e4ba498d42ad801204c400393d307c605e41568637086a2d6c25f84c11ba50ab60048131000e4f4c96283e302f220ac49b84c116b6250421b84351136356a003c009258a05e400382ad0fca20ac49b85f709822d6c4a0889b1bae356c3ee489b8eae1d543a881d125d2181468185e50c8e1a3a415c44f16d213046f19349238a376a3f2c009000e0ab40bc87e510564a4c49b42ad8eaa1d444e84007801204c496281790a92154c26d82ad0a9e15541f1848103a2153c3aa85550eae05e41f18607113644a4241818306be1d4c1b1800717062e54392872b063e2d1244dc5270a4a24ec5ac8b5f0bca124c5b086ab0901001e30381790eae1d4444d92e90d1e1a5c35f82431296342c085800692971d543a992411a7e1cfc6bb86292149226e3a98dd7248200ba156c4bb007617b492390eb112620aa004d2c5055a00242278b7085e31d5c3aa875103a218042f286230c8e1a3c0174009855a4cd47db85530a920bc426a92c50e92002204fc6110d9a4892004c09f097605e44a592e91a061844004889a92974cb46eb49379bc64ba4684481f8bda17dc6ed409f89763edc1f18749013e46043ee92e90bee378a04fcf310c0205e42a7835f0ea60d8c2a98433103e2d9c92d929d0a1a01841908b5d03662cfc04f872b1aa11f760bc918125d2339402980330a1604449644749889a2dc2156d3351f6e0bc40248363055a370479891a327ed0ab699a82f1258a12ec1568dc30c223edc6e385f702f21b3c31f8893112243ac8a492e6855b3edc6e38179055a337c3a48ab885e34cd4962817905e21f7466f8053006624dc67f894b1b8220ac44c91dd1f79252e798894b2626370a4a5c6010eae1d449a2868e926f3edc6e385f7258a05e43ab83650eaa0d7c3a881d125d2370c49b86011e622d8c85a894b0bca189c3108d7304fa37141348b28a16b1d5c3aa875b1b962c2c646c64725ed24de1f183c70ea2370421c86110d9e2d6c49b8b6516b218fc37e89bd8cce42d23eec2f1266a01243ee82e326991f769628fb71b8e1f746df84bd16f51f761568fb7009205e42a7835f0fba3704219881f0e211f766c38dc306b20d7c3a88611137a1b3c44a881d0fba03c45aac3b7075a2d545a5867105651f762a7835f010601840318d19036245046a2470b828602dc38543af806e3232156cfb71b8e17dc3ab835906be1d4430287dd0d1e277412186bf1b0e4d146e082ad1b8a1b7c1d742ad8c2205e431f8895103a0ab46b980650fd203c496153459b0e0d641af86e3075f372c1dc83ae85e34cd47db92c507c61d5c3a89345089a113c178860126b6356c9aec68f0dba238a6adc60102f21d5c3aa81d11bc64d742f286270c4235e46ad8de0a6bb24ec4a08433097a373a9adc60102f21d5c3aa81d123024ba46728033022245746f0862125ef25242f251818c0205e43ab8751199e3414019868f0dba04448ae8d0685e3113c226918105e24d6c9ae8d03199e014c97b882aa6bb4ba46c6818719c94d6e0bc854f06be4d56383871085e31134227918107c610e49aa844f089a01242a7835f05e2020c025806100c606cc44d92e91a3e45046a5489b9136340a178cfb70092152417885cf1d2207b29aac049269b152441381431d221c2a8c0cfb707c605e43a889dd05c618144138de31a0a463c21c80b723010bc61ac854900fe0bc4053819ea6930f8c47153359a5e4cd49a2d2c516e14cd6226844f19e334d49748cf0a65b1844004889aa60b13545abd3051bb5059e0b38b56a62711545b843af875e2d4a985d1490eae1d5449d85e50c6221ec6b752e7a48e000471351e58eaa1d4c31883130e81463e5b28b5b0e022cc28c0c04305c61c2c0a147038bda1bc431d889321d646048c7924707b21c0c8f28ce4a5a3153c1af8710a3ef))) (q (q (ReplayFast.packedGroup 6 0x72c3a382fd110e438c3338b4681f30d7c1b1831f064201cc8c34055800e36bc95f8dc1020a371c00482431b3617b466681790e9608746b9924b00e646a417c83131a8a3724378860f02de37140c18d190d9e015431d8891113222e48ee873109be139490f8dbf085e337c019823101f105be30786f10bda0f1432b86c1105e1cbc44988910f021dfc44f90eb0d4222e492e8673039a00140e787310896114c3ae816f248d08760038daf257e37040828dc70cc600241218d9b0bda0f140bc85490aa6072c309821d1b8a195c360882f1126227c35086730de21bf46e491c90dce135465a421da57e37042f681790d9e20d48b24105800e36bc95f8dc1079a366c0bc87570aaa1d542a7854903a2181c7db822722a21794697860b0c56371436091291b9235cc2f6835f06c6361c18f821d05fa041459f88c119be10bc6df4009a58a002467f830f05e2370a187c7570ea24d42178d2cb1b3500260038daf257e37046cd92c502f24ba402391c31b8607b416286071b8e00241718d2f09820bdc0478839116a16ec174c66b0cda2f22004c0071b5e4afc6e0804703da181c6e385c925d2370c6cd85ed078a4b140bc875100120ba45c987550ea60bc48e38dc885e33e34378860f11220bc458789310cce221a178c6690ce224f444342e99b8e366c2a487510aa636fc26a84bd16d22c443388b7c84af1d543a991c6811f17b417b883b21d6170412b4009845e361a003c00700120c3c0478dc105d2371c178817925d21814118822f0432337c6c38d73008649dc4ee8b9b1b9217ac69742f1861e370c0478dc105e237143608657000e00241748dc70bda18441e381790dce08c4117821919be361c6b992771b921bc43c8882e85e30c3c6e180070012023c6e085ed0c2205e4118822f04321b3c66f8d871ae649dc3168dc91f9647dc6a242e9846208bc66f83bf1b0d023e18780070c02023c7db8e3927a644a46c3822d042a337c6b984331d79023e1878179258a180417483af1b8a4ba467f808f1a321d5c3a8868f0dc60f8c3aa854f0aa6074417886270bca0f949a583dd1b924b546a243e59b960d641af83e485e30c3c6e392c50c020ba41d78dc50eae1d4434786e31b96198c004800702f20d941af85490ea6154c6b9827d04d208546c38f311a5e136c2608c0317ea25943be82f085d30f8c471830f1b8618043ab83650eaa0d641af81d10c42179400a8fa3229e1b8412f8dcb05d20f9696e8d8685d30c3c00485490ea2154c79882e91a5e136c6e384c10eb62722187c009000e4b143ab875503a24d2418786010c4245e42f280151f460ebc1b2835904be0f9422689b287cb0f940c18d79042e33942dfc115114d0ebe3ab87510dba1a3a187c009061e113422783af1bae4ba468143afa6920024187844f12810c3e00492c507c605e41878729075e375c15686d5190210e403087e9022a20ac68143afa58a0c3c394934900120f8c0bc82ad030624fc0a38833106e452442d810910f6128c3668d78861f4d241d7830f25d2340c40f893f19dd0c3e1d786bf2692002400381791296375c681830f1a3a060c6bb82170b8e338a187c5f300b20404251830f10b2215c001889f21d645243f6876d019a16fc142867492974d241d7894187c615542a78483127f001c0c1893f128208c42e38cd49283086400345c780c2171a49fc21919e9207e1f185550a9e4be21d7c6bf269200241f181790aaa153c40f8665127e375c6bb85f312f20eba49fc00902f224fa415c09d06ca0d6412f893f1bae09245e4481f80121afc4158037269205e430286df127e377c085881f1a3a060c6bb481f8012001c96281790a921d443a98553042e08546718d8b077e277440f8ddb09b634cc8a684c1106e328464f885b0f3a12a249fc6110bda4bd2415c05901ea2e023f2cd1d043234423a4c5550a9e1992394c7570ea250222f5c2c526cd002696283e30eae1d440048da30c0217ac9ae8da48bd74d241f286630012368c300875706ca1d541ac81d10c42179400a81ed04be00246d186010eaa1d5c31081831ade45e4003821719b6171e08a87e887cb0f8c156c555235500266cd800702f218440048d150c62211444c8179045e08c436c8d8319b60efc2f5863a801318446cd800702f208bc11882190db2360c66d8d6f008601841df87050bd636ac31d88912292452c02e84df1a863bd418883e4800f4b140bc80071b36171c6958fb70012368c30885eb055a33e49748da50d9a18fc448889522922074089872713ba0b8c2e4882704860abc132887b1c4e35bc02582068e4f0d641af875116aa360a318c0591c4d0ab604e8009000e171c6958fb70092366c0bc810b17360b8c31882430492297c6d24009800e4b140bc87570ea2074430080091b4a0ab434746319b0636a46cd8da30c221b6495691ee8b8f001c1ac85490262171c6d292e90341171e09880071b364b140bc87570eaa1d443a981d10cc600246d186110bd21b3431f88910b8e24ec5b28b5916c219c458686e70e4e4c2c8b98dab0c6235ba393c1790a921d442a9860703ca136c8c78da88b8f001c0048da30c2205e46cd83e3086a10e42e385c90c0e1c9c6d587291ffa35ba394c13124ee35fc93a816d1a851c9e00380091b4617a430881791b361b3431f8891258a0f8c2aa854f0ea21d4c31893491ade) (ReplayFast.packedGroup 6 0x14962800703a2011c30092bf1b32023c6da844d11c603fe3ab87550c4226cc2f2408f800e4afc6cc8601000a4b140bc87570eaa1d4c0e892e90e520ebc67e86e31b6e113c6de89b30bca188c3238c871b75011e0038047011e3372079c5550a9e4552047c005000e36646d980ff1b6a010c0bc808f19fa03cc6b884b71a2e018475f40f38e92238a047c6cd0bda176c079808f1b6e060c68b40ff800e36642f68005258a05e49748729061e33f435f8243006e113c0a3883721d643c444992cf1a2e023c0c18db70c1a18ea047cd71133a097a023c005258a0744023816f011e339466d92e90c0a1ca41788ccf044e1afc306825f19a9023e1e6800502f21d5c3aa81d10086019c07f8215039a073c1788dcf1bc218ac2f286071bc612f412b8d051d7e347c17b8101096e35e43f38265011e07a41218843045e363493b91a903da00bc6a584e50d6632ba047c179058a023c69a82e31b1a22bc117810485ef1b64002425781fe08540e682f11b9e07443aa8757079a378431585e50c0e378c25e81cf0bda0014962844f028e43ac44986d902f218ec30982571af10bc61e68005258a1d5c3aa81d125d2181439482270bca1afc305862b1a0e35ec12fc21907b508561e687570eaa07446d28da70c0a18ac2f240ff800a4b140bc81d10d8e03fc6d292e90c0a0c3c67c8227048635bc10c810b04d2210a07fc60d000a1b1c0bc85ed039a18ec44990eb028e085443c80ff126e3edc67842158aaa153c2a485530fb903fe0bc860d000a1b1c2f6863b112643ac0a3889510b6019c02181d123d6000407f92e90c0a089c9818cf481ff341475f80ff1a3d073e2a4855327a63edc26a41cd808605e42a7835f085e476c388416f808e0f3400292c502f21d5c1b2875506be15242a981d11bae368c67192e90c0a340c11385e5089e35dc3158dd904fa09a45f98b21085e0fd410a8dcd17fa362c28a912909aa2fea023c3cd000a4b140bc87570eaa15242a981d1008e05bc0e78da31bb2113431585e50c0e376c0e68dcd09aa12f46e6854f0a9216b42cf8c98839b153c1af81cc839f05e42a7835f039e369c0e6800502f2097c6b786cd0bd220d423e8d1484bf07443aa8757079a18ac2f286071b4236a400286cd0bd2019c0bc924b03060be468a810104be46a43828d431b56183c37884e510b9097e00286cd258a05e46c1822f0c8607e644a881d0e4d073e02181cf03cf019c1f641cf83a2073c1138607000a11340f38de90306074411386071a42374c00292c50a9e0d7c2a485ad0362167c5b68ae5045e06946c891a91a9d079e0e881cf044e181c2a9854909aa001422686cd0cc64b140fc86e703ce37420fcc04302f215542a785490aa6060c12b84c1097a34c468d80f3263607e4171870b238507e61ac835f03f236241db83ad1695095e3f386b3193507e61178d8883db153c2a991a925e1073e002844d0d9a198c1e692c502f21d5c3aa85490aa607440e7862b0bca181c0f68d7d04ae07e46ba42579afa019c2a48553085e496c69384db122907b610c8613089a1b342f48b590c7e10bc4498891112a43ac85d885b08fa22142f884a3020234820e7cd7b0dce08645b741cd885e11f4986416f808e0014962817919c6339c66d86cd089a05bc7d0889510b6073466a84b708fa33420e6c18319a20404251416f99c6184c3078cd519d601cc38280e516e1011e00281cd19b611341e28ce30c1a17a4361869b0cc60f34962817906ca0d7c3a883630aa605bc2ed86e717fe333c5b78ca904be09f402380e500da46a43828445225204bc6758ce905c61c0c3808c22839b0014361869b0cc64b140bc804300ce073c2f486e704ae11342ed8c81085e097c75f81ed1a02181c0e68d0884bf2dbc34d836506be0a043f38bff04d61f9212bc5e900ce1b0c34d836506be087475f82811a2a1f9c41a8d6e843b198c1b2835904be33e42288249178d07360e685f083db010c0f682430bd200140bc821d19f2114441793c924b9087602181ed048618342f4800502f2113492e889f11263e820e7c0050d86198c6d1844d039d07e626a84bd1939073e6d1869b258a05e42a485530dce32042178dcd039e181c6ed84d503cf12f464d41cf82f24b14640869b06be0744113932b1aee43641348bfe8397182c31086230c4e36dc6dd8d710cae1bc40e58886839b43ac7e7417585c6209a0b7c26504d21f9c66a4105875a2d32081d1690cc103e610b810300a205d202ad1c9005d00268f590e12271001600381790eae0d942aa87550a9e0d7c2a487510ea607449628daf1b360f3495f8dc1001200146e186050d1e459c11391510c1618ac6b9827d1b92371410c82691f7e2cac58f889107ea42ec591872b03f1001600482431b36001c6d792bf1b8217b41e283cd02f21d5c2aa854f0a92074433181051b8e01546c380051b8a195c360860d105e224c448889f0ce61b9c1178943110e1bc437f8dc9167207948a84005800e36bc95f8dc10d9e00240e887550eae001c6d783cd0c5617940f381e5257e370402a8d87045e041412181790c86224c44880050c2635cc3f3818304ca346407e8842800b371c6cd90eb05ee34bc6e085ed078a15243a8855301f2095c6df84d523d612f400283d916fa2ccc333940281f3361c6e08dc71b3617b41e287511b921bc407c924b1ae6)) (q (ReplayFast.packedGroup 6 0x431c002825a8e13175c2ee86bd0dba1c240fc870b8876275a384c2c30f8111fe326933e85870f0c2c4858f0a86167c16185dd0b9e0e0c85692650d26448c2e142c38bae177435e83c30a8616244eb847f0ea21b7401385e100460e0c9329347046e1c243e483990f2a50b41b391ff05851c2685c94448e0b456c48744f790fe220446a88cb123647e427b89ec8e0700141b2835904b51bfe3c583c30f95030e1e78577018611a236ec3cd079e165c07684828d9b24140de892e8d8f06e449346c386ea0eda360c0db11ad18062ee802306ce1804120449b8372070c47044998936124c24c4675879a19d494484070d43105472a4675879a40f4178906a8ce715cc9104669929225c40ec895a8ccf157c2ae89b685630f341e785950561199628c89cc8cc31eec877808d072e4f3c1a04647800a3be231dc75327a115d61c09096882315d42084601804e00541bf86008c430f3c2bb8607817211a2300c0b721e6050c0cc45f98f7617c6344923c8bd70e0c0d045d38aee498a2e0d2130cd62344429845a8b771f24a1043c38ea215e4863405da18e16ec02e84bb078616c429743c389be0d64002836300ba12ec01380151b5a130469d814305de17042dd85f7079a36f43a885d7003a0f442e984010a52275c4f386fd0bd614346f8861b0be20f0c4208649243a36021e1cdad000a35ac01e81c90ea217742e783c321d644543508faf03c219a422482430d2e379a2f8c61b05f20c443988d81117e211432445eb8ea6175c2f08741067617a60e2898880bb16ec4e28dad000a35ac2fb87530bae178402e82c50ba6100429381750e7e20e43848df080bb25c40028d6b1b5a17dc1e68dbd0ea6175c013801d0bc20b246ca85d30802149c0ba873f106637c48a4805d1aa60594188887b1b01174e4d283cd1b7a171e6d684031b9517060028d6b004e005416282cd028634ea2ddcdad07a213549778dd48b6f0f3c1e88def0aad10461e79278875f167c20883af0b65167e20885d70b9e193212fc56d04bd13de4dd91e312bd104620883cd086a2692271c225041a3fe2222c39922b1104622283f5879a0fd42088405083a105c83544a38ada16ba250c5f5112d10461e684112082108c81e44118822102c8274465848e4c02229c2471151111620085d70b9e0f3422284530ca241ca229c3cd088a40fc20c9068888b10042eb85cf0ca21112225c3730d3d1116222904d080e41fa222c40d0806415a1fac4010bae11921f2c5910aad0efe1d281b0875f1b8417e430f8ad24aa217ec58925d50bde2c4855685e310849db42e5879a0f3c2cb80dd09050ac6357848084bf1d4c2c590c684af17242e98692843f019492d421b80a600c440242158bde18fa0fcc3751e7907b61b7866d0abe1d920f5c3752645073e22787de839b17e4122881b09c5072e31c8afc82f31964a00868e82eb00f4923416f8ad613da082c0cb1a81040e06e885481f308641178d6c811f0c449184055892a329a023c54f0a92266a003c0510222085c85e400583a2023c07c82270bce015495f8047000a05e40038da3006611348a681110daa433a003c055008e00140bc800724b243ac44986cd25b1001e00280550d9a074404780f9044e179c95f8047258a001c0bc82310222040c90a81f90c7d040e0028047022208c402a86cd03a2023c07c82270bce1f9c132924b02f246a41898dab0c1e210c93f824302e903e602a808f257e011c002817901f21b342f481031ade20d40288d15115611f46d34103800a01540bc8047011e4afc07c86cd24b243ac44992e3046212843f140f99b4635dc01985f3089a0444081914c80ab023c95f8047000a05e402a8da51bae00cc2f680f91af203fe10f861302221b643b940f980aa07443aa8757011e0f3407c8de10c5617943038de3008e369401992bf1bae00140bc87e70306099407f8d1f02221b64026807d0fc2477440e889905623e341d5802f24c2489a07cc055011e4afc6eb8047000a0d941af869b0d8e03e46bc87e701fe1b9c140811101be284a07cc0551b4a023c95f8dd70bda011c0bc92fe80ab015404792bf079a011c00292c502f21d540e892e90c0a1ca41879167044e18ac07c844f1a06341c67a85ed25fd03e60e8808f0c0a089c95f804702f2368c10a8d6f00a2223a02ac08f258a0d941af81d100aa369410a86050d36089c07f827d1ade09a45904055820a023c95f83cd008e4b140bc875503a200cc02a8dd70c0a1ca418791671136089c305862b1aee376413480f880ab011c0198075011e4afc0028105087a4b140bc85ed227e43ac44980ff00aa1ca417886bf28b101562f680ff02f201542db8d7880ab03fc047817903a2089c3038de31f1a0152082d2c502f22d6407fc08f257e0f3402392c50eaa074411882171bae35dc394830f0c66459a047c04700ea0014962800702f236640478db3087203fc6da92e919fa113c1188b5881ff001c6cc808f1b660014023807508724b140bc85550a9e113492c8b5921d6087c4498d710cca20bc6db408f808e001c6cc8033000a4b140bc81d10c02023c6da85f3089a453441b88a1020a090c0a380ff1b6d051e361918c820b001c6cc8005011e36d42268047006605e42f9914d106642ec30083c50eae1d540e881eb1f4600542f286230c4e072c6dd8d711b72086c1728d84808f) (q (ReplayFast.packedGroup 6 0x36b401e840703be202488a9117112605d48a6863f029e12ec22486bf246e379a17fcddf03e6083c9078dbd000a0d641b182ef183e0b862068dca841f37c40028d6b1b2a08841af8363041e175c6c0420f83e6083c6de8ddf000a35ac6ca82211b9610345b1420f9bbe37c46ca835f06c618cc11d8d5306420bfc0fe8dcb0db249cc62541f39baa07cc6c082e107720c6c6ca8553041e23142a7850703a6089c0028d6b04420d641b185ff205a1c1c35b8b3a877307cc6c081d3041e089c1dc85fd10ee194c35986e887730b846ea831b9bbe108c6e542e19b2a0d641af83b9075a313a107c7550a9e1d4c2a9820f1176140a107cdd51b7a16dc968831b249a37c20f9cdd5000a35ac6ca85cf1aa607cc6de85b7041d07ce1af836303e60c7457d8d5303e637540028d6b1b2a08842a785531be2141c27282e08b9f07cc0028d6b1b2a08841af83630b9e0b7c6f885d7863e4b6a2e7cd951baa07cc1ac835f07720d946de85d70b9e37b413e82690b6e0eb45f445d783e637546ca854f06be0d8c2a9831f0a061bbc0c28d3a8b9f00146b582210c523ff42dbc40b1b95167e02091448a03172439f446f86be0d8c392831f228d08ae0028d6b045608846ca42dd9b5a098620b8dca845700146b5826119da08ac1088ddf1b020f746d6854f06be372c20d871084c315542a7914324b5092e6d68de7000a35ac1b2855506b21524686826108de092c16e44f7825243241a9819c87d70fac280848489cf089412292ec816b1d443a987c28157005405580b4897b0054058912489373bc46fd81691c1911ee59d833516a50b96a1f82e48877005430292d6886b32b43d28c5685cb317428a8c64802b00544eb86c705ca181a208c86510a10fd62738df087a315b493843cd8f8643ea1e1c5490a9e16c21d7c22319cd0da62cc82b084e70e5c139435b8676447a187c57d22d90c2e1cc90d885fb02dc12c42b18f621e4a13cc79d23c509ce19d8f7e84bf1a941b3424198fe0884112820d1fc5057e06f827e818b43ac7d740c3800a357c6ac84bd1acd017600282470191008e20684271ca5005600a82fc803747c406440158186006c4eb856d1fb6006c4eb856d048200543cc85b0802b006c4eb825f0046264c2b68241218e00141b2835902be030c34d805d0dbe005412d830f1226253c4bf91f921a6478a02ec0230036275c2b68241218e057c3ac83af0b9e0f342f0805d1b5a36f46e5840304f225ea011c01b13ae15b412090c704e643ec00ac01b13ae15b41ac819f05ca00141b280c3002a008c36f825b061e031213cc52b0e3109ce0db89268483006c2c489d6834f158c2558133034d057e4f3801b13ae16241e1405d80ba16da041c223041a089471d401d889e3aba00dc01d003623aa013c6e10779006e00e82730186005401182790736057c00d80c527fa1b8400e859f0105006e2ee80c302be09e41cd801d004e0054011878f21ce15242b9814300364ff423d824123fd006e1cd8597035e3bd400d4279803a126a0afc6b301850076061801d056209e4061801d0cc20ac4208401d803a0b9421d401d84e617a4333859f06d215f4061869b079a009c00e83d106160b941ad88dd10d216941fa850f0cca0b6c21a815f0dc211fa185c0c304e617a42cf83690afa0ac434d85cf073207e437086df0bae13dc06d830a89ef199c1e684f70b4a1fc41fa430b86ea45ec1cc85cf004e007418581ab2486150c0b2929b115a277433480c88c030e6c87745e9818619842f4435ba3f20d6c3c243f58b4a0fd442a459f8b3e0b94363459f91fa125413989b28a672964176447f872e43da208c9890f4a27aa041c01d079a00540418675087224ec477828f12c50f3e2f6803d044a2042139c3cf04e651ba1dfc0db077d0c2e06d81b084e70c2c061841104e60da606182b113d50c2e18580c30d16198c20882b10c421b3423f836911b2232c2af876506de06e448543698afa030c34d91f90f0a0e4c359890c86170b9406186df08220ac4a09830b06d227b43d5899286d31e943ce898c8617030c20886630d161b7ca098369061624040e3898c8617157c185876486d3030c34586df28260ac446488d506d2257c4c9828726e625b21b4c0c30d3615f43c2838b07261acc4b0430b86d20dbc4a7427993d609ce3ce89e68187030c139827904be1c2a13cc0c30616167c12f8278861709cc061859f0f160c2c2d486fe86171d4c86342738186097c2cf82730a6a097c3a98573218e1644299427381861d4c33980c3073a1b0c0618753079a097c1ce82730b3e14bc2c883750b8a009c00e83d121ee1e24286815f115a0c2c35d86008c0f070c47e45d786fe02dc0cc825d13ba1b0a23fc92b037a2402161d27b09a6499213cc5990c760ea42b981af26da4c42139c5d70b9e0f3400e801508fd030e4f082730bae177435e82650b9e0f341e782c3018616242b4830f090609e486387510d22090c0898005079a35cc4e08d9b1b5e032430f820d007a17ec96f40c3858609cc2eb85dd0d7a1b744eb81bd01860a8c48542c384e6175c2ee86bd11fa0f341e780df22d6181a139c5d70bba1af42cf83cd003a00541e782c30e121624241827301be192c99f89a511fa007400a80850cea124424e89ae8c97173c2eb864b08661c9c00a8023018a37cc47e47278bba173c347856d06fe) (ReplayFast.packedGroup 6 0x146ac85f503921d444f78a0f239236ac30786f10c7a25645eb89bd179100ee2a4855508ce001c002814f0be600ec30481cd04961b3c16e80c900ba00f495e42dd8496113420c8c8284970054002836506b2096c3ab87551ac23704123844d0daa2eec5e3895308061b9c89385e4839b00542a4855508ce00141b2835904b61d5c3aa860b0bca07346b08dc1048e11344a941cd83a6183c309824b1ae611344ca403b800e053c2a4855508ce00141b2835904b6073401d860f0c26092c130844d1776091c6b491e51aa909866e491e51ae5092e20c89ef141e47246e441cd800a0d941ac825b000e35841258dc0807715242aa8467000a0d941ac825b007610644f784210192337c1128067039a115490b8cfe839b0174587403b8d9e17cc00281cd019211345dd824919e600ec118821919a63554115c065242d00ee00287510c7e2044449803b21d634941ec82e703ff12ec38e41cd8d9e17cc01e82471f51053e00287511b86358c6eb86d9007a17ec1128419029e0734912889321d644540ba81df09764c1a0e6c60f0c2600bc8f28d78829f00546eb80050eae1d543048de3029e182c30985e503a635e20a7c0051ac617ec3a892251126016e1078c94800f0024002836506b2153c1af80070c4e0f7432988b723ae1b8412d805b00d61c442a4855508ce00140e68d9b1ab2369412381ff23b2053c2288cf883ff00146ac8d9b0aaa153c66d82230222472c50141cd802a15242aa84670eaa1d5c0e985e50bce47940e68dc31b8e37243788dc5000a03240e483c50cae1854443889d100619dc2328cff0446476466f41cd8836073490c8ce4839b00142aa854f089a053c66982472396044c50d414f800a47645e4824702170924679405b8012194c37082d4800f00243ab836506be1d4c11580070c4a11f4370827b0d79001e312805b116e475c1b2835f04fa189432885e7000a0d6412d86530d7e15242aa846707c6001c0338139018e4764085814f019245c40e68d72829f00140ff8d651af637840a78da7041a113458741ff8aa6152426a800503fe09a40e680c31ac635642268bfa83ff35e46b78cf5082e176a0e6c20d04d22c9a085c0051ba236fc6af8d751ba63404106826902160732003c36506be09f4002835904b6001c0ff826105ba36fc20d8ce085bb107c20b8cde84c3098416e824703e64b1c6bc42dd8aa6152426a80051aaa030c1348bf484c3154c2a484d5161a2ef40f980c283ff00141b2835904b635941d78ce71ba237140a784251619016e8e4836306be1d141938625000a0d941ac88b723ae19449a7825b0bce017c6b28d551ac635a469e8d591ace09a430c865700b60f140ff405f8a921554233836306be0c9c02f8d731af235bc125c247089a2f2202fc20d0496017c02d83011b9200bc6f58113048e42f202fc20d1a9a017c6a5424b96362c24134814e800f00146cd8d6f1b4a336c6ac8da7048e001a115c09f001107ce106822319a9027e04f8652829f00146b282471bc1017e1348247160900260028d6b001236f40f98ddf04c208ac69d8dad0bf60b846ea84051d2e20cc8a4814f1b02017c324920d09be0b746f8414f829e00246de81f31bbe09841708dd5045634ec0028d6b1b5a17ec2028e971066452417a8ced097e154c2a484d707ba092c93b8d5307ea322217ac0051ad608442de8d8123ca37c2170c1f31bbe053c130822b001200146b585490aa608346c086270496475c26d853085bb1d543a986230e7d09860048dbd0b8e2d8a125c54f0aa60f748f2850c841f00f4875911502ea1c040ef41f3801236f41078ced082a00146b581f30bde1f3c8dd420f801236f40f98611041e09846d6420f80120b846de41f3800a08946b54009800a35ac00481f3044a377a0f9c009045634ec0028d6b06b215241b185530c4a475c6f782f5059a36b426d84c1185100261078ced049600146b58dad001237546e5811103e6377c3a28d53009e4bec1238de700124bf46ea41f3841e33b46e58111049600146b58dad0bf600f40048dd503e637c430780ff0db248946c08899118a477427d807d009e354a107c24b1b5a07cc6f8820f1bbe183c130cdcb000a35ac2a7835f0db2073c6868ec12619092e6d6824b1bbe10646e5424b9b5a083c676841b1b95083e3128dad000a35ac1ac854906c6154c033925b23ae34ec17a8def09b649ba004c1f31be2153c1af83630aa6143c6d680091aa6141c27288c51b020c9c1808c3f083a107c6ef843119d900266d68261002a07cc6f880091bbe18943ab8755041e26842f2420f9b5a143c2a485530bfe479c6f74009800a35ac6d685fb007a053c3aa87510c1e107400488c1227237bc69d889305ce04948758e9502ea011425d9425049507ce2a7835f05be1c448e482dd1ba9053e0a78ced030e36520a7cd95000a35ac1b2835f06c608840a7806100ca018c691827b1b02354c18e826705f62c6a0a7cd95029e083c0f9431b8eaa0d7c3a98363063e0c743118ff085ff00143aa83590ea20d8c17f420f800a35ac3aa8751058a0b249f98dee83e7053c0f980051ad6365411083590eaa1d441b1820f05ff17fc29993f2841f00141ac836305de2cea0a7cd9503e6053c0028d6b0ea20b1416482c71bde222c69d414f9bbe07cc107920f1b7a18440028d6b0bde3654110875105fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc960405d844a08346bb405b9ae6108c6ba404f800a334c1238ce4809b01746e1403b800a00ec0858d628077091c1228d04800f005400380050eaa00ec02d8d611b82368c2fd807d0486021c671841b0222088c97d821b0096013402780511b6634746a48d7708fa0c440e98633221237648b380df0d96296a043c36506b2001412c82431ac217ec01e80871aee08340ee8803217602ec0478db28177100c48b408f800a3584106803f0a9e0d7c0338085022a34749868193082e18746e691c91bb901f6003805b1b46370401d800906b2153c1af85490ea21d4c03e84030836105c6d98ce31b9a019c04780bb05aa031411d81af273204540cf40c58aaa15243a892d3029e11a205dc6df21b9023e1b2835f24320a0436f80ba80fb001c002805b1ac2153c1af807d041a088c6bb8ce3011621549868711077e023a03ec00700b6368c0028d610bf600f46e0803b00121d5c3aa85490ea2154c03e8dcd018a1a5c2248faf107a1f640ef82c50e364c12062c0071b9a15242a98603256e2d5a03ec7510ea6215403e86bf0d96376487e90dc80fb0d7c2a78711261a215408980051ac2073c681803d0ea21d4c0818dd900fa03cc22480c510b1040e36f90dd077e296a079d1d300fb1d4496991d90476338c8ae8db280b700ec00480050eae1d4403e80c91b3617ec11280f31b8a18343648103025e3efc1e7889308921a5c301805b1b8d04be00280c9044a03cc6e286c90c1a366c4f7842119be019c0978fb519fe00fc042811505a904be00280c90bf64aea081c6c9000a03241128d9b007a0d941ac824304b2220c4039115103a224c7df89ef0842337c01f8067010e02146b980f104d20aba079cd9b000a03243ab87510ea61b7c05d8cdf0842040c121869521ba4fac22482651b8e3ebc41990eb2176224c23880f28207108436f8005019200f43ab87510ea643944418449100644540bc868f2176224c132860308e2371c079cf8d04c102ee05d800506ca15541ac85490ea203ca03ec03b001200141b2855506b215243a8812f00fa040c36f80bb01e711a497240bb81e60d942a7835f0aa600fc05d814f055a09ec46292772352079c283414f807e094a05dc7510ea602ec86e40f380ce03ca081c419000a040c6b28225039a053a081c419000a0d942aa83590a9e0d7c2a487510206076c10c8d55039a11a412c88550e224b4c18893b883b7183420c86d9000a0f6c67981cd807e153c1af83232619040e30684190db21d5c3a88225039e0f3c10a84491126445498082430d2e180c0818ec105a9040e2f681cc80fb002401d812f083217b436c80050eae0d942aa83590a921d4403e846904b21a5c34a86030dbe040c118814f0c1a3efc1ed889319e607360e68d08829f00146b281cf1a0d040e0a78ce680fb0054004803b025e10642f686d9000a1d543a8810300fa334c112814f19ce1b7c1a68c9319d2083c8f0414f800a334c11285ed0eae1d443068fbf079e224c22491152602090c34b860300b633a203ec009007604bc08181d3083217b436c80050aaa153c2a4855300660444118814f03b61b7c6b28fbf22ba224c44c928121d6477431982270a1601f430180c3009e08ec69e41db88320d7c9668a5a829f002408184190db2324436c81110f1a08c401984190bda1d5c3a886df029e18347df83cf1126226422490eb222a47740ba930103be01f41218133009e1a5c301801503a615542a784870122073469c8d4f008a13820e6c75100b5053e00a81d30aaa153c1af8db7044e121c30180911bd23e2c69b804509c21c42081c4190db200142aa854f029e355466a822502222d8450686df0206121a0a7c4190bda1b64002836506be08645b086df04fa2c7c1348d6519ce00f407f412f8db200146ac85ef025e091467c814f1ade073466d8427006203fa0e6cd6f000a35642f7803f039a20d41918d14839b00fc6b789ef00ce021407881151a2a3cec1d580b50dbe0b520a7c0051ab204bc1228cf9029e08ac66d414f800a356436c854f06be109c088878d1b32231442a930d254603b40fe412f800a356411286d9025e336c213803109b2220a097c36506b200140a782591ab217bc11286d9007e07346d380871ade1f346cc8067010a03c408a883f1a29021e00a803f06c6154c0e9821f00ca021c8ed812f0165073600a836506b2001412c803f0aa61b7c05d81cd0c5a3f2c10f8065010e02a47e240bb807e1d5c2a787510ea61af40bc862b237e02ec34341cd9ade00146ac85ef06ca0d7c132827b08fa36644f781fa829f00146ac82250db2053c66d8b0d13de044c0e686df16290736033836506be07343198207104a022a0e6cda7000a35641b2835f1ade09f4134883f142e139c68a811519f1053e0028d59084e00c45e088830dbe44546d388930c1a085201dc007001200141b2835904b600ec6ac8da5048e2f0c0a785c91b4600146ac82251b4a091c6cd86d90a921554233836506b2096c2a7835f084e27bc5078cdb047606bc6a181cd1a2a11f48ec86e7043907360d28a86829f368c0028d59044a369412385f51b361b642a4855508ce0d941ac825b0eaa1d443a981cd084e27bc507814f19b636a403387190e36044c16281db100e207415983ab23361f0c292921f0dcd07366d180051ab208946d2824706ca0d6412d8b0c829f) (ReplayFast.packedGroup 6 0x4cda0bac0152885053e00a9436827300549b04111802a4f92085c015277d041600a9352820700549944101802a2e3207cc015236503ce00a935681cb005411e40cd802a4c8a065c01522cd030e00a86a8816b005495740b3802a4a9a050c0150cf5023e00a92a4810f0054880407d802a02ca02dc0150571013e00a8196809b00547e2403b802a45fa01cc0150e1900d600a8538805700541e04029802a1792004c0150051001e20691d50c610006003803b0002002401585550a9e0d7c1b189ef006a0b7c11d831f0c56121c458808e806b27bc1af8363063a2d0401a8dc9083236aa01ac03516320d7c1b1831d01f22d1201acd73083235ba015c00700760284004c0350012001c000854f06be1c44015862d26c900ae01588e2806b001c01d803500010026003803b000200ac004915b001200ec31b800701ca2d8a004c009000e000401d835906be00d41db919b01163aec42a40358c6e01f4015c63306c60d7c11d92b88003021c02d81d30076001c00280011abe36246d08229006a089c01588930b7236fa015c0051abe00f46c482290bde43ac88a81df0056013201ac0051abe00f46c482290bde1d543a88db1064a46ec162804d112643ac0ba84bb0e4200ae301804e80030054043805b03a600ec003854f06be000401585ef016a360c6cc82290c2246ec4498891222a452401c80cb031a34ac6a18cdb008201bc09280291f6a00d467c40b58186361411286110bde0c1c8dd88c119ae224c4488d29016a452408240c38bde1d542a787530aa608a435880c3019a0c1c6dc80f3007a17bc3aa875121d644540ba81df09760b1439086031b6a44746d740cd8bde1d4466e8ce9064a46ec162889321d607fc0ba40c3845217bc3aa854f0ea6154c06680c301e7224c32088bb1b75030e7ce80c31a5903361148f9d0d6217bc2a487510aa60c948dd82c51126030c02f8d388187153c1af8711016b04940208e94805700140c58d568003021c02d803b000e001405a8d57030a349454780051aae08bc6ac807303a6089c2a7835f0c86224c44890eb0fda030c000802b000600cc01b8cd319e60324066930d002a0d7c048811509c245f2066c00504ca033468780ed10a9033608080cc818700146ac85e7248e030c3018d63223a032205ac05b010e00ec00380090eae1d4c0798d83044a040c05a810b0d7e1b249e38d8e8217360c08881391b1e042c3278cf68273360c00283650aaa0d642a486df1b0e363412d8467048e11345dd410b844a042a088c2250eae1d4c9e38bf71b1e09ac306864f1a263b0467b40b5844a0d641af85490ea21d4c6c386d9039e33dc08586b30169042e6c782d50c1a3b02081c5550a9e335c3f38d870db204445b091cb141903ce043803b04522d8a043ca0f0075016e01d805b010e00ec00380a181f22d8a04fd0d3245d016e003803b01e6016c383835f06b20edc07c809f075a028204fc00506c60d64176809f165d016e1af8359076e03e42a78363063a06bc081805b014302846c4405b80b60bec6a384231a89040e2a78549167a2a2c0df85ad168503ce1af8007007603e42a79355000e00141ac836305da2cc404fc09f020502d61db913d0f8d02862118d86813f15243a8855300bf135c38e404f9b9e44746df404d9b120b246e94047808e01345d2866b17510136338866d1845011e6138bad0cde30c201dc0f3000e002400283650aaa1d541ac85490ea200ec02393f316161b8c12d805f009e0134233809f0192361c1648dc6813f027c5b1841b1b060b246d4409f800a35646b1841b089a2d62026c00506ca0d6412d8b31160e013420d8da5048e3562027c05f000a335c669804f014233a202fc00500be335c1108cd280bf0014111822d1aad011e1ac8363205a11ac7e8809e807703cc0038009000a0d641af8363076e00ec17782ff008d00ee004800701e60d7c1ac83b70aaa153c01d810b016a1d14370848080770024003805f06be0d641db80b50dc615242aa84670dc2153c0d78481000a0d941ac8009016a1b8c12d86e10aaa1894033813923b200ec5d181b71539017e1af8359076e00141b287550a9e1d443a98553058a4fcc081810b043e02d43e2831b0dc21b8c564827d04b604bc0a7806700c2143402f800a829f496c081412f8082018c09281651d86050a085c35f06b20edc0234103800a040c6ab8d6705963492081d15705920b3469440f3800e040c0028d611b1608842a7835f01e6042c59882c726aa34ca085c0f3020600141ac854f06be0d8c9aa82ec81e701f408180051ac2362c110835906be0d8c09780f3058e34cc3838d491b46042c1db8d77063a3cba097c067000a0d641b1925b05d903ce0028d611b1608843aa835f0ea60d8c6d1810b01e635dc6c5835f06c6377418f8b2c82170d7c1b188c51b82105c6e684fb2571040e0028d611b1608841ac836319c6040c1778ddb059243545984103800a338c6b08d8b044204bc6e08111021628340a78d77020611bc6ee414f927215542a782270fce180c8e58dd70daa2d82097c0051ac2362c110835906be1c141db83ad1691042e20d8da282071d541af875306c603ce16f862f063a1d0201ac091261900b601a91690059031600282250432355205dc005044a08c4669408f811e109c20c8cda811f45d466f4087a39e109c2148dbe80fb)) (q (ReplayFast.packedGroup 6 0xbd625082f508cb2e1c26142f5806a0bd4492432387de22f217ac32313d2130c13a8145180a11bc17a852913ca25dc4e5858108ca21bc3cf88dd1ddd0bd62618275028a0374602846f05ea22f434d83ef039f0f2c1e3897713961cac0e743238646277a264c56d06fe440c0ff819c898723ec0e0846e8457151411544c187b621b427444bf91a2214c22f44bd90da218c262446f88de261a250c035124911be01a823d124911ae2c6856d0b6109f62c1819107960f2428a82b304f911961e583c70e5613b222ac58513d109f6436843a806b4644294850f08aa218c4e5846b08de11944f48035036e0f141e5827d0df6130c2b081b508e111962c181b710c606441e283cb07921d3c3e981b50ac211c40b786fb08ca0fd2238c97d24d223a2237c52b138511ae294852b08aa272c2878583036e11ac4e1819107960f241598561131626d429f81b511fd11ae2c181b710c606441e283cb07b61d344e3898b08cf1314232c1311e59115629484550b06272a22ac86d0a1e272c21dc3cb078e052c27444158b2642da1fac4c90a6e132a1f1d38b07c61eac3d28cca87c74e2c1f18c788317138c0c543e38f3a31ea1eec573010e136a1edc3c907961f4a1ecc32d065e306a1e7c06d11850f062b585c287730df47d3809a875f30b4659870119850eb62c68111035d0e3e2cb84430aee03e41c7835f06b206bc00a819c871f13dc2ab422d86ea08b21c5c38326490e2615a91d084a3037424241f78b12497a02bc26700ae07da009c01304a100ae009802a83af004c0eb429380260a4a010c013004107fe00981fe83b7004c0ed421580260852122c0130489096e009825a8437004c10d4229802608a2125c013049508f6009823c86fb004c25e40ab802602aa00ac0130029065e00981968327004c0c9418d802606320c2c013030905e60098178829f004c0a74139802604e215ec01305790d960098e928223004c088410b8026042a082c0130209040e009810286c7004c9bf41018026040207cc01301f103ce00980f2819b004c06640cb8026032a061c013018502d600980b48167004c05940a180260282047c013011d021e009808680fb004c03e405b8026016a027c013009d00e60098038806b004c01a4029802600a2004c01300110d6e2a181ae804f15b42d64013804e251c009829913090d360678530804f009c1218012864b1ed498743238b1a46f2190c37b25050c7e05c85770b2e03740fd431d90e2066218dc5670a5616aa18cc69b22310c5e2af907d0ec50c3e34d93a0861b0c6418b836686171284123881a860f19c474c4301870644da0f5c1ad0356150c0f542ff802200340b241cd8a220732178c41905e10bf6196838e85f71e84187420f80a2083a166c0411de9089e1cb835a828316140a041d383a6089a002c0051aa90b2e0028cd2857f00146b041ed8f4e07b215ec75126ed0ac600b9390831b0dec0c64233800a08ca149c591048a1de2129c39721dd075e2c8802b86ee0e7401541d5857e1be20e8c4ad0a4e08aa015c7b100560ac20c4cfb704b90086904825311ad004e4ab802103ae004a010c02112ae0a4c1bf81d1031225a20e8c1d503a2096405b8985038223e2149c2cb12ad075e1c082bc8043255c166829300422612009c1d503ae004c16c42dd86a64c52166c1d103aa071a010c1d503a20dcc8d08021038e23e4089828f059a0e6c0da8906859b074c16683bd0dbe37141348d72804300841654293852623e216cc751281506260c4870303a60c2c36f81f8838f0dfc17e40138042071c49a81c7002642b44a282a11265071e1a980210026177c2e882dd215a4a0c34993cd0689008600990ad004d004e47c8021130a004c0e389d2857b1a248d0402181e2008415e87bb05b20ddc2bc85f1268d0af600982bd03860e642ef85d90ba2178c4b38297139d06261cc81888027070400940258a5244f2009c0130f7a2612009d27b0ad6004c01289851e5a0234901924e85eb03747e142ef81ba2332176c5290b650b8615a912e84fb1ebc93d40c58af217aa013c027073225a44ab8285128d01763cd916c804f01742ec85d10c9a0b344a3895706b2074c0ea828512d2009c13e405d859a251c0e981d1018a01746b042dd83a2074c12085d90ba21932124c249048e3a7a16ac2191c550b361ba90cc83173e1410c8fc8831307540eb837306cd05fe166817f0312062c6fd42cd859a39140be8e00859b061c0bd8f088597177c2e890b306fe1a3c8d042bd8ea20e0c8664229873e08dc140837f06ce0af415f8229015a02f400442c9905a286c50e866b14410b1e14093e901e50ae61cd923285671d342b187d2855f116429e84c4855b0e948da427b87160e2462686c117c909d606e927c84c30e9406d81aa84b70e9410d402b80561de2129c0d1002908f61ba856d101a08f40ce42518b2e092e0d893b30199091639c8735005108f618681ff264d08b61cd940c84570fbc16d4229846e09ec865843b04b108762c587b7073a1de210dc58d236a00540d742158d721ad4014402d883600b2107c21704e907fe0488045002907ee0d881eb86a6067a0eec061022a1faa015c62921da196401541db8cb218ac01441cf871616043c384ec839b12ac2bd84e8802b00542704197802a07aa0c9c0150a2d063600a8250830b00541be4179802a) (ReplayFast.packedGroup 6 0x15e487a41bd837a0f6c4f289e9037e09f449241bf8af2075c0df898688cf164c921839b21be49940ff81ae88cb15e406e81ad03f64ac422fc0a701690f6e0e689ca805715e401541bd93d20c142af874d08be06442bf81bf07b622040de88fb08ca16944c387750a7e277c24989b088cb1e9c4ef8775130d117e22f8925170e23ea22fc1c30609116e9d880f888b31de43cb86af0f95115e25a8153026a4a52015c595005511561e283c90b4a1ddc44088e5109e0dfc928845883d707ac06ac0d501a20022224c56309950ee61a583a10ae606ac0d881510a9a0df41dc842a8697035494f41cd869605340a58305039a11240e28145122225cc1d091928893052c4928145253211240cb89c2889301b40308171078a0f1c729434b860a06e41a587990892504c492444986960c140dc83c7079615ec274886d109e070c0e2859d0b46244422a898b0f3a11244c84455878a0f2486f84e708e10d2e0e6830503720f1c1e5857b09d221b4465884f038607141a589870ea2115429f822d11bd11561e383cb0af613a43ed88db08ae26a448c88f121be4994053808704fa035494f845488af437c04e9265070615e41e383cb0af613a4436884f09be00d41e283c90aba117c33185c32246367c6ce84c086970f141e4834b123a24a448888df0ae6157c29f90f321ce2464484809d0ce2117a1a5c34b1302262c4748f7b0abe43cc4b7894d06da478c3b2897d0cc64a0c05c841106a611b40d8434b86961714479445593723bbc4ba442b810e48aa208c0d509c10d2e1ba839b0025073e1ba839b0495073601a81cd069612ec26f83c5078e073c2158455207e395c03384110ac2158c4d589d907064a0c9d7445589be12ec22a442b806a0f141e38d9d1b2e3364217852c839f00d40e781cd12420d2c21585610ac626ac4ec8751006a49a447a81c1045a260a215c581078a0f2c1e3817102f612f427441cd869612ec26f8035078a0f1c2158d9d1b2e14b42178cd90ab60f141e583c702e205ec25e81cc88ab00d4297442b8ab610462c0874f078a0f2c21584c110c2104221dc39b06b64a6a1fac55b078a0f2c86f878f125204c43ce84c524aa16921a5c1cf006a0f141e483f5124224b40e1857b038a156c46f89110a7e246421d845508b2115c04e90df125219c4335834a88ab00d449084930eea248a21dc3c507960f1c426885110d6219421d44498386071422443f5860a070c0e283f5120617144c8443b89d210460b484c487eb156c0e281c30976137c1e283cb078e482c46b8145039a21b443184c5026205ec2248035078a1e3c29780690b7e395a182c03513a90b0e0fa830484fb482c86f926503fe235a0e7c1b70b0610ec13e886d10c6073c01a83c50372276c4c189d924ca1ec4098927b0df60fd20e7c27d0296064401a8411037206d42b089d911ea49a44d5403588aa0b0c25d81cf006a14c42d9445589ca1edc2b6823d253604c44f4845b09ca115416184650ac61d3401a83c507960f244d189250a26064424b446589ca1ef44f2445b839e272a224cb8711d110ae1e583c90e9e16043fb42c38986261c16189c313d2159c8fa42c3839e272c272845b08aa270c01a82c30e9e268c28d89250322052c2608565136206d421542c3806a0f1422489e50f7a0b0c82e851b10a911264f287990586112222dc23d09c911560e785810b0a08f448f44498b12138a208c74f0b0213021a5c9230896242217ac5c51231073e27281cf05ea14fc4d841cf839e23ea17ac34b039e13942c3803505ea11942b6931711ed0bd61a584e508aa14942878587006a15b440a929b20ce16c404e81310f321ef43df82f51332123c4df42f5878a0f2c1e48561098a219c4328853119e117c208866b05e910464f191e312a90d2e22d81cf09ca1154292850f078a0f2c1e4856d102a4a6c04e8131069623cc2b08459082213121a5c4e5102a0274224823d078a4814833853b0f321ef43df869520a2277c1a5866f12b9116e4d884e5039e10ae29f88fa839f13b44d881cf09ee139422a85250a1e0f141e48467085621244278815013a116422d85650cc632144e3446789ca115428783c507961584281886708cd140e0e784f708aa143c425842a89ef13b4078803509ee140c4cb8465133d140e248849d135913de84e84e489db115429289c30ad213942c3803509da13dc2d887bd0f7e269c24e89e289ef13b42728569253604c422a850f078a13dc1fa86fb02de279227bc4e508aa143c01a886710961c5c3de842b134d13b62728569253604c485984550a1e0f141e58563098a219c432884b119e13b421581ce89db158c2728587006a16c43cc87bf09da0dbc3b2866d13bd13b64aa849d12a111562c3802686970f241e2856508b2214c1e585c10696115449244e7813a1162272c4c3130d138e2b587bd0b5d13061e583c70981138606880870ba5136e05a928a89b31e64000855689ab0dfc88180ad033a02f412d44cb878a0f2c3b1870122a510ae1e283c700f210aa261c1b70382249447d8ebb20ce25ac1438958892f1504262446f80ce0212232c48f092e23b217ac035134e123c1e283c908ae1164337809d220625720e7c9a3006b00d449284cb09be130c2c683bf08ca0bd42378275180a05144f4896b0d3a073a265c56d004a272a250c56b0f85119601a84651249))) (q (q (ReplayFast.packedGroup 6 0x6c407885f083b747ec0ed455f8daa16e222fc37f0bb508b62e2822c834f14540d343eb8b5e4cca1c3c0610b7d08ce3ca823707320dcc119438187d64cc207fc42701fd0af61c182bc84f70e0434485c283af0e1c13d41538b26037413a85d703f6054c05881d6811f0fbc2c7838324f647a4047871f0b9602cc8d282bd0ac9053e1c185790bca053c1c19285019a157a1ebc6ab0c19023e8f486790d0215e42ba927b0b1e023a0dfc087037d0f561eb83d508bd053e355814f0c1b00e436f83008abf15e42f28751090a11c41fc855e87b707141ed446581ba4c5413a835306ba054c0ac837d192e066423280b48c0f02d40d745ff81a604e2263c11b023e03640444465808204620e6c5730b26073405881fa8137164c22b809b0162029c06a80b5035907ae3a68701065a0ad409984c68137164c22b85fb03d602d406a809a87b70f6c951944c87b7166ca1d84650b1e0f6c0dc85ff15b630f41f18c7d01ba4c5413a835302a605641be81fb0332026c2b9813918c60b8460e45ffa87606e45c38ad687b70f6ca1d45fb86f604ec0cc4465a8761dec2cd84650f8a0f6e0dc83db15ad11962c7877b0b3606e456b80dd262a09d4232835306ba054c0ac83e306fa325c0cc813908560574149833f234d17e662a87a118b506c60d88bef05462e620d8c29705122ed204dc1b106ba026c0fd45f185563e0414f8ba088df11bc062c03f018917be2c785e11fb117ae0fe91090d5612120edd1af03b517a611f80c88bcb1d5c9f345e394fe124c53545d98d9e42620b5c16b1ead142657e87a1160509662ec850884530e6c2e74201888a08041144233846609622f0c7510ae23b1a1f2c75307c916462c893808bbf0e6c9518341076d17762e686548bb746241d245d989661d0226bc4ad09ae176404244d78082135a2ecc06300ce42da0eac4b303a9175e1f7916a83ab1cdc0ea45d183722b0a2e7c58f035e054c07c45c78f3a32a22e0c5c90fe916f62dc90890d92424a2dcc6c50d9e422a16acde504b901de03b82d4817702ec67142d581060b5470f45558aaa4e8400045b798b21e7462d44298852107472a45af8b5e1eb43d58cc68b5f31cc3d38c788b3b31ec3d08c72842b0a3451b410382060fe492f41e583ca085224fc49f1601162e0718a2a8aff11cc27745658dea143229cc881119614e22afc039037d156e13e87ca8aa70dfc0ce43d98b960c020aec15d07b230ea296d2a3067d127e2968aee82bb0f642a9415582ba05540044055893e01522a9c33518250a4e60d8c790e023182122c3a90cfa1a1412282930dbe4cc22a6c51f14e515061d290b08a732a0451f876314e114de5388a810e0228fa1a4c51f14e10ade15b832685670d241594533a5120bc4350903c89cb02b405e80b48137151c04d40c580820312270c4e10601116e27a850c874b02b427240f38b260e940d881af02a603ca175c45b28ce116c175452d8e022b12293cb010f4e2bf2291cb030f3a2c0228bc1b913f9144e0dc89f28a2306e44fd450b837227d2283cfb314cd116e22d944a8a071e743d08a7c897b096412e85fd15b9116e95184bd0682116c92144bd87361b0a170c32d05c1042e22b93b1021603e40ac80b5007612f222dc45708b513de512828d140d13b600c800d028505ae0b58f0e89d3007c0938ec489cf32c465c43638b2e3d141b1408f8e1e023c08193ef277a0fc48ec806109020314223813889cb02f400444e3a1fa2faa270c68d0cfe00a226ad39311b5132e2e68efa89771f0487b4305860a43a222fc45f0975130e2a19342806b1a8c908803489831d5489044bf8ada13520f1c1e3038229d201ac03510e512ee01a887488bf00d43ea42c78f6e1c5a140c343272d078e0f18af3036a29d20f1c45f047a31a2073c37f0025038611b837f074a1ab49a081e301860a0416380e701c212ec86044bd888e4f1225dc5490319125e86090c302c9117e65c81c314e911669da810488ab10bc2424449a462080c0379298875b15b4406819d008a0e841d680912369105693281ff21bd0fde2bc85f887eb1eec9e7808c845b0e6c3a88597045a0e2c0d843cb8f6e2e2a1e4c7bf03f10f1e1d1873b071d064e06a81b0806b00d40c989d4878b1f2ca10438f8b2a11620d9c593016a06ca182c0af017e002217ac57302b2021c95541938326125c18285730a1e4a6c29185191346272c17a84bc80430ea401043058a3e270a17ac593095a04dc09e81cd256602d400483f7082907362c984ad0ae606b40d881fb016a0d7c89541bd81c60e3a0c9c1cd037a0c140c984ba84f30dfc85541d78b2603540d6845f03f5064e4e584970f3a06e42be81c303ae237c2c9839b2486073c0d788f302a611244738193027603e20c9c59307364ecc0e788f30892239c08288f12486157c1e283c70f1e11540488493091a064c47b88ed007e0fbc060904a83af157c1e283c90a7e075c3c7809d016e02c413c41d78a7e157c1e283c903ae027402280b704f3029c0c98919121219c425f827883af14fc17a90e70ae604c43ce857d0e9e0f1c2e2891d07ea075c1e5848d10ca0d2442a88cf07de4e1c67d44bb839a272c18284bb13ca119c25ec1b9124912ee1828497838a261a238cec7250a11b6223808687b7164c23243cb87960f242b1854103af0f141e58563098906f60de8304837f) (ReplayFast.packedGroup 6 0x12e04784b705ca0c5c6358c770a32125487e8bf100960a2c5dc404ba54231ac13a8145262a0d4c6028c3d01ba157424985a51102232c431887f10d6263c85680b721e60acc63e819918c614f421f84410cd6484c3af8131226a3eec26283470dfa012c396812307a90ace46590ad21e631f4631921309560aca24ac2e50ae20c5e2e2831685cb12dc2ae808f0afa12542f185550bd6124c17285190b4a21fc46a82fb1dde170a172c4e3092615f42ae859b05f62374434828b0b4a2ec487982e48bd7312c6338eef0e560bf40a688db18321f6c7bd90c518bd15562be855d0aaa124c2f585190372169456393ab10fd17ae0dc8ad28bc71254602944c8aab06e456a4495896e06e424a85c50aa917461cd80b71d221e3c2a193b3223606ba2aac57d0aba023c2e884930bc614642d2887f11aa15522f1c08f15e517466258af11dde1cac17e814d11b617443ed8f7b1f762bb224ac1b9096e17142cd849509770e5c85684ba8b8743f45f045758ea20f6686f92b107b2029c0888260896f170c0478575096e31a22efc1ad0dde045a25bc51901ba301487e931504ea0d4c25b45db9e9e30ea25bc59b023a1bbc9ca806324ca06748c485eb0f8a45ac2978fff08623ba4843909b096e41722e1d44d0aeb023c2ba44e996064c24566872b1ee10efe06d83bf04c2150c274929b0b7f1bbc08e45b983722bca2bac1b90aea17142dc83170cc206e4580857b0a3215740dc855511ba21a42d2848d10aa236446591e3155202dc879878f0236047c03f85ff037216722dcc39721de22b428c857b0372167458090f30b721ddc55445b985d612342a688548b3b2c0457781a7158915d62e28af289d30d2c1dc815106fa42fc08b804103350f6686f80a724ca0e0c2bc83a106960df4043818d09d219e41ec454d81b215322b8c1b915b515567778acc87b719bc63a408f811e43f41ed454d80fe04721edc3db0e25147e553867115fd145e3bb8b008a27037c74e451189262bf21edc1c503720f6c56b45039866478c5d544d18b36167426887ad1991126658187a515ad0d2606f86b3023a046c1a49285242d11ee23d833723810f6e04783db08ba06e424acafd08e32a5c14e8aa888cf0e641a086c288bb08dc11982c287b7023c06f86b30fa24dd408e827f043e4a6a1a4c0df26e90bae1ba924523120df2119c0b7046505e67bd83408183037c359922c811f03040bc83db011e030417587750386287c1458a7a81830f6c2e280c107b6023c0dc877515fa0a4454b408f811e0d2422dc1c314cd0e4e0e1851086930f6c2e2808f038f06e4574408f87b6023c0e38349181e06e40e18abb146e119c04d8593254630445ef81cf17ce1e9c1708c028693071c04783db06920d742c9849505d615f40e18a31142e119c0e787a1146a28bc28f877686bb070c289434987b617140dc81c7156d0c3e2cd8af50a2d071e1ed808f038e119c18785db07b6023c0e3830f0b26073c92192a308ce0e6c0e185c505d62a142b8854d0aea0b245398a4911a60d24170809d148217ec2e7430f88ce070c18785c50a050c3e1c992430b26073c23381c306ea171417593430a8e0c3c148828b14050c3e175857d14fa16e45378a1d1192147c46a87770f0a0c3c24c41c7838e0c5a1a4c55d10d220c422e431783722c0a0e3c1b9011e071c3d08afc838f070c0dc808f038e0bac28b828b13e1071e2be81b90aba071c24982fb11ba21a414585a5155243cca2841c7811e06e457e40c183722ada047c08f018205e60e18a3281830f6c22d81b9156e023e1ed80c10c02070ca3383db01821eec2cd808e81830f6c0bc80c1282505e60dc81c313fe06e458181c707b606e42918179062d071e060847f07b503061ed83750f3205e40e181c706ba0e6c2c981cf247e116c1a493430a8e11c45398a8514920b8452080c10b9e47642fd447187262a042be8a1f23c61ddc46488d50f0a1a6c9d0946288b70dd42ef435d838606e44ff81c7037205e41ed8b0303721e6418bcb01072615f40dc858f1552478c46488d50f0a1e0c34d87250aaa4a1418b94510eee123442a83ef27424dd48ca855108b6441494d41c7838606e43cc817907b64a8c4ff92a31602071c55682851531071e1c9857d06ea0e5c1db92a30b1e2aa48f188c911aa1e143c1869b0e4a155418b94510eee12340e343178ae611c494d41c790aa0fbc9d09375232a170c2a8873308b505e61ed8179284602349fe835d05d606e429180b7038e0c5c171878e82f31e6417583db06e606e42df81790bbf026c2ef417985d602dc3c78799062e4ec409a811f02364e9403080d302f10c5e0dc82eb21e651447488547062d16fe1758e910a8e43cc95188ad28a20c5e5778b0116062b143b1857d0726232418b88d5091a1e1434d85be892b124c24a8a308bb733243d38cca8baf43dc05b835d011a4e343c742e789da496a161c375016e071c5e8878e829f0cc4161408fa4f615e42c790f7011e053c94d8397011a4ac429a82e70286469437987708b87197485793388b7f4e8456f45b994fa478c50e4571950a478c51145658aca09ac1348ed0837f19ac3378aaa818b031404240398ea2505c22385710bca0fe41fd8039037d023e3dd85792536053c958808e8aeb12542f145659fee099c77343d78d4e0f5a283c79b2865015602a85068363)) (q (ReplayFast.packedGroup 6 0x16ec2ad9420829f1efca11412386f64c7c09a837d033d00ee04d803a820314a49bc40e1a09e41fc20f8e72811f03a406640138202004c22d402b820200ac027801304fa0e4a015c013020200ac0e281c3149500ae047810103c6013c009802b0b32073c070410180562e1c02740e199560794612404f838e053c009808f0afa013c0708101024607146298c370a320bf41139265182a12ac09f8c508247004c070804f038a06e40918ace82031e942fc40e1809e00ac1cd8100809f15f40a78013011e08b40e281b90386013c6298acf1496301461b8eef05fa053439588db182a1f6c7bd90c518a1013e0e18013029e08b42be808f0496013c10285c5148a3bbc17e814d0e56236c51d87db1ef64314530404f8496070c009804f0b8a29a2027c25f0026053c12581c3045a09cc2e290fd073615f4516805d11b2232c0f68a1b0b2e038491f81af14c2038c02781a7276228ea139c08f0409097e009814f0496070c2e28a64849706e4009814f045a15f4047839315c6092c5658eef05fa053439588db157e1f6c7bd90c515c1092e5758ae70b3612ec55081ed1192235417d8ab10f8207e2116c7a10b8d089e777814d062d053e0e3814f00261e943ce81b9045a089c015422d8f3216dca098aea844f180421a414f802632b40a78013038a06e4113822d07ea2b3a113c08f002607140dc82270386092c3008a4b182a08cc17e8c36849706e40e28013159e2afc17e90ef072e2b2a113c22715c508ce3a890ad07b108b63008c56844f1804629414f838a004c0a78cac838f004c656414f829e071a104c8db0fb643120a7c013011e328c62b808f0026070c2be802b14ce22b47bd83bf18863bbc0a6872b11b620a43ed90c517f6053c5b441c78372004c0e38c25038606e400982fd15d2299c621801301a232ac0f2c1a71939071e04781e318a61714571402b838e004e0e280130f3207940158227045a0824268422d844e07942d78012844f00ac0098799282508162e281e280570814113802b2899089e0f280130372149a102c01303ca06e428441e580261e640f2930f03ca1dd4a2b4201829a1cac86240d186960ee406880cd0856021c1aa80b106fa044488541e58402004c3cc808f0b36079493d8205281e070c2d1926525e6448c2ba874318f64cf42ed9084840b023c00981e50f3249ec2cd81b90b42499424c912321ee0e5c0b1874309d22bca0f2c7990b360f8ca0981e480770dfc05b803b0bf6066474881350a8603542ef42018402004c3cc820500261e642cd942307c5080610080130f32081634491e88403004c0f2c1b90a4506c60d892e082eb2ad41508a9a80ab0dfc05b820080270714009404b85462eda009c1c30026081402a8a5300962e1c102405580961664047859b02ea079428c8775039e1a5429785c50592015484042058372004c56b81b90096023c1ce85b90a32089c102857b0eea2aa42888516844f012c015808f009616e42bd851903721dd41728227045a1234249885515862bfc0d38aed0a9a0baa116c5190af606e428b42278aba2aac54e82b3154d08163d883ba83cb023c2e28a7482eb16641d493b32416235c3a9837706d23acc32e825e8027012c2ae808f0372004c0ba8f7b276250fc10281e313f229342bd83a90b32235c90593b304fa051452a832514a2124c33585a510fe220443588cb1f761d7c39286fb01f2038c99882c103ca0612102c04b03724ec41bc80b70332008456b4175802606e4025808f06fe05d40f18a3913f20ea42cc827d049629540d38a4c82eb012c04790f3215a2e1c55e8ad315a2069c56c40138372012c3a9808f0b360e742258013044e3dec9d890db196214bc10289ff0b32482c9d98017092e05d444681390f1e093ca148e29142908161b982330ba202dc361878f05c60b5425e85c9040a062c54b422788960dcc1ce81b921b608b453a857b0a32089c172422da1b617441164013915a012c2258373073a06e42ae808f21b609cc53a857b0a320b942cc824b002614e42d242e58aba0c3c2858a010567124c83e940484e7012c86d808f0b8a08b657990f30b39080690588d705fe016c0cc403b816e0dfc9d890b103320d2c2a4813500764cba025c1c50095039e8d293ff028503861d080e68097070c02580e114a5048e1d0810081c3012c07081c3150504063a8857925620d8c93240e18096070c04781e30a3206e40708101045a519a080c5790ea2023c0f183f725624994080839b06c504061ba857d0aba27f424985a510fe235477782fb13ee27cc1cb82370402202c08040e181c2070c139808f03c60acc09188d8856722b41594273811e078c1ba81c30e260e6c11340e1811e078c38981c30a3215f42ae859b01c20b947bd93b1068e1694a038272868f0e6c2be849314de165c255923f035e038c0a2811118963bbc18bc72b09d509ce43f88d51dde22b413942e58386023c0f1871301c20e6c28c83750afa157400985a521fa0b92009c493002629f2172c87f11aa0b9451a82fb14f90b9644088cb10fe23541728a31280a2892172c2fb002728f40d3801314dd09ce62582fb144d03861cd808f03c61b0c194827301c222b415988db1052291c5198a1503ea4e0a159ceef148d09ce04781e307360dd4113ca81147e069c0098a7080df09cc113806f02c1048e46594411501) (q (ReplayFast.packedGroup 6 0x1c043b34015802a08f42e2831e802b00549218111005a08a2015c5990af60b840154111822208f4208829b0869044600a839b0b2606bc2728df2805b010401f878e802f0b8c0cd40158b8a00b4a0d8017022205941ba83470b2e0ac400a8198822300b41cd837502220bfc05e83b9035d04461cd919306ea0e6c0168157015a17140f190fd047a231c0ff806902220e9422f812b0aba093c28a8449275e13542978e2882cb00b42e2839b06ea0bfc43e9299098606ba0abc19f02ca150c9d9402d873600b48c940979cee05c47b5402d82a2055c466815102ae0c1411e8415032e00b43c783a523b2025a0bfc2d1030e05f470240978a5e08040bf833b075e1c74741817b1e4900b60ab8197082a171411e837503fe067c2a4802d039e025c09c402d86760c44279852f04020ebc38e8ffb09ba3f34741905b1d5a420c02882110059073e100852f234a0ebc38e80411d06061c81541658332067c88d835a802b0e6c91f8015035d0446056839b017a073c94d843b0a8604449d9816502a20dd48c482010a5e03c4a148f6482570e6c1ba854f247e06bc095801506ce152494d454f87360dd42a1854f10164a6a04bc097265d168e0de85a3038206dc18f8c0507e913ae0a584ea8b7f036c3e5432b87d61f2c19584588b7b51548eb45b989a207d42b8455f8abe16f436586d9214116de262829107a916be7c382171c55169640786e68533106c755401380260a6206dc01301b50ebe00983ae800f004c003432b80260caa2d1c01326bd1686009933a8723004c1c844cf8026133a2cec013173d166e0098ab28b33004c60445958026293a2bec013194912a600984a8894f004c253457b80262f8a2bac013188115c60098c388adf004c624455d802629b22adc01318b915560098c008a7b004c65c453980262b02293c01318e1148e0098c208a33004c61545178026305a288c0131549142e0098bb28a13004c5bf450580262cda281c013162513ae0098a9289d3004c5a144e780262dda271c01316d913560098a1089a3004c5f644c58026330225ec01315f112ee0098c0a896f004c5df431d801a006418e90b0893308941118ce2892f1f0c79687c0892b403c943902489271324905448d8eaa1d5c014448994120cc4521448385220a34528446d80ce0ffa234c47509dd03fe01985ed01fd0aae2b6931e80fb01f408f404b8556012c639445b82264092164c01317660a245f642b3a52217ba070c2b30592116c070841b20ad116e213863488b3004c38e83af2075112e009943084a7004c1294239802608e2220c013191d0bce00982f2887f10fc22087a90f3e3322220cc730f3631ea21fccc719961e8c63c42ab85560a7c5ea443580262e22214c013188d10460098bd2825b04b427a43f580262bda1edc01318590f66336866b175d0f560098c06877f004c659431f802629e20e6c01314ed07160098cc48387004c66141bd802631ba0dcc353035d0606221919e809f073402740bf817e06f20a1c1290285004e0c08013038a06e40e18ad7063e294a131c7cb04c506060c08713068e004a192c3251505066e8e1882703350eee38f91d685a70dac0ec833705a503be359819101be03ba1dcc543033d013e94183530ba602e40274393a2760b02125c0a504950d8e3958362844f160411343898ac60e22116c7a722610806658820083d7322c9c440a986ea45ea015c02b17b50296054822c81470db40f54003814a000c05142c98a1e0b220e5c1cb15bd0e368bd835701be3ce21c2c67107b50abe4278863055d0da63808caa82eb05dc0ba432787460c9a1b1c4d51ddd05b69c7811c82d705ac0b6425984b214121aec56f08860364055846886a31d4c2ca8488869715dc05c910e861f034c241417782ee0a541438aa682ef2b541458a9e80572f74015817706ba060629f801282ef05dc190801282ef00aca2240d18a063092027c0d1082204dc18781aa80570714027802b0f32504c60d402b809e00ac02781c5068e306a0b5c16b030205dc77943478b2e0dd443e81bd247d0cce1208ecf1c6105b670e8e5102da382a027c04f170e0cca027c3330642013a199c1c528760e6c22c8012864b1cac52343178082047a187d39502310c0e15a838d06a20c0a17dc375285d0bce3e08a76839b10440e642b385920aca168ce4902f63c2a164c2c908520382164c4170846109472c42b385e639c2141c07102c1094e55282b3158108ce30182830d2d082e377827484034d8c27340dba15a036a079c5810401036e07980db07ea0b220c8c6b302bd03ce5e980f30592036c3dd86010eea43dc2bc929b03f249ec046838502621bec1948cc5185a0dac15a82d11042301c3a782350416064457b40f38466311a06dcbd30466499495882fb04a603cc06d85bf04c1094e14c825285f70bec637425397da0a145a742338592094c1198c6e85330a641438b2484670b2411982fb836e2bda164c2c919810b9612b8fb885ab0b540c381731c2d0b5672581711ea50b265e9829d17110ace0ec8a92847308e461642a386ce09c41934273a4360c9a12fc46d019d092e06c800884730ccc5c4422d8472458a102c56b0f7a16c20fdc3ef232a00920f6c07d1e6a047a092c56d0b1a4c5413a80dd180a0d4c0fd819d0162029c09280b5272a04820f2d3ad23c5073e2c98606838f) (ReplayFast.packedGroup 6 0x1600282170595021e09e80db010e070a09ec3992466021c09e83c9198d04f604383992466045e5c9845d053a2f5a07dc56b01b503e65bd87011675021e04381f90f7e1e6410e8ebb0eb203e419488ad08ba205429f8497013a02c409880d708e203b406f9191246a03ec34d91f911b2232c068810ba80a2dc414e8bc881f7079c24240ed972a0a745ec40d7819a30bc6538b8f17aa19c48f180ed119e23444118817059e0d3c12640cd86da0dbc5d5404383d2470c021811e810f07e43ac80870d7e0f7c3e04087898a1e643ac88ad019a0514130808701ae117417d82eb075e1c7420880fb0a72052c1a4851881f7051413080fb09d60d2428440fb83b23b340b881691c5e0b4c1c3882304921d8206bc145010e0984456845d05f60bac1a4871d075e080429781a504a63f32066c0f90eb222b400a80cd018e0d2406b808705d60ebc38e82010a5e3dba06bc45d115a0bec188827f0dc204740318efd05d60ebc38e82010a5e062c79285050266139a066c0f9076a1a7c45680fb010e1d6422e853f05f60bac0e283af0199021e07c88ad240e035c04340cd8eb20334208810b0a46076427140cd9d6a3d0c06b80cd0e39042e3ac867123e623243ff814104a63cfc75a8f4301ae033411940fb8622064207cc39f0d8503b661781d917a903a62b4844305ed038e07180e90a3a2dca074c66d0cd62c3a071cca7162a19c45c840c5818a08841178fd2818b40c41128f98810f0e7c13940858ea20ad2014c08706a600a48ca819c805300a40438353010a01144064085810a00a42c9848b088e136a042c08707420ea41cd80290b26037407481a901f207ec25a808505b6143429285dd08ae1bcc19f815d018a008c24a90d722ee0a4c0e08536818b313c059c1c114b9021e06280b30052164c9519315035e07ec043919521f6038c07687bf06f61c7419f815d01ea03ec047845a81f71c7452e85372032100c80740f58e3a03d429b902481eb1c74047902481db00543e140e3a62a43f41ab835505720b648bb81b0818b3b0c01440b3805207dc2c99315236a06bc071856d09924d1a047c1c10525021e014933109fa465a02fd19521f500e628b85270ab60b842b84029816600a42f08039088e017c043808f027a06cc94783d70909023e9328028810f02cc0148383011d017ea10832c805302cc2b984ad002a0cb40788303018a045c223802907f611d42398087252e017c1c0833f03560f8c3e2816b06a63cdc0d04029802a02cc2568573065a0f140628117088e1794181859300be143407687c501ea4a5c39b873d01d211dc01480870dca43d207ac7c507c6168c19f902720361104201901081db005419681c10215017e00a80b3095a15cc19680c5022e111c181815b02b20cfc04380b5264203b41d4838f28be017c2ea40ed8b4603c41f187c5204e03b476c80fb01ea394479b8ea881db03b40e082c8822f164c2ab83e507c60002062c59307de07442c582f4816700542d1832d060602cc06283c7078a0ebc38e833f261e1abc3cc8117256a217c178802a822f14d40f5902a818b09f4059c32d002a16ec05992b50b4102ce0a98579065a00542dd85a301e20c0c2c9853503d602cc3cc844124f647a403c871f0b961a0415e85ef252248a40ad846f067e3912059c53502a615e41c1832d002a16ec2d1830305660314180827b0cf21b7c3718117067e0e847eb929702b64ce49bd84c107f202ca08bc117037a0a7c25b40c583d614d40a980150b460cb407883030e3e0cbc95186f303fa05642208079018a39120fec0150b460cb40788593263a096423781fd1c8a1f5c03c8574865f0c0c00a852c856707ac29a81530af20cb400a85bb0b460c0c2c9927b205e47a438f85cb067e1a0415e815b0565054e00a85a306060d140a9402b80561552081c68302060282196c465063d0c1606d831e8607026c17f81a38346067a17fc5b5063d0bc67f382692071054e1f187c508b1045e08b90072012108c8054117822e407420c9028822f107420b901e82172e1c2ca92a30ae209f429388d70752173c87e81c7261e1e64164810b2642145c170855a8093171487e804905e202dc13c80dd04ea054c383811685e33a442a180b704f2301406e85de8043008413c42d781b6070a02ec58500b90b4606482d7283238da15ac753087e0002158c49f036e0a4a127c5451e81008e127853305e2008a125c3fb07e614c20ccc5850a0d02969d88379016e066409a824b0149046608c8b5285370ce41988c3a852b4034810844f1d490a2e277943c82330ce41978b44814b04641bc80a51d22066409c806722d5093e299824f0836100c733424f9cb2103c82040d581aa4a2a11ac5472519075e0db8c728147028c0db8afc814729ec6028a7b098a028c625814d065e29ec5c38ebb0756419c26f8743181a32d46648bd51ef61d3c3958c2f067e364c18140a3898a301412785151896075c2c68ebb199230341d4856d20ce09f49d98bd5198e048c11a8563014630ba127c515095613146028c4b07a2089a114c4c518e61ef466340498452142c14a859c80430124010423d8f82507a114c28b05421342108c5b3094216b20e7d41f287106fe3cd81a6833f00541fa419789de12e20b2c56923bd055e57e8b010cd62ba2095c1bf154219b457541118a3e2b9a016c32d056a))))) (q (q (q (ReplayFast.packedGroup 6 0x83a151c2a306b641d4126908886b70a6c12c906c8547417c821827b20a10a8615082a3194d07e67a6817103f2390c78380670fd50d5e0b88f4c84c3401c80982611c850a2699388d7236e0f043e1425384a6413472a82892079094e12980b304c241a2129ce6304a639c215ec2bd20a10d360b88f6c85f311cc2bf834c85ef01e417b42c985f20cfa0c8c6c503210af683682611ce9075e7b481711ce906660eb8afc82b30564126827d1cb50566821829f1cd102a615e824d0591027e1ad8cbf024a0d5c04f815906de17141b9856d1d2202a45e28ba715462f3c5ce836d03310d5e8c88f7b06ae0c72054c125013e0dbc1b981590b8a0a74054436b89ea008a054ca9116d62cd45c28b2306d6066204fd191013e02a404385310a9a0c741a04125824a31a21b9c1250a7e31a21b7ccbb06b615b40928c69197e1efc98c8375077a2bcc1cb812b18890ca608a8ed6824b0494194436788fa008a1adcb87240a0ca463443578a9a14c21aac1b306690d1e1aa8347053e0a6c7234355a00e390c152901e869f437c34a434996a206dc54a43479c7e06cc805433580ea008c27d817106633d9c14f8f5c865f05c47b9432d80f60aa47394329836e2bca18ec56d024506860d0906f1cf20984829431385360a9473c4311a1120a7c742430f85360a9473a42af853e423a14ac29f053241620d0c1a1208e09f472f41a1853e0aba0afc2950342057a181cc7907b22ed43368385194d0bee5c98b950f3e2d4a0f9d01f200e096480941d180da0742002c1f30009053e36a814e820f185c365826881fb04641a1810702260bec751838701f90bee08681131c8503f607e8ed285ef03f40898df485eb083407c42f39cc2093473742b5a0aa41c41308e7a855f39b41268e7884d30abc8af82b484cf09a413582671e9109a675b82691d710bc600a918a85df27fc1518ae885d70ffc01142e980ce121216dc1b707e90b6665d82a917050b4e1698a7a8397072c54b42d385522852115c22b227906ee149849f037614da14bc27b04b2414a116c589061d070e16981c3141608b451441c383860a5c58e42d396a2070c53d42cf81da4a72165c37d24550b267f7820d1f610af67f6820d1f490ae620084a8856b100425342b388024532157c40107d102ce20f80b2855318e405942a5884202ca151c49101650a8624e80b2853f106c059429b883202ca14cc42501650a3e28d80b28513104c059427d881e02ca13dc40d016509ce20580b284c310240594259880e02ca129c4050165093620180b28367109c05941a9835206ca124c37f0639040e2c78102848b10641f3423780660a62116c28f090508768de80da841703ec53141fd873e0a8a0fcc16902fa3d320f2c56d221a010485f4177882e02ca009c0130b3a0a34281417582ee05d4557410f8a4202ca07bc10f1dca03dc739410f821e37da085c10b0989051611b837307320d9a095c12b01e6078a095c3d10a7614fc2b68e910f7a1efc0a287bf0f7a14fc2b68e91240a0eac0954145998e2f5465381e5197504ae17c874302561cac5e6829d170504ae34a802f028a0a7407140f3836a3cb41e88eef05fa236c3ed80f3025501e603c80b283d71584157412b947e04fc5384111825604420f4c02308fa1baa0e8c625039f11a41ff41c794a60cd451f41c3854a0aa41478bee8033004400c8088836740cc365901e83630e5c1a040e181c210f405941ab891e02ca0d4c6d90d92408a0d1cc2f066a31ca0d0c45126dd064673b817b1e41062e602820b0241056e006801105de058207dc0fb0ad6056a0a2c2e9176e1ef45eb410b8d7e1e64a10831f021605143cc839d21ed051635f879928420c7c06d8145038505e6786817b1c9905b628a8c6082d72a04541879f14a5046614d811880f701ec059415f852a3a842268ea2804710e401180b282b71d6418f81170d7e056c0d181c682b7462c18f40eb87a602ca02ac4430b121aec1ef81f7090e03ac27f4021816e0154122802104b9056690080da816705640598c4e82b3005442a40b3888202cc42a8ebb17f2419c1438bc2829f1b6485340d1802a06f2066c56d221a067479b8061236d023e06683af213a023c1d781250561023e51f80cd075e06d424f808f029e43f45d5828917b903360ac80cd147e00540da849e819b056400a849f185e30cc1d7920520ce14fc61a80cd184a06645ee80d108cd05661d7856d052605645d58e91038228fa0acc293054230ba0a9cc2f198e1c0465a413d860a070a08bc1c3060a16d408b84c5027a1eec00a84bc827b070c08b84c501b60c7c1fb83771e7a191428882890b35045e16b81b5063d042e06d83ea81330264067409f8732027c1ab83b7010e05e207cc0f91725035e1cc8087039d027e043839901be05b2046cb030f362c02043c399010e027c3cc808d077a0c4c06b409f827a0f2c04f40ed8b9a140206bc3572005027e09e8815013a3cb409883990d860ca422e853f079248cc456809f01ae331a04fc45d073204f4919853f01a23aec0438725022e11c4076809f0215034609e839924663aec0438725115a05640a98c2f158a14fc22e920501a2027c076415987321e6487b40e5891a039209ec13d02a7021c1cc86c30626064209ec13d115a036c1794145845a131209ec1f9010e1e2409e831302bd04f604387890719) (ReplayFast.packedGroup 6 0x4440db8302864f094c13e829f207d043615c925727d902360868223041a38f2037c08d00dd00ae015806e81a30344037416582ca01ba144c28900dd0496092806e813f027c037431d863a01ba115c22b00dd0c8e191806e845b08b4037405580aa01ba095c12b00dd07960f2806e858f0b1c037431fa2de01ba074c0e900dd0336066806e80bf017c0374027804e01ba06ac0d500dd0bb6176806e849f093c0374235846a01ba108c21100dd0aae155806e86370f3403741fb83f601ba080c10100dd0816102806e863348140374317894601ba183c3ad00dd0c16235806e83ef07dc03742ff9f0601ba012c02500dd0bf67c9806e85f70c6c03742f1a13a01ba170c71700dd0b767c8806e85b73cb4037416f82de01ba16bcfad00dd0b3698c806e8587444c03742bda4ce01ba157cc8500dd0ab68fa806e8543494c0374299902a01ba148d16100dd0a3e833806e850b3f0c0374281a21a01ba13ccec300dd09ce8de806e84d71c8c037426388c201ba12dd11100dd09262c3806e8483169c037423d8a4a01ba11cc52b00dd086e294806e842b1624037420f8ace01ba104c7b900dd080e3d9806e84031ebc03741f58b1a01ba0f5c7bf00dd07363de806e838b1edc03741c38b6201ba0dec5ad00dd06ae2d5806e833f16a4037418b8ada01ba0c4c56900dd05ae03790671551059e12b90ad0b8105661a28332829b11ec1a281a88287053c2ec9090827f0d941c9413da33201ba09dc13b027a39ec14d8e8a827b0a94157413ba0c639840d99054826b09ec4448e7a819f155c0678142822f01bc00087990785042e89e806e81fb43ec03740f78a7601ba079cf5b1ec209647b340c1a32201ba05fc2a1017e299a05bd10300df02dc07e811700de030205bc1350746045c07b80f3063e0c1405b810b010e1b0c3c783d505860924879903706c204ec39d85911f820c9c18b91a4827703cc1828117075e01bc2628013236214bc1008f6f052213ac284410b826a045c037810b01e60c1418f85bf04c604ec38e83af0a5e080484f413b81e60c7c87980f6826b045c07b806f01e60c7c1828135067e43cc195413581ee0e748688341022f045c03785b70869045e07e80f701e60c7c1d38116825f05a478f411787320c14037823c818303040e640f780de131421a829d0821030603780f3060a1f02052c24127ea38c2037c0a50f3203cc18f80fd01ee01bc1b885d680df10d4208806f01e60c7c14280c0821b38b410b8f8881ef01bc07e80a50f3250e2052c0fd0eea03f4079831f0a7e15f405286bf022e03dc8f180f3063e0efc8798410814b01bc35f811701fa03dc21480f3063e14fc17083db0afa478c052841081ef01bc21481c500de03f446488d50ffe03cc18f819f23f205240a0826b018303041ea406f81e603f418f808707aa01bc21a8285082101be03780f7115a03f207bc1c501e60c7c07e839727fa1e64009808707aa0e441fa80f701e60c7c2c28e91016e43cc2a3878f023e092492d83bf07b6069c3b1853d11920c649d040fd837a004c16d40f781e604f2007c00f001a00fc21540f385e216d2046c0db01e2078c147856d240a3cb4086801501e2022c04686530396000473f8531099a0dac07b408d811a2bf206dc57901b603c487d844a81b700543de918a81a3124c46b40bf83560a8453d40af85f6000204ec29904e605dc729406f80de0b6c3ba81bc813701b4011406f970e1dd417f405d863e3cb409f8a71063e026c533920100ba0c7c84e8a7b1e5a04d400a856d004a078c4ff8a81029603cc2c183950f36291c037872504121e0a02ec31f213a29ec40a809d1e5a04c400a810f01d606ac0f588d9100227fc18f909d14f606ac02e8149115a291a02ec31f2402026c84e8a7b102a02740a080c715021e6c02e91f9060e28cc34d90ff143d026e18f92051505013e0108049809206dc5294049802627fa010d1850027004c010802b805642cc2bb8015009221f4406819d015e096c50c4049804246dc05f9111004100ae05c9283009e174c08f83530d32010410d4021802600ac155809b00560aac09d837b101a005401080488137026c0c5404994324674156402b8056012205ec17f1c9207fc0b88f50816b088c07140498042005487e8a188077056415e40399c7e05ec782402d868a0d1a015c0130ada0b741d6880d033a04841c3812f2515004e068802121fa004a010c0b5002a0bfc00a90f304f2036c748804902621564262803b0472301416b802b0a0a13a427383890042059a015c049098a00ec87e80b701b609e4879801505ae00842768203067a08e4098802b007202f42ad85170b721c041b6802d1fce198c0c440bd8f3e0a3425d40398ae21e7c2b7402b80720a3401540b586fe00541d6906701fa28541bf83ad002a03f488180ad017a15b40ce821b075212fc833814d016a290c1468a26829b085452b40b5a0ce0dfc1d6801501fa440c05680bd0ada067410d83a9097e02d41d881c3220e05aa05ad06706fe0eb400a80fd091212fc05a81e3029a0d8c0fa82fd145102d6833837f075a005407e91030b1a15b40ce820f015a02f425f80b5251648c4140828d14650a0607e848914520b3414042fd85fa4f6427b8f7b145d0b362b6817100f6085c012836303c5083e1c382cd0359007682f801d2111014610b80511faa)) (q (ReplayFast.packedGroup 6 0x3ac436c8244800f03c4043808d0e3a07341a2847b204240c480b8ed50db2001a046d09520f6428c2678eec810f1bec144808702360c04147819b01f2127c00582252445021e93286fb0512054c24f808702c6488c36c812e810f054c2af80f9054e0a4c0e280871aba46bc0f7800b044a08348004053855e08e438e821b023e04740d285c5011a054c24f810702fe014c0ff823101f1041e08e811f033e090402291a5013e075c0a58d4b019e1b2c23b8f76811b05ec0b88f2b1ef201148d24053885a08e40d2811d055e1c740e280f1011a05dc84a907b2152014c08341ff865e07fc0bd8f26811b047408f8239055e4fe407c8341010e01ac04641a5855e1c747478153038a047473a86d90d963a14746817781be46b2059ccbb196a331c66484ab034e089c61788ad189500ee059803a82272a0c0da8b02816702cc114830f062102ce114816504aa08fc10780b31cea05dc740819f022608a473a81771d021d1470a81a51bf211f43748652834b031c0d2927d15de03ac08e8a66816708a4059829f0476420212acce5053e370a11fc10b0e8a05940e8823f1cea38546fc927d034a0474177423f821608a414f823b8e8a075a114ce5b20a20a5411d905f0e8a08a211dce5b03664142114cf5f02e2396a097c12f1ed107b60f6827b05363c420f6cf1b049a3c5209ac1ed026a39bc0d9907083f3090417e41eda0f2423c1269062839f189416b8443116e51ba0b5c2b502b70bcc14f827d2091054673482471c4903ee1068e2481b312c4074402d88f600b2056c11f023a02440569265099a134c011806d07b902b608e80230a6203ec3a8846880e3134c10d871d28221d6407d91e90ed64d1c078809f014608a202bc057094a121202bc00d01ba015c03880ad0ca60a8c16d832a815b067c3cc800109ea01c40cf8799000201f40cf87990002036423a82cb051501c606c8241033e1e6400080710aa204a4266828b090101c606c819f0f32000492d84f503f1015e00680d900e2015c0698009033e1e6400081f900fb073c1fc84f5096214c2038c1151f2a097202bc01103d9003602b807d00e20c9c00680c102ce08ec0a8407180fa015c060819f0f32000405680710326056a056c00d00ae451403e81f8801b02b4006807d00ae03040cf8799000205ac0c981f98ca6008a0c9c4fb226a14c426684f482d701f4060819f02b749942a98694816f05f46ff40ad807e0104140407d80ae030437186df00fa02dc11e802300c602b40118485022a0d4c0a8d1db004502de03e86e300ae008c05b815b23b5046e77e86ef00820e840a88192816f015c371807d225a008a056c59f1e6e0a0203ec0c1033e015c038820904764b4c27d85310aa604dc2a04057815a015c0f582090f3203040cf86e30dbe01f40b5811b047a0a3c8f680b705264a1418e40b7816e07e414d824d20ed07e6823827b20c105ae08d81b70052144c55b828702d5046e000809988d20fe4136407d815a015c10486e30182067c3cc80010a62026403e802281331e6400080c100ae1b7c05685310482046c08a80610131077e19e8f1c82bb09ec7ae409985020264215411b823600fc174808880fb047406c84f5039e12c403e92d2815b015c36f82090dc607ac0608241033e1e6400080ad02ba008c0ef927d037201b412f853083bf015c37180c10f3200040cf824103d61b7c10480ad02ba008c0ef8531118a13347bd84f503f208cc0b9802c84673844707829b1c2507e613f817100f2099c51941df80ae07ac37180c10f3200040cf82410dbe0824056815d004608f427783fb088e063444581bb03b60d541a641db9d120c4c72f415d80821fac34382e8815b02b411e815c837349f41fc81ce82bb067415582810aa608cc0dc9415037605747918f17053e381a0aec17b02d23862056c2810aa64fc4969941505d5015e0ae828f015a03040ae8327004609d40b380f1048249b434a8693057a07342f3860503b612148dc926504ca07e402b80c91dca3d9c83588470fe6087c409823f04de3fca02bc255049a3d8c7d88ee302e6211c01e90150fde1fcc10f9115102602a47f781df00ae0b141644255a0823d7476f88470fe6087c40980a904de3fb20fcc1f904f60a6c7ac8edb034a1b6457e41f981e2032411281f91dba3d6c81e81a50c22473410f8fea83f309647b08ee1034a072a0edc02323b20d3a0aec0ad0ca6022c01140b7a11a0a5c83740ad815a0fe42e0876f01820ff4120819f0f32000405b825f033902de29880c0815b0304120819f0f32000405686950ede0cd434a819d07164d1c17c9238815b0a3c05f81db0ca60304120819f0f32000405b80ad06fe06740e7825505f20cb43e1815d118a11b42f482f706c105761fd8591031a0cfc0ae81f8865b067c3b4846f09c20bdc53d832d06c2231403984f9058215021b0c27f0aca28120e7c06d039d076e060819f0f3200040ed8335866a09b6136811c86b73d9c0b48f1c866b03640e7426d80ce11b4044846904d9076e04580bf2836194c06081db066a0b4c0da81ca866b0cd473941db817e07340e286530182090446283ff00da11140ed84870cb61a3c30282d10aca0bdc5024353802207921a7c28f069d0cf678c82591e250c9e371865284a7092410784d6813b094c04e8253064e395c1268e64866710c41e7811c8657) (ReplayFast.packedGroup 6 0x451f836d002608e4045823d0ca60b4c53d8e130f36484c14182ff14cd00d6000823d03c600f411e82390e56004c0da81c115ae00d4566403d8002004c0894035872e0dd4037803183d60ef2007c7431c9d002e03d80791429001e01881f2800300040fc8007237e000411c811701b20d72003c239022e000410784a500fa0d72000c1f9047a08e417e800d00020ccc46284a508fa03742af86e700ae081438a90ad02b20d22000c00104720bf4006823d041e001c32982a30046006400784c70112476c08a806501aa03cc005904f20d63b947f984531ef60a3c0cd80c880170b640a581ca800f08e401e82fd03d6000411c800d000e3dec01a93f9068a11ec08a803f1f56032480390211fbe3b4c2299012800f0bf40f580010472003411e80230dce006401f91db000e0354077812502960a3c546400184720bf4006823d00020abc0f5800b00ae487c23e93e2801708e417e800103d6194c0118045007e02240328115001a0a8c157823d041e3dec147819b008e038c00581d901520aa45ea4001808a08e417e805900020454044806700a60aec32940538112019c7bd834508f600c2000c23905fa003411e811d00020ccc23e80ad00a500060118f7b04720d1423d800080b302c402240538dce015a022c239007b047c00784c6807308940544035868a11ec13040078472083c6a2800701e500c6018824d0536405200ecf8f201e0bd47ee4001803a0ccc312823d0ca217f40004031a01609ec80240018002000c29882490316070a00ec01d049a0a7c720401d9c7e09f4802400180061e640cf8001023a0744001811d21f200ec00e8031049a09f472e86570c2e00e471181c90bea194c1dd820903d6068407c8293044208341468e3f1c6600d49a586f102b500e69fc811e8063047408f90f9007600e48228e5300624fe47cf403181e200c4111824706162064132806b1fd100e608f90f9007617cc14f844d1cd6194c104871d034200e42d281511c4a051c01e88a3114a445c3ec83e103c21c041b48ec917ad00e63138e3527f203ec07c401d803a014c2af83670239007635f8003003a011432982a30abe00e4033921f00b24262022c01d0006014c151855f00ce487c02280598f32067c000857e80a71afc0018652808b1b6c0a140398dae422200ec6d500063f1c367801d00c613b41ad401d803a0044017c03f03c900760018088800f019c2bf921e8007143c11c821b0006001c0408433003a00bc157834508f61b3c36a901e805f1c7401786cf0daa4232017c55f0d3601d407c808f066e00bc2e28319093e00e43cc80450cd619b43808c9d1d922f2a022cccb197a32dc8fc814b02661ff446d40398abe1afc06b81431aba46bc36881ef0bd100be07c82a7052500760038433085e086c11c801d0dda1e6410481eb0e3a0d1423d802f011e00de078900f204a40d480c8245099e0ca4753402f813e00bc63081b700262bba017c1a718f206dc0098b00803b30bc00e8337171d007611c821b00360abc0a9871d000600741a0839721ee143c3cc81c501650076078900f204a00742268f9b194e3b24021401b80260662003c0070006086c08f811d0072006c022819500b6062c04f828f0172066c01786d5006e032415780b4805f08e40098071226e054c07181110296088c7a1401b800e000c10d802f0072047408f80030436006c36a80368037000c36a82af023a047c0038003032211f4011818327f205dc00d82c705ba038a01cc0070006086c01c802f05b60d140294039823a047c0038003043608e4022819500b6062c04f828f0172004c01c8071226e054c088814b1c3100e636a8cdf0da61b1473e80391ced014e36a80b71c8500e61208477019d00be078809f05b6499414785d301460c0a003c11d023e001c35f8003043608e4078802f046e014c161847b02e200e47a5804500b5014e08e811f068a0d0415781eb072e1ba41de8183032a05ec38e8f171e02085c07c402f823a047c0178037868a11ec01b804500b60d5a01bc17b030e3c1a003c007005f07ac161847f06810076226810c800f047408f821b04720d14003804500b6027c00e871d08f6004c7068e4d0296127a003c01d068a001a00ec20923d1001e11c871d000e0484158400782f205f47034003831603f401b801d047213b4001811f06fa04a40ca811d051e062c017824100a61f0c3a98557000e0cfc1d1880b0cbe037c0494007847200dc001811f023a0904276837d0252062c00e802f00a61f0c3a9855708ee086c022805b03ae001c16a86cb0345007600180f703d60d1400e403785b6000c1a2817e805f499411c8003023e047485682af043647a405c8301041201c4083812101be05d200ec47b000f047c05e811c800703c4217843300060abc856834508f63b3c8109017201a40c47cc86d9099e043476a811502bd000e11c8433000610bc38e808d00fe020410d801d211241d47758059005e1afc36d8007029d00be84480f901e2054c13486ed0c16186c30f820303d600bc800834501da191c062401d8e3a023407c822500160a3c02140078482067c0034003822a1c7404380f901e2046c844905f003a3abc01b85f7056620dc878885b05720a74001411b81f208bc10c811b02a6157c36c81831fe9046e37386ed030607ac1a28fe4810f03c484a90a320ca))) (q (q (ReplayFast.packedGroup 6 0x8540138211086610bc3e190ad0ea20d2c12b876f24da1a4c076801b0017002c000401b8002020410a826b0a9a11ec1a2801b003e06a42a5921d04ee09c40c1926b01ce0c3418f9133012a0132013c1cd00430d2c000854d042a062c147802702461a540014019836e090c00c90df014e0e0c93292b1057a1d44000818b004a1afc0108167021608542a6813906fa46c40678129024e196c34985fd01da00b408a836a805b00042a683ab000e46e454b81fd27c2007a010c18b0216005c00040198002062c35f83ab0d2a0a4400bc0030017153418e4007823a000422a82848003001c329800b002e03dc0008115057500060608017003200040f24017800e194c00b86e101ed005e08e811f01220304000800700ca194c10e85bd00160684007825100be465494281eb031a0ac2005c1170182001c3298625094a3bfc23e85fd0dd2067c0e840078016001c08e802308fa098c0164007800e0302005c0c10016001e07b819f022e00840078007013200f2003c0c101ee067c08b800f013205a40b980c101ee067c00c8021001e000401880070082480c10f82e701aa0c841478017001a00d41518fe10c12038c0f586e706862d4c0ea81b701862a22005c0c100420004032800b023a008c23e803902e201140b4802d040a014c7398e031d0e40dc36581db02a622b4171924b00a22e3a029c0c1004200b4a0d8065040a002c0b4804502e2008c08e847d0002072c0a4805b012e37fc364805280b70a6c36c8dfd00a7312c81b833b02a6076a016c11d00b60c7401640398046047423e811f0182003c0f486e700a6067c0068463000a00e2032c0c1049248ea01bc0370035018618e800280b7018404d4029860a0054042818b00b6019401190f90051016e27d81b8807f003c060401f868a0292002c075042a0624887800500ce00fc044842f0379001603c8075088606240708001000a14c408b84ee800b01d41f8834b00ea01e407080010496007c035821302ca06241708443042a001403b80e900e607ac34580a106860d1450c913b0dee0b041cf93c300b60ada03cc18902ca01d410a86250bfa3bfc0de407583ee05948e2807480ef0b4404186d90b5d01d617f8189221e0e1c011407380ee29ea00fc0750c6601e492583090fce0e7c10a818902ca06f400f81d3038601cc0f58145039a0ed426580e480e701d40398079020a0d1200fc1650c06173403a807900f601cc035807f003e00440f3807d01d204a416d8185068901fe0008189221e01d403d8073088602ac453807d032e03a203ec499017608c415f407b839e3ccc2fe816480f301e403a863302ca17f477f813c80f301ac038818900ea01cc887803f07da04f2038c47900e238841188f9680eb0bfc0c181f680e3088c1128e4680df10dc04e406d8f3203da035c16525d2096a034c09f03c5019606680410b3e1a1c93e4063896612bc298405b89e2058202bc23d04a5011e0f8800301c100ce070821b004611f402b804700663d740b88e5880af015c72c817b1e29015e011847d006501460418e2a8067038410d811f004631b4001806d01e2062c05c828f06fa00cc09882db033a49941a2847b06b23bdc096849a806700cc6718f7d1c0500ce0198057008e016c02881711ee9016e0b88f4680af3c0c0288f28806f437c02d80630026049423d811f068a1afc02b871d00ca10bc1588433006d019638e806502da0a4c81540658e3a06dc577849f0a2a40aa031c01300c646140e3406383160164009828121be016c0f183450e3a06ec27680f51d4e46c40848f55029627fa02dc18b0049016611c810a80af0854135405383d61baa023c4ed002646c2022c173068d00f60798045007a3d62022c29b049a3d8a01ec15d01e500e601c84ee805f08542404021805e008201ac0350bd100be000802e80731d44057402f803200bc8ed4035807202a414d827b1f3d00c60f681de8043008c27d800f800214c2005c23306620a940d98f5a8003002c10782ad04720004010808b001d00860058239041e0a84329400f9ef600b2005c23d0472002c00781b51ef60dd403782c303d600d2007c021001700c411c8001011608f4007800b1ef60d1423d8e4f059e00b2005c03d0016003c11e800114ea1604018850f142a27fc0a583951ef604ac16d8375147e291c0988337072e063c3fc88d50f061e641de403583620ef2007c001047201ec50a400b800208e4005823d000200c411c808b041e00d4029800f008a231c023806919c6064c011404584720004045823d00ae0b3c0228a150672294a02bc0010472022c02c8e8a801f07d4a0d800e80a700d426681f5006208e4000808b047a083c31b8057035e06b41af83a109ea1d0c09a403583ea00c411c8001011608f4029803500ae003e0d783a10686046400740578c6e08e402b82df0045015e31b813a806b08e4000808b047a00d40b4817d00ae0b3c70d80598e8a05aa02bc0451c25014e01882390002022c11e941b008e014c169803502fa0112029c20f0599011e11c820f059a194a022ce8b1c8e0c543a1403d80022a0a01ac2390002022c11e8e03059e3822018c239000208f4005803514ea0c9450a8a831ef6004c11e800114ea143c4ff8a3f036e052c19b8a5305b60dd41cb813109a604dc0c7816f0ff21fec54087ff1196050406380311ef6) (ReplayFast.packedGroup 4 0x85400580010a6206240e187c325621a1c00940058002001450a401d80160c6a00dc1890301005e0c48350800f005c08084430312085407480070eaa004a00cc4b30025005e259806f0027086c221946f0046040c3294011801a00ea005c2f100130004027400789b206aa001c21b005100060c58001042a000c2a681c3037a001c3718060800f08540de800900021534003801101020df408f4009842a0004069844726b20472003c003042a070c0de80010a9a002400580068013002400981150006085400081c303d61afc2a6831d006d004e000811d08ea10e2004c0010a9a00240018215038607ac0de8273069609ac8e58013000e00bc373842f07e2047c00b91ed0246011c103847b068a00cc00f801d01f2409472680ff1fcd005e06586850cfa04fa009c215000600042a681c3037a002e36f80608007002c00182bd0041002e000821b05da0fbc0fd822b0646093c11a806f1d9608b406f808102aa47f2001c0f70696085400080270f8608448568013002e002c001834500860b9403840178026047406f8027042a08441a580010a9a0c743e190ad0002000c12b91b905ca05345c74013804e1f0c8568017171e0d2c0098b1700322d4a00bc001042a009c108801b1166005a00dc215004e08443e180010036082c001401b8002)) (q (ReplayFast.packedGroup 3 0x36c00a831916022c0c0d38227158a22b4566400d836a001610a80010032003400f81cd031600941358004803f085418b82150032081410a8001001a0bec10d8004801b085400c8205001a00fa002ca75001600040028019003e29ec5408a7100ba06fc51f400d8016000400c8005017e299c006823d14e20174075871d0a6e414a006c215062e0004002800d0042008c01d805714e1008e000800b000a299c0118a7a804300040058005001a299c53d8021004719ac54040218002001453380eb021e416200fc00115060c6400cc0010091000e000800b0005005e00085310886062400b84ef076601549cc80188027) (q (ReplayFast.packedGroup 2 0xac09e801b09de0ecc00b806300260b6c14c81dd000d003600c8005001a2bbc00a81c118c10066002810b01fa003428780690032007400f8201038231ea00fc00b000a1f0c8c1800b000a0344025401d80d2042c287800d003212ac3bd8227003a0e0c00f830718760704002401fa306001200cc0050956) (ReplayFast.packedGroup 1 0x1b40c5800100b208540008279001e06f2000c215037a0034012800701fa000c004800b000a036c0008011036a055a000c0010115001e01281170886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31136 : (runProg 6 (evenMask 217) (s31136,get4 s31136 0) p31136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7618,(R u1 Z3 1)⟩,⟨Z979,Z4782,Z979,Z979⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6757,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z3759,(R Z7798 u104 104),Z180⟩,⟨(R Z1198 u88 88),(R (R Z4901 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5757,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2771,Z6864,Z2771,Z2771⟩⟩,⟨⟨(R u24 Z363 24),Z4044,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1380,(R (R Z5310 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2235,Z6076,Z2235,Z2235⟩,⟨Z2965,(R Z7217 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z579 12),Z4527,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1535 93),(R Z5404 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6448,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3229,Z7492,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R Z7707 u104 104),(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),Z4811,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z5620,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6795,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3813,Z7833,Z270⟩,⟨(R u24 Z1216 24),Z5213,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2052 u39 39),Z5801,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2809,(R Z6982 u98 98),Z2809,Z2809⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5331 u84 84),Z1409,Z1409⟩,⟨(R u12 Z2257 12),Z6160,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2997,(R Z7268 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4578 u60 60) u124 124),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1591 93),Z5427,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2454 16),(R Z6544 u98 98),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3272,(R (R Z7523 u98 98) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7735 u98 98),(R u65 Z63 65)⟩,⟨Z1091,Z4837,Z1091,Z1091⟩,⟨(R u45 Z1880 45),Z5667,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2652 u60 60),Z6830,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z292,Z3857,Z292,Z292⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z5863 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2841,Z7086,Z2841,Z2841⟩⟩,⟨⟨Z505,(R Z4288 u84 84),Z505,Z505⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5357 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z6252,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z7316,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z4662 u60 60) u124 124),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5469,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),(R Z6608 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3311 u124 124),(R Z7542 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R Z7756 u98 98),(R u65 Z115 65)⟩,⟨Z1146,Z4869,Z1146,Z1146⟩,⟨Z1950,(R (R Z5735 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2731,(R Z6846 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z340,Z3984,Z340,Z340⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨Z2197,Z6004,Z2197,Z2197⟩,⟨Z2871,(R Z7137 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z560 u76 76),Z4380,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5378 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6380,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,(R Z7362 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z908,(R (R Z4712 u60 60) u124 124),Z908,Z908⟩,⟨Z1737,Z5521,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,Z7581,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z7690 u98 98),(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R Z4787 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R Z2574 u98 98),Z6762,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3767,(R Z7803 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 Z1204 24),(R Z5194 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5768,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2775,Z6871,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z368 16),Z4195,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1388,(R Z5315 u84 84),Z1388,Z1388⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,⟨(R Z2970 u60 60),Z7241,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z4544 u60 60) u124 124),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6508,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,Z7496,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7712,(R u65 Z34 65)⟩,⟨Z1004,Z4815,Z1004,Z1004⟩,⟨Z1838,(R (R Z5635 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6799,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z3821,Z7843,Z276⟩,⟨(R u24 Z1220 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2056,Z5812,Z2056,Z2056⟩,⟨Z2817,Z6991,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5338 u84 84),Z1413,Z1413⟩,⟨Z2273,Z6192,Z2273,Z2273⟩,⟨Z3015,Z7279,Z3015,Z3015⟩⟩,⟨⟨Z767,Z4595,Z767,Z767⟩,⟨(R u93 Z1595 93),Z5439,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2473,(R Z6560 u98 98),Z2473,Z2473⟩,⟨Z3279,(R Z7529 u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7739 u98 98),(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),Z4848,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨Z2666,Z6834,Z2666,Z2666⟩⟩,⟨⟨Z321,Z3873,Z321,Z321⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨Z2160,(R (R Z5870 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u24 Z2847 24),Z7090,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),(R Z5363 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6272,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7328,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4668,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5478 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6624 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u124 124),Z7546,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R Z7769 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z4874,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5740 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z344 103),Z4007,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1350,(R (R Z5282 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2211,Z6020,Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u104 104),Z7157,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4410 u60 60) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1504 29),(R Z5383 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3195,(R Z7372 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4727 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1788 u39 39),Z5532,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,(R Z7588 u98 98),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7696 u98 98),(R u65 Z21 65)⟩,⟨Z992,(R Z4794 u84 84),Z992,Z992⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6771 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z7807 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z1208 24),(R Z5202 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2043,(R (R Z5783 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2782,Z6876,Z2782,Z2782⟩⟩,⟨⟨(R u24 Z372 24),Z4211,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1394,(R Z5320 u84 84),Z1394,Z1394⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z2989,(R Z7248 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4551,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5413 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,Z7513,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7718,(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),Z4822,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1854,Z5648,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3830,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u24 Z1226 24),Z5226,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u109 Z2116 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,Z7028,Z2822,Z2822⟩⟩,⟨⟨Z459,(R Z4253 u84 84),Z459,Z459⟩,⟨(R u12 Z1421 12),(R Z5342 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6208,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z7307,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4611 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5458,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6576,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3294,Z7533,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,(R (R Z7743 u98 98) u104 104),(R u1 Z91 1)⟩,⟨Z1128,Z4855,Z1128,Z1128⟩,⟨Z1940,Z5718,Z1940,Z1940⟩,⟨(R (R Z2678 u84 84) u124 124),Z6838,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨Z2854,(R Z7099 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z550,Z4331,Z550,Z550⟩,⟨(R u29 Z1483 29),(R Z5369 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6288,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7348,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4696,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6640,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z7551,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7774 u104 104),(R u65 Z129 65)⟩,⟨Z1187,(R (R Z4886 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R Z1976 u98 98) u104 104),Z5745,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2754,(R Z6856 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,⟨Z1356,Z5299,Z1356,Z1356⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z7177,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4460 u60 60) u124 124),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6416,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,Z7381,Z3201,Z3201⟩⟩,⟨⟨Z934,Z4769,Z934,Z934⟩,⟨(R u103 Z1797 103),Z5541,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),Z6712,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7605 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7702,(R u65 Z25 65)⟩,⟨(R u24 Z996 24),Z4802,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1830,Z5604,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6776,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7811 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R Z5207 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2047,Z5797,Z2047,Z2047⟩,⟨Z2786,Z6950,Z2786,Z2786⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4219,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1403,(R Z5325 u84 84),Z1403,Z1403⟩,⟨(R u12 Z2249 12),(R Z6140 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2993 u124 124),(R Z7257 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4563,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R Z6536 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3264,Z7517,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7727,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4827,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5658,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z288 78),Z3850,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1286 93),Z5233,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z5854 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2830 103),Z7064,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z495,(R Z4274 u84 84),Z495,Z495⟩,⟨(R u12 Z1430 12),(R Z5348 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2299 45),Z6224,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,(R Z7312 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4619,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R Z1654 u88 88),Z5463,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2491 49),Z6592,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3304,Z7538,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R Z7749 u98 98),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z4859,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z5723,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R Z6842 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3882,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨(R Z2186 u98 98),(R Z5989 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u24 Z2859 24),Z7127,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z556,(R (R Z4359 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5373 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6364 u98 98),Z2329,Z2329⟩,⟨Z3158,(R Z7353 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4703,Z894,Z894⟩,⟨Z1733,(R (R Z5507 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z7556,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3738,Z7785,(R u12 Z159 12)⟩,⟨Z1193,(R (R Z4895 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u103 Z2020 103),(R (R Z5750 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2762,(R Z6860 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4038 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2223,(R Z6064 u98 98),Z2223,Z2223⟩,⟨Z2942,Z7206,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4504 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),(R Z5399 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6432,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3209,Z7389,Z3209,Z3209⟩⟩,⟨⟨Z958,Z4773,Z958,Z958⟩,⟨(R u103 Z1808 103),(R (R Z5548 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6743,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,Z7612,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7625,(R u1 Z4 1)⟩,⟨(R Z983 u84 84),(R Z4784 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,Z5571,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6758,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R Z7800 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1199 u88 88),(R (R Z4902 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5758 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2772,Z6866,Z2772,Z2772⟩⟩,⟨⟨(R u24 Z365 24),Z4047,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1383,(R (R Z5311 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,⟨(R Z2967 u60 60),Z7221,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4535,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2395 45),(R Z6496 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3234,(R Z7493 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7708 u104 104),(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),Z4812,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1835,Z5621,Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z6796 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3816,Z7834,(R Z271 u14 14)⟩,⟨(R u24 Z1217 24),Z5216,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2053 u39 39),(R (R Z5804 u60 60) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2810 u39 39),(R Z6984 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z429,Z4239,Z429,Z429⟩,⟨Z1410,(R Z5334 u84 84),Z1410,Z1410⟩,⟨(R u12 Z2260 12),Z6168,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2998 u124 124),(R Z7269 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4579 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1592 93),Z5432,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2455 16),(R Z6548 u98 98),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3273,(R Z7524 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7736 u98 98),(R u65 Z64 65)⟩,⟨Z1095,Z4838,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5677 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2653 u60 60),(R Z6831 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u78 Z293 78),Z3861,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1304,Z5243,Z1304,Z1304⟩,⟨Z2157,(R (R Z5866 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2843,(R Z7087 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z509 u76 76),(R Z4297 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5358 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R Z6256 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z7317,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R Z4663 u60 60) u124 124),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1659,(R (R Z5470 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2499 49),(R Z6612 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3312 u124 124),(R Z7543 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7757 u98 98),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z4870,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z5737,Z1960,Z1960⟩,⟨Z2734,(R Z6848 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),(R Z3988 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨Z2877,Z7139,Z2877,Z2877⟩⟩,⟨⟨(R Z561 u76 76),Z4384,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z7364,Z3181,Z3181⟩⟩,⟨⟨Z926,Z4715,Z926,Z926⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7691 u98 98),(R u1 Z18 1)⟩,⟨Z988,(R Z4788 u84 84),Z988,Z988⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨Z2575,Z6763,Z2575,Z2575⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3769,(R Z7804 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u24 Z1205 24),(R Z5196 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2029 103),(R (R Z5771 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2776,Z6872,Z2776,Z2776⟩⟩,⟨⟨(R u24 Z369 24),Z4196,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1389,(R Z5316 u84 84),Z1389,Z1389⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨(R Z2972 u60 60),Z7243,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4547,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1557 29),(R Z5410 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6512,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,Z7497,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7715,Z35⟩,⟨Z1005,Z4816,Z1005,Z1005⟩,⟨Z1840,Z5638,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,Z3823,Z7844,Z277⟩,⟨(R u24 Z1221 24),Z5220,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2084 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),(R Z7009 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5339 u84 84),Z1414,Z1414⟩,⟨Z2279,(R Z6196 u98 98),Z2279,Z2279⟩,⟨Z3018,Z7284,Z3018,Z3018⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4603,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1606,(R (R Z5440 u60 60) u124 124),Z1606,Z1606⟩,⟨(R Z2482 u104 104),(R Z6564 u98 98),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3280,(R Z7530 u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7740 u98 98),Z88⟩,⟨Z1114,Z4850,Z1114,Z1114⟩,⟨Z1930,(R (R Z5702 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2675 u124 124),Z6835,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3874,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1323,Z5249,Z1323,Z1323⟩,⟨Z2162,(R (R Z5872 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u24 Z2850 24),Z7091,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4308 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1472 29),(R Z5364 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6276,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,(R Z7343 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5491 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6628 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u124 124),Z7547,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7770 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),Z4875,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5742,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2748,Z6852,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z345 103),Z4008,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u104 104),Z7158,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4411 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R Z5384 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6400,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3197,(R Z7373 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4728 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7589 u98 98) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7697 u104 104),(R u65 Z22 65)⟩,⟨Z993,(R Z4795 u84 84),Z993,Z993⟩,⟨Z1827,(R (R Z5595 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z7808 u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),(R Z5203 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4212,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1395,(R Z5322 u84 84),Z1395,Z1395⟩,⟨Z2244,Z6128,Z2244,Z2244⟩,⟨Z2990,(R (R Z7249 u98 98) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4552,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6525,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,(R Z7514 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7719,(R u1 Z39 1)⟩,⟨Z1009,(R (R Z4823 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1864,(R (R Z5650 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z6808 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z3843,Z285,Z285⟩,⟨(R u24 Z1227 24),Z5230,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u109 Z2121 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z7029,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4254 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1424,(R Z5345 u84 84),Z1424,Z1424⟩,⟨(R (R Z2293 u76 76) u124 124),Z6212,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3025,Z7309,Z3025,Z3025⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4612 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u104 104),Z6580,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3298,Z7534,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R (R Z7745 u98 98) u104 104),(R u1 Z92 1)⟩,⟨Z1138,(R (R Z4856 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1941,Z5719,Z1941,Z1941⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6839 u98 98),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3878,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1333,Z5262,Z1333,Z1333⟩,⟨Z2178,Z5976,Z2178,Z2178⟩,⟨(R u24 Z2855 24),(R Z7120 u104 104),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6292,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7349,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5500 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6644,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,Z7552,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7776,(R u65 Z130 65)⟩,⟨Z1190,Z4888,Z1190,Z1190⟩,⟨(R u103 Z2015 103),(R (R Z5747 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2756,(R Z6857 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u24 Z356 24),Z4023,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1357,(R (R Z5300 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2220,Z6048,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z7187,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4471,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1528 93),(R Z5388 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6420 u104 104),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3206,Z7383,Z3206,Z3206⟩⟩,⟨⟨Z936,Z4770,Z936,Z936⟩,⟨(R u103 Z1798 103),Z5542,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),(R Z6723 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3388,(R Z7606 u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,Z7704,(R u65 Z26 65)⟩,⟨Z997,Z4804,Z997,Z997⟩,⟨Z1831,(R (R Z5605 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6777,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3800,Z7822,(R Z244 u77 77)⟩,⟨(R u24 Z1213 24),Z5208,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2048,Z5798,Z2048,Z2048⟩,⟨Z2787,(R Z6951 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4220,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1406,(R Z5328 u84 84),Z1406,Z1406⟩,⟨(R u12 Z2251 12),Z6144,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2994 u124 124),Z7259,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4564,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1582 93),Z5421,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R Z6540 u98 98) u104 104),Z2435,Z2435⟩,⟨Z3266,Z7519,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7731,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4829,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),(R (R Z5660 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2649 u60 60),Z6812,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u93 Z1287 93),Z5234,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z5857 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u103 Z2833 103),Z7082,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4276 u84 84),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1440,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6232,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z7313,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z785 16),Z4620,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1655 u80 80),Z5464,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6596,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,(R Z7539 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R Z7751 u98 98),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z4864,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,Z5724,Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R Z6843 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1342,Z5267,Z1342,Z1342⟩,⟨(R Z2187 u98 98),(R Z5992 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u24 Z2860 24),(R Z7128 u98 98),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z557,(R (R Z4360 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z5375 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,(R (R Z7354 u98 98) u104 104),Z3169,Z3169⟩⟩,⟨⟨Z905,Z4707,Z905,Z905⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6664,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7559,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3739,Z7788,(R u12 Z161 12)⟩,⟨(R Z1195 u88 88),(R (R Z4898 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5751 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2763,(R Z6861 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z360,(R (R Z4039 u60 60) u124 124),Z360,Z360⟩,⟨Z1368,Z5306,Z1368,Z1368⟩,⟨Z2224,Z6065,Z2224,Z2224⟩,⟨Z2946,(R Z7207 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4516,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7390,Z3211,Z3211⟩⟩,⟨⟨Z959,Z4775,Z959,Z959⟩,⟨(R u103 Z1809 103),Z5552,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z6753,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,Z7615,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z7688 u98 98),(R u1 Z6 1)⟩,⟨(R Z984 u84 84),(R Z4785 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z5577,Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6759,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3763,(R Z7801 u104 104),(R Z189 u76 76)⟩,⟨(R u24 Z1202 24),Z4903,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5759,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2773,Z6869,Z2773,Z2773⟩⟩,⟨⟨Z366,Z4048,Z366,Z366⟩,⟨Z1384,(R Z5313 u84 84),Z1384,Z1384⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨(R Z2968 u60 60),(R Z7238 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4542 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1553,(R Z5406 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6500,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3235,Z7494,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7709 u104 104),(R u65 Z31 65)⟩,⟨(R u24 Z1002 24),Z4813,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1836,(R (R Z5622 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3817,Z7835,(R Z273 u14 14)⟩,⟨(R u24 Z1218 24),Z5217,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2054 u39 39),(R (R Z5808 u60 60) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2812 u39 39),Z6987,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4243 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5335 u84 84),Z1411,Z1411⟩,⟨Z2269,Z6180,Z2269,Z2269⟩,⟨Z2999,Z7275,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4580 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2456,(R Z6552 u98 98),Z2456,Z2456⟩,⟨Z3274,(R Z7525 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7737 u98 98),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),Z4840,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5695 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2654 u60 60),Z6832,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1307,(R (R Z5244 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2158,(R (R Z5867 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u24 Z2844 24),Z7088,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,(R Z4298 u84 84),Z512,Z512⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5360 u60 60) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6264 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z7318,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4664 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),(R Z6616 u104 104),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3313 u124 124),(R Z7544 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R Z7760 u98 98),(R u65 Z117 65)⟩,⟨Z1148,Z4872,Z1148,Z1148⟩,⟨Z1970,Z5738,Z1970,Z1970⟩,⟨Z2736,Z6849,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),Z3991,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨(R Z2887 u104 104),(R Z7146 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z562 u76 76),Z4396,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5380 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6388,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3182,(R Z7370 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z927,(R (R Z4723 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1786 u39 39),Z5528,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6684,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z7583,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7692 u98 98),(R u65 Z19 65)⟩,⟨(R u24 Z990 24),(R Z4789 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1824,(R (R Z5581 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6768,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3773,(R Z7805 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 Z1206 24),(R Z5197 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2041,(R (R Z5776 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2778,Z6874,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4200,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1391,(R Z5317 u84 84),Z1391,Z1391⟩,⟨Z2241,Z6100,Z2241,Z2241⟩,⟨Z2978,Z7245,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z585 12),Z4548,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),(R Z5411 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3255,Z7499,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7716,(R u1 Z36 1)⟩,⟨(R u24 Z1006 24),Z4817,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1852,(R (R Z5644 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3824,Z7846,(R u78 Z281 78)⟩,⟨(R u24 Z1222 24),Z5221,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2110 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,Z7019,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),Z4251,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1416 12),(R Z5340 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2290 u76 76),Z6200,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3019,Z7285,Z3019,Z3019⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4607,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5441,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6568 u98 98),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3284,(R Z7531 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R (R Z7741 u98 98) u104 104),(R u1 Z89 1)⟩,⟨Z1120,Z4852,Z1120,Z1120⟩,⟨Z1936,Z5704,Z1936,Z1936⟩,⟨(R (R Z2676 u84 84) u124 124),Z6836,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3875,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,(R (R Z5255 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2166,(R Z5922 u104 104),Z2166,Z2166⟩,⟨Z2852,Z7092,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z522 12),Z4327,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),(R Z5366 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7345 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6632,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z7549,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z7771 u104 104),(R u65 Z127 65)⟩,⟨Z1167,Z4884,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z5743,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2749,Z6853,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z346 103),Z4011,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1354,Z5294,Z1354,Z1354⟩,⟨Z2215,Z6028,Z2215,Z2215⟩,⟨(R (R Z2892 u88 88) u104 104),Z7164,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z568 12),Z4420,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),(R Z5385 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6408,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3198,(R Z7374 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z932 u84 84),Z4732,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1791 u39 39),Z5537,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),Z6700,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,(R Z7591 u98 98),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7699,(R u65 Z23 65)⟩,⟨(R u24 Z994 24),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6774,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R Z7809 u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z1210 24),(R Z5204 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2045,(R (R Z5786 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2784,Z6918,Z2784,Z2784⟩⟩,⟨⟨Z380,Z4213,Z380,Z380⟩,⟨Z1396,(R Z5323 u84 84),Z1396,Z1396⟩,⟨(R u12 Z2246 12),(R Z6132 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2991,(R Z7251 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u78 Z714 78),Z4554,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1569 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6532,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z7515,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7720,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4824,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5651 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨Z286,Z3847,Z286,Z286⟩,⟨(R u29 Z1255 29),Z5231,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),Z7054,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4270 u84 84),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1425 12),(R Z5346 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6216,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3037,(R Z7310 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4615,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1645,Z5460,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),Z6584,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3299,Z7535,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,(R (R Z7746 u98 98) u104 104),(R u1 Z99 1)⟩,⟨Z1140,Z4857,Z1140,Z1140⟩,⟨Z1943,Z5721,Z1943,Z1943⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6840 u98 98) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨Z1335,Z5264,Z1335,Z1335⟩,⟨(R Z2183 u98 98),Z5980,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u24 Z2856 24),Z7123,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z554,Z4355,Z554,Z554⟩,⟨(R u93 Z1485 93),(R Z5371 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7350,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R (R Z5503 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6652,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7553,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7782,Z141⟩,⟨Z1191,(R (R Z4891 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u103 Z2016 103),Z5748,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,(R Z6858 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z357,Z4031,Z357,Z357⟩,⟨Z1358,Z5303,Z1358,Z1358⟩,⟨Z2221,Z6052,Z2221,Z2221⟩,⟨(R u113 Z2927 113),Z7202,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4479,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5389 u84 84),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,Z7384,Z3207,Z3207⟩⟩,⟨⟨Z941,Z4771,Z941,Z941⟩,⟨Z1799,Z5544,Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z6740 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3390,(R Z7607 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7705 u104 104),(R u65 Z27 65)⟩,⟨Z998,Z4809,Z998,Z998⟩,⟨Z1832,Z5607,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6778,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3810,Z7825,Z247⟩,⟨(R u24 Z1214 24),Z5209,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2049,(R (R Z5799 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2796,Z6953,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4227,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R Z5329 u84 84),Z1407,Z1407⟩,⟨Z2253,Z6148,Z2253,Z2253⟩,⟨(R Z2995 u124 124),(R Z7266 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4568,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1583 93),Z5425,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2451 16),(R Z6541 u98 98),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3267,Z7520,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R (R Z7733 u98 98) u104 104),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4834,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5662,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2650 u60 60),Z6813,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u78 Z290 78),Z3855,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,(R (R Z5860 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2835,Z7084,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z503 78),(R Z4277 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5352 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2306 45),Z6240,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z7314,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z786 16),Z4652,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5466,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6600,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3306,(R Z7540 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R Z7753 u98 98),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R (R Z4865 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6844 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3885,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1344,Z5271,Z1344,Z1344⟩,⟨(R Z2188 u98 98),Z5996,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2867,(R (R Z7129 u98 98) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z558,Z4363,Z558,Z558⟩,⟨(R u93 Z1490 93),(R Z5376 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6372 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,(R Z7356 u98 98),Z3176,Z3176⟩⟩,⟨⟨Z906,(R (R Z4709 u60 60) u124 124),Z906,Z906⟩,⟨Z1735,(R (R Z5518 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R Z7578 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3756,Z7789,Z164⟩,⟨(R Z1196 u88 88),Z4899,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),Z5752,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,(R Z6862 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4040 u60 60) u124 124),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1369,(R (R Z5307 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2225,Z6068,Z2225,Z2225⟩,⟨Z2952,Z7208,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4519,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5401 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3216,Z7490,Z3216,Z3216⟩⟩,⟨⟨Z960,Z4780,Z960,Z960⟩,⟨(R u103 Z1810 103),Z5553,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),(R Z6754 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7616,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z7689 u98 98) u104 104),(R u1 Z8 1)⟩,⟨(R Z985 u84 84),(R Z4786 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,(R (R Z5578 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6761,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3765,(R Z7802 u104 104),(R Z190 u84 84)⟩,⟨(R u24 Z1203 24),(R Z5193 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5760,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2774,Z6870,Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R Z4190 u84 84),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1385,(R Z5314 u84 84),Z1385,Z1385⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,⟨(R Z2969 u60 60),(R Z7240 u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4543 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1554 29),(R Z5408 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R Z6504 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,Z7495,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7711 u104 104),(R u65 Z32 65)⟩,⟨Z1003,Z4814,Z1003,Z1003⟩,⟨Z1837,Z5623,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6798 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3818,Z7836,(R u78 Z275 78)⟩,⟨(R u24 Z1219 24),Z5218,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2055 u39 39),(R (R Z5811 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2816 103),Z6989,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4244 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1412,Z1412⟩,⟨Z2270,Z6184,Z2270,Z2270⟩,⟨Z3012,Z7278,Z3012,Z3012⟩⟩,⟨⟨Z750,Z4583,Z750,Z750⟩,⟨(R u93 Z1594 93),Z5437,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2467,(R Z6556 u98 98),Z2467,Z2467⟩,⟨Z3278,(R Z7527 u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7738 u98 98),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R (R Z4846 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5699 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨Z2159,(R (R Z5869 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1469 29),(R Z5361 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6268,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),Z7326,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4667,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5477,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6620 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3314,(R Z7545 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R Z7761 u98 98),(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),(R (R Z4873 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5739,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2742,Z6850,Z2742,Z2742⟩⟩,⟨⟨Z343,Z3999,Z343,Z343⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7148 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z563 u76 76),Z4402,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5381 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,(R Z7371 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z928,(R (R Z4724 u60 60) u124 124),Z928,Z928⟩,⟨(R Z1787 u39 39),Z5531,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,Z6688,Z2522,Z2522⟩,⟨Z3372,Z7585,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7694 u98 98),(R u65 Z20 65)⟩,⟨Z991,(R Z4790 u84 84),Z991,Z991⟩,⟨Z1825,Z5583,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6769 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R Z7806 u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1207 24),(R Z5198 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2042,(R (R Z5780 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2781,Z6875,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z371 16),Z4210,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1392,(R Z5318 u84 84),Z1392,Z1392⟩,⟨Z2242,Z6116,Z2242,Z2242⟩,⟨Z2979,Z7247,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z589 12),Z4549,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1566 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6520,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3258,(R Z7512 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7717,(R u1 Z37 1)⟩,⟨(R u24 Z1007 24),Z4819,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1853,(R (R Z5647 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6803,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3825,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 Z1224 24),Z5224,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u109 Z2115 109),Z5839,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2821 103),Z7022,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4252,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1419 12),(R Z5341 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6204 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),Z7291,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4608,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u24 Z1624 24),Z5455,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2484 u80 80),(R Z6572 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3293,Z7532,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z7742 u98 98) u104 104),(R u1 Z90 1)⟩,⟨Z1127,Z4854,Z1127,Z1127⟩,⟨Z1937,(R (R Z5714 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2677 u84 84),Z6837,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z325 u39 39),Z3876,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨Z2172,Z5956,Z2172,Z2172⟩,⟨(R u24 Z2853 24),Z7093,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z531,Z4328,Z531,Z531⟩,⟨(R u29 Z1477 29),(R Z5368 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7346,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4694,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6636,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z7550,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7773 u104 104),(R u65 Z128 65)⟩,⟨Z1186,Z4885,Z1186,Z1186⟩,⟨(R Z1975 u98 98),(R (R Z5744 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2750,Z6854,Z2750,Z2750⟩⟩,⟨⟨Z347,Z4012,Z347,Z347⟩,⟨Z1355,(R (R Z5295 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨Z2893,Z7165,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z569 12),Z4427,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),(R Z5386 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R Z6412 u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3199,Z7380,Z3199,Z3199⟩⟩,⟨⟨(R Z933 u84 84),(R Z4768 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1796 103),Z5538,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z6708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3384,Z7599,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7700,(R u65 Z24 65)⟩,⟨(R u24 Z995 24),Z4799,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6775,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7810 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1211 24),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2046,(R (R Z5787 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2785,(R Z6949 u98 98),Z2785,Z2785⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4215,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1400,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1400,Z1400⟩,⟨Z2247,Z6136,Z2247,Z2247⟩,⟨Z2992,(R Z7254 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u78 Z715 78),Z4555,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1580 93),(R Z5417 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6533 u98 98),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3263,Z7516,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7725,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4825,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5654,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2628,(R Z6810 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z287 78),Z3848,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1281 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z7055,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z492 78),(R Z4273 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1427 12),(R Z5347 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2298 45),Z6220,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z7311,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4616,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5461 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6588,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,Z7537,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R Z7748 u98 98),(R u1 Z100 1)⟩,⟨Z1141,Z4858,Z1141,Z1141⟩,⟨Z1945,(R (R Z5722 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z6841 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1336,(R (R Z5265 u60 60) u124 124),Z1336,Z1336⟩,⟨(R Z2184 u98 98),Z5988,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u24 Z2858 24),Z7125,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z555,(R (R Z4358 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z5372 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6360,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7352,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R (R Z5506 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z6656,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z7555,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3737,Z7784,(R u12 Z158 12)⟩,⟨Z1192,Z4894,Z1192,Z1192⟩,⟨(R u103 Z2019 103),Z5749,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2760,(R Z6859 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u16 Z358 16),Z4035,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1359,(R (R Z5304 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2222,Z6060,Z2222,Z2222⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4503 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1530 93),(R Z5398 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6428,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3208,Z7388,Z3208,Z3208⟩⟩,⟨⟨Z957,Z4772,Z957,Z957⟩,⟨Z1800,Z5547,Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z6742,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3403,(R Z7608 u104 104),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7706 u104 104),(R u65 Z28 65)⟩,⟨Z999,(R (R Z4810 u60 60) u124 124),Z999,Z999⟩,⟨Z1833,(R (R Z5614 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3811,Z7831,(R Z269 u14 14)⟩,⟨(R u24 Z1215 24),Z5211,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2050,Z5800,Z2050,Z2050⟩,⟨(R Z2808 u39 39),Z6956,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4231,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5330 u84 84),Z1408,Z1408⟩,⟨(R u12 Z2255 12),Z6152,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2996 u124 124),(R Z7267 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4575,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),(R Z6543 u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3268,(R Z7522 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7734 u98 98),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5666,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2651,(R Z6829 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z291 78),Z3856,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1293 93),Z5238,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,(R (R Z5861 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2840,(R Z7085 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z504 78),(R Z4280 u84 84),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5353 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2308 45),Z6244,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3046 u124 124),Z7315,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4659,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5468,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R Z6604 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3310,(R Z7541 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R Z7754 u98 98),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z4866,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z5734,Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z6845 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3983,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1345,(R (R Z5274 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2189,(R Z6000 u104 104),Z2189,Z2189⟩,⟨Z2868,(R Z7131 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z559 u76 76),Z4368,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5377 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6376,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3179,(R Z7357 u98 98),Z3179,Z3179⟩⟩,⟨⟨Z907,(R (R Z4711 u60 60) u124 124),Z907,Z907⟩,⟨Z1736,Z5520,Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6672,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,(R Z7580 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z174,Z3758,(R Z7797 u104 104),Z174⟩,⟨(R Z1197 u88 88),Z4900,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2023 103),Z5754,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2769,Z6863,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z362 16),Z4043,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨Z2229,(R Z6072 u104 104),Z2229,Z2229⟩,⟨Z2953,Z7209,Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4520,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5403 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2386 45),Z6444,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3228,(R Z7491 u98 98),Z3228,Z3228⟩⟩,⟨⟨Z962,(R (R Z4781 u60 60) u124 124),Z962,Z962⟩,⟨Z1815,Z5555,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z6756 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31136 ok31136)
