import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s31416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 129753378816036) (lf 57349)) (node (lf 31338833174565) (lf 131948911853596) (lf 31338833174565) (lf 31338833174565)) (node (lf 127556839325832) (lf 109963377180726) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057873101) (lf 8707529810309797806088) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110510650499205) (lf 963877533244899358) (lf 127557845188696) (lf 110510650499205)) (node (lf 16308953267) (lf 819741997224230942) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716114) (lf 8855446073854818779212) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 9076842994153359736840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 954875284275494988) (lf 9445840970003470270552) (lf 79724123619464)) (node (lf 4362543157) (lf 1008901980485435432) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 1044913185855406094) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269899) (lf 963849490866176016) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705601592) (lf 131952938975276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 15570526312) (lf 7047258149) (lf 7047258149)) (node (lf 3440943) (lf 8781695095570539806740) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 878288798419763216) (lf 9002983975657512042532) (lf 1335443)) (node (lf 11745452171) (lf 1144009971319816220) (lf 11745452171) (lf 11745452171)) (node (lf 129756131049612) (lf 918839882334961728) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298240007368016167084) (lf 6789140484234552836104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 1335336) (lf 140753461313646) (lf 24740957921293)) (node (lf 103916265447573) (lf 8855220868584682405918) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 16107044942) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1597518) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 1008918473160097832) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 16845537300) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 82473304375316) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 253969) (lf 864770298527350800) (lf 253969) (lf 253969)) (node (lf 1728707) (lf 7896125293534955274286) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 108862053597252) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8560036930209727168534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 105564055535644) (lf 1153012772662444070) (lf 10000375941)) (node (lf 1062952877763674276) (lf 1144019866924613660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302198289) (lf 131954281152576) (lf 5302198289) (lf 5302198289)) (node (lf 140203773485231) (lf 129751499767816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891648401540) (lf 11678277678) (lf 8781695115361749106744) (lf 918828891648401540)) (node (lf 65424633159703) (lf 900806792127774750) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 138553498501216) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 8707836057283482812428) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 1144046255204073512) (lf 4094074909) (lf 4094074909)) (node (lf 1056865) (lf 1130531059885998102) (lf 1056865) (lf 1056865)) (node (lf 3350935) (lf 6789149498030877360148) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1080943082922950672) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 1044953871208480856) (lf 15503777959) (lf 15503777959)) (node (lf 3211601) (lf 1044917583901917206) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208302727) (lf 1335324) (lf 135252279214136) (lf 11208302727)) (node (lf 105015105872015) (lf 1008922871206674460) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 1098953083654275080) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 711647915559436422) (lf 954870336271843392) (lf 1153049056546455620) (lf 711647915559436422)) (node (lf 135801968418967) (lf 117658348077086) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 141304224653501) (lf 8707601871202370748430) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 466967) (lf 17047249022) (lf 466967) (lf 466967)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 8707691946493453205524) (lf 3490077) (lf 3490077))) (node (node (lf 1026915284114751620) (lf 864777994168942620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 12080234548) (lf 5973286981) (lf 5973286981)) (node (lf 131957033566408) (lf 7305541231908302716936) (lf 131957033566408) (lf 131957033566408)) (node (lf 3178857) (lf 8781713111068560949270) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 140748495257636) (lf 1106053)) (node (lf 57728185999399) (lf 918828887084204060) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 82472499068936) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109960357789828) (lf 10603749406) (lf 140751984918616) (lf 109960357789828)) (node (lf 64324987412517) (lf 86866653413406) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716052) (lf 131955086458956) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329169461) (lf 9076870015751124008968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948680) (lf 13690830883) (lf 9445831974898843418734) (lf 9731948680)) (node (lf 105565532897460) (lf 12080021544) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 698140415144149006) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 9076689875064563744782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2080563215) (lf 94567664025616) (lf 2080563215) (lf 2080563215)) (node (lf 1153027620231151800) (lf 8264952088618760306734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 15973179502) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 9076870022348193775636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 107212048023568) (lf 11140628518) (lf 872488965)) (node (lf 59926403915789) (lf 12080021532) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 1080969471202017344) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007367613317292) (lf 8707601867903835865096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017453136398098442) (lf 864785697394393132) (lf 1044936275599589432) (lf 81000834017453136398098442)) (node (lf 134702591025301) (lf 98966650126366) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 130851279847436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 98966046916740) (lf 1080980466318344259) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 123151745400872) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 1130537656821645332) (lf 8523604047) (lf 8523604047)) (node (lf 141304358904033) (lf 8707538824106122330132) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6510092319) (lf 7527172381168909221904) (lf 6510092319) (lf 6510092319)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 138004279394372) (lf 7986798663) (lf 7986798663)) (node (lf 3260741) (lf 108861718052886) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 109964249595932) (lf 8781623047872106397734) (lf 1006706695)) (node (lf 1062952877763625100) (lf 954875276826345500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167980561) (lf 139650862661696) (lf 5167980561) (lf 5167980561)) (node (lf 1080995317913796782) (lf 140746616209416) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863553039) (lf 12080930868) (lf 1044943972181000260) (lf 43433863553039)) (node (lf 93696104703966975552176150) (lf 7896125284738862252062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 139654083887216) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 1135030264486920288) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 747687708499165220) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178761) (lf 9932668948) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 139649654702126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 1130533264412213352) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 7969885235038023893014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 138546787147804) (lf 15570108484) (lf 13355835527)) (node (lf 855780147877691534) (lf 1080981565829988380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 138551887888456) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 8560181037701221892104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783713206178758790) (lf 1080969474624847936) (lf 8707836089169320017990) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 9298239963929923944478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 8560036925811680657422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 466965) (lf 810727101253779472) (lf 466965) (lf 466965)) (node (lf 8523341855) (lf 112161729380396) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1071947981182058534) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 1044916484390289428) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 1080950779503951900) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 78074452492296) (lf 15906726059) (lf 15906726059)) (node (lf 3342697) (lf 9076897045045469675542) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 9002839860469435924516) (lf 1597573)) (node (lf 57727112224777) (lf 11543085084) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 7969669054559328321544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 94568939094056) (lf 135255500439656) (lf 9597722763)) (node (lf 64324987297813) (lf 10603528222) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 14227767374) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 8707502790911056789516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 1135019267223158860) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 1008906378532012072) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130512367651176462) (lf 15101305037) (lf 15101305037)) (node (lf 70927023841377) (lf 9076770939857856561166) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999886538786652302) (lf 8855220860888101011472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 100067235512366) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 16510050422) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 10939072540) (lf 129753513033766) (lf 2483134469)) (node (lf 95119232770189) (lf 1135007169977434140) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731087) (lf 116561118134336) (lf 7449731087) (lf 7449731087)) (node (lf 62129856700463) (lf 8560036922513145774088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95117487743109) (lf 1008913530458210348) (lf 1153022668267094072) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 819741998834958366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 123159664394326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 828739301813977100) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 116560313360516) (lf 1135023662652096579) (lf 116560313360516) (lf 116560313360516)) (node (lf 1400987) (lf 14227767336) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 747682760361295894) (lf 17114603743) (lf 17114603743)) (node (lf 141304224686273) (lf 9445408587055846572052) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 4362313745) (lf 109960827043856) (lf 4362313745) (lf 4362313745)) (node (lf 98531217821735768226848834) (lf 1080959575597367342) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 972886381565771846) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 130851950936086) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 13086867484) (lf 9445840942515679576102) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 1135019264605519900) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396644405983100600336) (lf 8855355999663247949896) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 900819991971561526) (lf 1153030364848504900) (lf 87420906365067)) (node (lf 135802102669491) (lf 9298077834343338311710) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622493385) (lf 698140414741495816) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926889558125) (lf 8707538820807587446798) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870386419851410) (lf 1135039058432458864) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 90170355908644) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244301) (lf 129752305074196) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 9371954874934276915216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960348811304) (lf 1130537662727225452) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359067) (lf 9076689879462610255894) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 107212987236382) (lf 16509747268) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1144037459110920220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 13690847308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753663541480) (lf 8560262102494514708488) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973577) (lf 1144019869408149568) (lf 8781695123058330501190) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 864785690750451752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 747682759690207244) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634747998) (lf 127552879132686) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 466953) (lf 1008885487810871312) (lf 466953) (lf 466953)) (node (lf 17114341567) (lf 116559775957036) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1153002877057794068) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 98959536488476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028745) (lf 9298239976024551850036) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 9445372551661757775880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277173) (lf 7969741127546529169444) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 8781541981979301953572) (lf 1597575)) (node (lf 3154485291) (lf 1008901980485435420) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 131953610063926) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9002686722688942260232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 117660831105064) (lf 135255768875116) (lf 13624270987)) (node (lf 101716973740181) (lf 8855211861385427648542) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 1144031961552699470) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980596) (lf 90169349013516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 1144026463994478659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 12885426216) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 698140415546802196) (lf 16980353229) (lf 16980353229)) (node (lf 70927023611969) (lf 9076870019049658892302) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253981) (lf 98965710602256) (lf 253981) (lf 253981)) (node (lf 614467) (lf 105564793733166) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130522266074546232) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7969732112650693017622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 107214061027356) (lf 140748629475366) (lf 4630814725)) (node (lf 130304812884133) (lf 954868679756480540) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510207053) (lf 8855446067257749012544) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090799) (lf 9127362568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774698310208405636) (lf 1135014320024813612) (lf 8781623057767711047736) (lf 774698310208405636)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 139652339056726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365750) (lf 972854491232108556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 15033172008) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 891797948437413910) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124345024) (lf 7969732111551181389844) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 794641) (lf 112159850332176) (lf 794641) (lf 794641)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 828744799372115990) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 123158389325852) (lf 127555697705016) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 131948912164892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 8657969263) (lf 891787497708224520) (lf 8657969263) (lf 8657969263))) (node (node (lf 96217938927759) (lf 900827140743299136) (lf 1062977062656868420) (lf 96217938927759)) (node (lf 101717107859607) (lf 1144001175227056158) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866671304) (lf 16845438984) (lf 123159866671304) (lf 123159866671304)) (node (lf 114852675792889672121417788) (lf 738668408778031118) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188437) (lf 16912449603) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1153059504323035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 140747421515796) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 8855355988668131672116) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461640) (lf 1153059509691744372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3318163) (lf 9076770944255903072278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 918821190502998046) (lf 129755660517446) (lf 4899086345)) (node (lf 12282405043) (lf 16912449564) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 8855392030659290234956) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 9445705818034183798792) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 13423370312) (lf 9445831952908610863174) (lf 1140957193)) (node (lf 35737953558569) (lf 1080958476085461032) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 891797947766325260) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 7305739393590442262542) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237595) (lf 711647911196475408) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 8855446056262632734764) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 13288824902) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8560262109091584475156) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981531652258) (lf 5234819100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309943) (lf 11006410788) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 130852890460196) (lf 90117)) (node (lf 22542605918217) (lf 327708) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 7822338321638029361206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 8781316786604770230280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79174032212100) (lf 1008913529518686238) (lf 129756868477016) (lf 79174032212100)) (node (lf 16308920467) (lf 864777994169024542) (lf 16308920467) (lf 16308920467)) (node (lf 990910679573217428) (lf 123158993305676) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2007157) (lf 9445777875628221857800) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 1008918479804039244) (lf 9003083092232709718120) (lf 79724123619464)) (node (lf 3825639465) (lf 900818886352863272) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1152999578522910734) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1946329101) (lf 9664004112) (lf 1946329101) (lf 1946329101)) (node (lf 141300197744825) (lf 9372026947921477763116) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 16846225512) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 9003056024455457079316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 107212047712272) (lf 9076843009546522525732) (lf 1597587)) (node (lf 15772016811) (lf 864790088797028380) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 7305649318299359805448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143965709) (lf 1597480) (lf 140753998184566) (lf 42333143965709)) (node (lf 134702859493557) (lf 95668115193886) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 16912449614) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 118756651761676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 138546787237955) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 13690830888) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 1130504671472320532) (lf 6376054863) (lf 6376054863)) (node (lf 141304359002353) (lf 6789077440436839301140) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 532511) (lf 7822284257551779889168) (lf 532511) (lf 532511)) (node (lf 46734412161093) (lf 8265060175009817395246) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 138001997414468) (lf 7986864231) (lf 7986864231)) (node (lf 3178821) (lf 8781397859094644441110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 105557613084700) (lf 8560181054193896308774) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1008916274136809500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096335) (lf 9298239982621621616704) (lf 7584096335) (lf 7584096335)) (node (lf 140203773452463) (lf 130851011411976) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 13087653934) (lf 8781713129760258621496) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 109961766567966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 139653010145376) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 8707908114877520871436) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 16912449576) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 1071941933532561430) (lf 141302345490649) (lf 141302345490649)) (node (lf 3482023) (lf 7969741118750436147220) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 9664315408) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 9371954891426951331886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 1130531064315183192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 1062931982679834646) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 548892) (lf 140749837434936) (lf 13355786375)) (node (lf 131404458746023) (lf 1080980466318344220) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 9298167929425630068808) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1107960283043233800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783705509597364358) (lf 963877535526600768) (lf 1071986461069115460) (lf 783705509597364358)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 972862740790706184) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 8781388847497343172622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 729111) (lf 1144052852273938499) (lf 729111) (lf 729111)) (node (lf 8523341879) (lf 8855337969871575646252) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 9002839851673342902292) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 918821190502694940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1135006070466002996) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 8707493781512778776584) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 9003074039953478221846) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 7969822192339821985828) (lf 1138821)) (node (lf 57727112241161) (lf 963864884028997660) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 963870381587415094) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 6789077433839769534472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960827576454) (lf 13087522846) (lf 129757942218856) (lf 109960827576454)) (node (lf 31339638464533) (lf 963857187447570462) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 9445804897225986129928) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731932296) (lf 13691543628) (lf 9445840982098098176110) (lf 9731932296)) (node (lf 12416630964) (lf 864791188308672552) (lf 12416630964) (lf 12416630964)) (node (lf 6241755165) (lf 10403037198) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 8560262105793049591822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 9297933711458680799248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 98967723868206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 16846274670) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 9445804903823055896596) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 10939924496) (lf 108862791794726) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 1135006070465789980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989319) (lf 12885540928) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 91268592222216) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 918828892922937388) (lf 1062950674377506872) (lf 81000834017453136398098436)) (node (lf 134702322458773) (lf 9297969747952281223198) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 131955623329876) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 134149814779916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 116558232961156) (lf 14228414548) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466539) (lf 639016) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 1153002877057458196) (lf 6375989279) (lf 6375989279)) (node (lf 141304358904001) (lf 8781325800401094754324) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 237585) (lf 900799095546380304) (lf 237585) (lf 237585)) (node (lf 97926681115941660810297348) (lf 9371864819434403758126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 138004547862596) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 118757322850326) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 112155286855708) (lf 9003056034351061729318) (lf 1543577607)) (node (lf 1433647) (lf 1008918473160097820) (lf 1433647) (lf 1433647)) (node (lf 7583932433) (lf 9372081002112122585152) (lf 7583932433) (lf 7583932433)) (node (lf 1144046262788374702) (lf 828737102790721544) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 43433863667727) (lf 12080144436) (lf 1062958370958917700) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 8265060166213724373022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509781) (lf 9372081028500401651824) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 82472901722126) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 16107462768) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 810742496161595436) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 11007123492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 8265105194513416765456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040680) (lf 1130534363923857512) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359063) (lf 8560181045397803286550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 138551552344092) (lf 15838576708) (lf 11208417415)) (node (lf 1071961176664260774) (lf 14362001436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 139651399532616) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 8707754990291166740488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 12886237248) (lf 8781623065464292442182) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9372026940224896368670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8781397854696597929998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 729109) (lf 864770297587531792) (lf 729109) (lf 729109)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130534359494672422) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1062930883168206868) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952419553314) (lf 10603446300) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 8559928836122088685576) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 9445840933719586553878) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 9076626836764408348708) (lf 1138823)) (node (lf 57728185999369) (lf 1135001672419213340) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497029) (lf 117659958689846) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091565) (lf 8559964864919107715080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 107214463729704) (lf 140753058660456) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 6715389548831227346974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1008923970718318670) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 666609715228344332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 1135019264605519939) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 12214255656) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1130533258372415502) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841345) (lf 9445705821332718682126) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459926) (lf 95667175669776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 864786791201767470) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 16846340214) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 13086556188) (lf 130853024677926) (lf 4630618117)) (node (lf 130303739125925) (lf 900825483422728220) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 8265105220901695832128) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 8707610875103090622472) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112709673787525) (lf 1080971124496269356) (lf 8560181064089500958776) (lf 112709673787525)) (node (lf 9002839869819446395028) (lf 8855256897381701435422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 131955757547606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 8560117989505461846028) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1008923970718318632) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 10403102742) (lf 15101321375) (lf 15101321375)) (node (lf 141304224555201) (lf 90169885884436) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6509797393) (lf 918813494055895056) (lf 6509797393) (lf 6509797393)) (node (lf 98531217785703672605851654) (lf 11677581358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1130522267014070342) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 134150485868566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 116561319460892) (lf 12348588088) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 1144026463994478620) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716463577138528272) (lf 112163608428616) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387275) (lf 12215148598) (lf 1044953867785797700) (lf 96216999387275)) (node (lf 105015777091751) (lf 963857187447881758) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687700) (lf 738675560167014408) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926889558077) (lf 9076473702282449567758) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 963870385950048390) (lf 1135039055815114819) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1044925283906158628) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 130851816718356) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 131951059927056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960214593576) (lf 1153059509154873452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391835) (lf 9445624760937472376854) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 783715955963707422) (lf 17180917828) (lf 1122313)) (node (lf 8781505959233624260750) (lf 16107044892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 1144026463994495052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663525096) (lf 8707836055084459556872) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1140973577) (lf 918844288233209928) (lf 9003056051943247773766) (lf 1140973577)) (node (lf 1515577) (lf 900814488306286632) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 10403020812) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634747966) (lf 129751902421006) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 729097) (lf 9663905808) (lf 729097) (lf 729097)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 16845832248) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 8560181044298291658772) (lf 3309863) (lf 3309863))) (node (node (lf 100617059360903) (lf 105557411561500) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 138550545711156) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613)) (node (lf 3162487) (lf 8560036937906308562980) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 9002902910864219226148) (lf 1204363)) (node (lf 11745468587) (lf 1080959575597105180) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 138550679928886) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 9076473698983914684424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 123156241842216) (lf 140753327095916) (lf 13624500363)) (node (lf 134702322573477) (lf 94568603549726) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 91268860657676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 116553870327875) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 918844280247222312) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130493676355878932) (lf 1826911) (lf 1826911)) (node (lf 70926889525345) (lf 9445804900524521013262) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 2080612369) (lf 8264961079325340647440) (lf 2080612369) (lf 2080612369)) (node (lf 680003) (lf 9371810776238875213870) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 8560027923010472411158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 98966985670684) (lf 7969822193439333613606) (lf 9463472261)) (node (lf 130303739076749) (lf 1008911876090232860) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583948877) (lf 123158187999296) (lf 7583948877) (lf 7583948877)) (node (lf 140203907735783) (lf 108860778528776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918813498284261508) (lf 864786796906020910) (lf 9002983986652628320312) (lf 918813498284261508)) (node (lf 31339772698647) (lf 864777995108745246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 131956428636256) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 1044912086343778316) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1144037459110920232) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 972862741730230294) (lf 1843297) (lf 1843297)) (node (lf 1157564759124213952) (lf 8781388850795878055956) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 794689) (lf 9298077826646756917264) (lf 794689) (lf 794689)) (node (lf 118210990497927) (lf 117659421818926) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1107994370387132486) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 8781478923887937257494) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 131952334995484) (lf 129754720993336) (lf 4765048839)) (node (lf 96218744414351) (lf 639004) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 972852292208853000) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938911371) (lf 918839882200670272) (lf 1071984262045827140) (lf 96217938911371)) (node (lf 135802102669479) (lf 8855392005370522796062) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 85221278515208) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 11141341222) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 828743699860488212) (lf 3391773) (lf 3391773))) (node (node (lf 125906229436549) (lf 86864103194652) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 112162266251316) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 1153059509825962102) (lf 131957033582820) (lf 131957033582820)) (node (lf 3514795) (lf 8781695096670051434518) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282953) (lf 89620801503262) (lf 130855172161606) (lf 4899282953)) (node (lf 12148170899) (lf 17046683676) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 116561923440716) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 139277) (lf 112161125417036) (lf 9445840960107865620550) (lf 139277)) (node (lf 4362543159) (lf 11543085096) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 972862741059141644) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 8781478919489890746382) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253979) (lf 8264852992934283558928) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 123156845821996) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 16845946950) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 8707836061681529323540) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 116553870016540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 105565330604086) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 666607516205088776) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342711) (lf 108862657576996) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 134151425392676) (lf 548871)) (node (lf 57727112241189) (lf 138546786926620) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557845983368) (lf 7896125297933001785398) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127639757) (lf 9002677715489687502856) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900799099506311300) (lf 1080971123556745246) (lf 130856380121176) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 900806791724859422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070630109332) (lf 9298167931624653324364) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329415253) (lf 8781713103371979554824) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724123619464) (lf 1080976071694614604) (lf 9076870068527682142312) (lf 79724123619464)) (node (lf 4362543145) (lf 954862082686615592) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 1098963530625744908) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 7969885230639977381902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85837127663780156267462668) (lf 7527046280379342618640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 138550008840236) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 15838961772) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 9445777882225291624468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 8781713118765142343716) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 918833285130780700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 112163071557696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 7969732104954111623176) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217707533) (lf 138549404860456) (lf 891813885987291192) (lf 42334217707533)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 17046683726) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086116386390102) (lf 127552744914956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136283283) (lf 963886874261880899) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 1135019264605519912) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130512368053829652) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002337) (lf 7305586274501646270484) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 794655) (lf 8265006115321614434320) (lf 794655) (lf 794655)) (node (lf 97926681115943860034904130) (lf 8855355985369596788782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 118757658394692) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 101165136543766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 8781541983078813581350) (lf 11074183301)) (node (lf 1062952877763674252) (lf 13422362652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583948817) (lf 9372026958916594040896) (lf 7583948817) (lf 7583948817)) (node (lf 1144046262788374758) (lf 134149546344456) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 25840603766799) (lf 1008905283517022260) (lf 9076897063737167347768) (lf 25840603766799)) (node (lf 93696104730989123407855654) (lf 9298059819944828796958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 9372081019704308629600) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 8781713105571002810380) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 17046683688) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 1107970730551590934) (lf 141302345474265) (lf 141302345474265)) (node (lf 3514795) (lf 8781397857995132813332) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 1134986279256702992) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 131953073193006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1130533263338471512) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 1098960780235669526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 1597468) (lf 13288128580) (lf 10134610055)) (node (lf 131403384938639) (lf 14227767324) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 9371954905720602493000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 1152996279988027400) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783713206245908618) (lf 1008911880586788928) (lf 1153051255569743940) (lf 783713206245908618)) (node (lf 135801968320663) (lf 9298167906335885885470) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1130522262853320712) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9076536752677232869390) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972877321) (lf 711647907975233552) (lf 5972877321) (lf 5972877321)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9076626827968315326484) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 86866653331484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 8265096207105371308084) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235)) (node (lf 3228009) (lf 9445795897723312766998) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8560118002699601379364) (lf 1204357)) (node (lf 31338833158153) (lf 1008900880973791260) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 1008906378532208694) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 675614715459846152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 109960827576452) (lf 1134996726899245086) (lf 130857453863016) (lf 109960827576452)) (node (lf 64325255864357) (lf 1008893184392364062) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 138552156323916) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 9445831918823750402056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 13690830915) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 900819985864507432) (lf 12886417590) (lf 12886417590)) (node (lf 8389369885) (lf 16845488142) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 8707836058382994440206) (lf 2105473) (lf 2105473))) (node (node (lf 105014031999119) (lf 783705505234534416) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922748) (lf 819750794927980590) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 16375832692) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 9076897043945958047764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 118758396592166) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1008906378532012060) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449731143) (lf 1144019866924728384) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 6789149491433807593480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743115) (lf 918841537910636588) (lf 1098979471933341752) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 9371756724247253647390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138552693194836) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 135249326424076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 116560313360530) (lf 14227767363) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466523) (lf 138546787237928) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1153002877058244628) (lf 8523603999) (lf 8523603999)) (node (lf 141304358772929) (lf 9002686729286012026900) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 532509) (lf 7896107262643771342864) (lf 532509) (lf 532509)) (node (lf 1630279) (lf 963865983540903982) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 138005219033156) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 127553416003606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 112163272884252) (lf 9076843010646034153510) (lf 2617319431)) (node (lf 61026049777679) (lf 1080976068271767580) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583899665) (lf 918844280381472840) (lf 7583899665) (lf 7583899665)) (node (lf 1144046262788341934) (lf 7305739390291907379208) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81605370651179753903570950) (lf 13087703092) (lf 1098987168514752580) (lf 81605370651179753903570950)) (node (lf 101717107957927) (lf 8855355976573503766558) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 139654889193596) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 7305586271203111387150) (lf 2056427) (lf 2056427))) (node (node (lf 819742003734659206) (lf 16107044931) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 16845668388) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 118757188632596) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 117657408552976) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 100067638165556) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 1130537662458789992) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408215) (lf 8707754997987748134934) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 139651063988252) (lf 15972810820) (lf 13355901063)) (node (lf 1071952929991475342) (lf 1135024762163740700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 9372081006510169096264) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 9076689871766028861448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973581) (lf 12885450816) (lf 9445705852119044259910) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 698140415009931276) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 101164599672846) (lf 2089087) (lf 2089087))) (node (node (lf 3825377289) (lf 900799095143366672) (lf 3825377289) (lf 3825377289)) (node (lf 12953575599) (lf 11543363628) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1098959680724041748) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 1134993975837704220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 9371954894725486215220) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 8707502788712033533960) (lf 16040943787) (lf 16040943787)) (node (lf 3457393) (lf 91270471270436) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 7969885242734605287460) (lf 1204359)) (node (lf 10920940896786378440712) (lf 918829986595848220) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167947789) (lf 123157516910646) (lf 5167947789) (lf 5167947789)) (node (lf 132507057627309) (lf 8707538817509052563464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 13086867496) (lf 130857722298476) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 7527046288075924013086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1080981565829988430) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 9445399575458545303564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161207443) (lf 1135019269370642508) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 918839882200645672) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1071941932995690510) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 8781695092272004923406) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 999903581552459918) (lf 9371729694952907980816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 17181139072) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 6789140491931134230550) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 94568939094044) (lf 134151559610406) (lf 2483200005)) (node (lf 130303739125901) (lf 918839882200645660) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 117660629778496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438094895) (lf 8781397851398063046664) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552868493) (lf 11544059948) (lf 8781541992974418231352) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 100066161770526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 9372026971011221946454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 8707691942095406694412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3691241495) (lf 1144030862041055299) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150015983770) (lf 14362001448) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 16845553686) (lf 17114587351) (lf 17114587351)) (node (lf 141303419248833) (lf 6789140490831622602772) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6510092317) (lf 7822338300747308433424) (lf 6510092317) (lf 6510092317)) (node (lf 98531217821732469624815622) (lf 1135002771931119662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1044943975603830854) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 135249997512726) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764852231) (lf 117660831105052) (lf 108863999754296) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 117653516173340) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473472877395984) (lf 963880277192065096) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211053) (lf 8781478916191355863048) (lf 7584211053) (lf 7584211053))) (node (node (lf 87420906365063) (lf 12214362166) (lf 1062968266563715140) (lf 87420906365063)) (node (lf 105015777091735) (lf 1080950779504345118) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647496) (lf 747682759421771784) (lf 119311374647496) (lf 119311374647496)) (node (lf 114852675792889672658419772) (lf 6125057700878335901710) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870386419851398) (lf 1135039060579942512) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 1130534359360454692) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 134150351650836) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044026257412) (lf 9298239956233342550032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286983) (lf 109963242962996) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 1153059509289091182) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440987) (lf 8560262110191096102934) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2751537159) (lf 864780749256523806) (lf 118760544075846) (lf 2751537159)) (node (lf 1466419) (lf 1135039055815114780) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 7896161338824648720460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 8781623031379431981064) (lf 7986913395) (lf 7986913395))) (node (node (lf 139279) (lf 109956397858883) (lf 9076843028238220197958) (lf 139279)) (node (lf 31339772813353) (lf 918828887084204072) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634616894) (lf 130851414065166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 729145) (lf 711647908646338576) (lf 729145) (lf 729145)) (node (lf 12819292319) (lf 8855401020266358947884) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1269828) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 9002902902068126203924) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 109955994943516) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 139650057355316) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 6051198663690790535176) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211639) (lf 8707610890496253411364) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 9445624768634053771300) (lf 1335435)) (node (lf 11611234443) (lf 11677319196) (lf 11611234443) (lf 11611234443)) (node (lf 129757137707210) (lf 8265042170506912530496) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127393965) (lf 6125057697579801018376) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 123158389325864) (lf 134156391448686) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 9297933719155262193694) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511405016791359471638) (lf 15033172046) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1103514964915290292) (lf 101164465455116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3557007381) (lf 1335374) (lf 3557007381) (lf 3557007381)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1130494775867523092) (lf 6510338135) (lf 6510338135)) (node (lf 70926889525313) (lf 9445840929321540042766) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4362330141) (lf 100065222246416) (lf 4362330141) (lf 4362330141)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1130537659237564472) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 8781388851895389683734) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 107214463729692) (lf 8560118003799113007142) (lf 10000343173)) (node (lf 130304812884109) (lf 1080969471201902620) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510207049) (lf 9298167925027583557696) (lf 6510207049) (lf 6510207049)) (node (lf 132507192058031) (lf 118756383326216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648401546) (lf 918829992434565166) (lf 9076770962947600744504) (lf 918828891648401546)) (node (lf 65424767508519) (lf 8855301933377975222302) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 9298240000213807661152) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 1107962482066489356) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546408279781031942) (lf 1135024762163740739) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389140541) (lf 16107044904) (lf 8389140541) (lf 8389140541)) (node (lf 8657838169) (lf 1130522263792844822) (lf 8657838169) (lf 8657838169)) (node (lf 9482770506746634698944) (lf 9002749779680795328532) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 303139) (lf 963849490866487312) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 9371909855430677545006) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 9076626829067826954262) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 131948912074780) (lf 130854232637496) (lf 9597689991)) (node (lf 131403384971431) (lf 138546787237916) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 117661166649416) (lf 16309199059) (lf 16309199059)) (node (lf 8657969261) (lf 1044909887320522760) (lf 8657969261) (lf 8657969261))) (node (node (lf 96217938911367) (lf 105564055650368) (lf 1099005860212703300) (lf 96217938911367)) (node (lf 135802102669463) (lf 116558836432926) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 137997836648456) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 7969732108252646506510) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5972877333) (lf 17046986878) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 16845684774) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 7969822183543728963604) (lf 3440925) (lf 3440925))) (node (node (lf 810742502000967812) (lf 774706000279355420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 9298077846437966217268) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 76974940848136) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195235) (lf 9003056025554968707094) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79791760605864921497911300) (lf 107212987547678) (lf 135253218738246) (lf 79791760605864921497911300)) (node (lf 16308936883) (lf 1144052852273938460) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 9371900864724097204300) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 8781695088973470040072) (lf 16577880275) (lf 16577880275))) (node (node (lf 139273) (lf 112155421147203) (lf 9076843038133824847960) (lf 139273)) (node (lf 3825655849) (lf 1135001672419213352) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1130522263121756172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887647) (lf 9445561706144642564110) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302683) (lf 86871082516496) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9298167914032467279916) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 14496784472) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 9002983966861419020308) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981061849222) (lf 117653515862044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127557845983430) (lf 900819986267308086) (lf 127557845983430) (lf 127557845983430)) (node (lf 68726792233005) (lf 7305577260705321746440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3449251) (lf 118758262374436) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 135250937036836) (lf 155659)) (node (lf 31338833174537) (lf 819749693805658140) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 9076464691784659927048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900799099506311300) (lf 10940039198) (lf 135254426697816) (lf 900799099506311300)) (node (lf 1482805) (lf 918821190502776862) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 9371954907919625748556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300565) (lf 9445795890026731372552) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731948684) (lf 1080976073842098252) (lf 9445831973799331790956) (lf 9731948684)) (node (lf 106115288719541) (lf 1008905279020367912) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 1107970729880502284) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 8560181040999756775438) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 8855211853688846254096) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 139649520484396) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 16846258284) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 9445795896623801139220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 918841536031588368) (lf 101166210285606) (lf 1089541)) (node (lf 1417261) (lf 1008905279020367900) (lf 1417261) (lf 1417261)) (node (lf 129757137707148) (lf 1008911876090347584) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298226494919463764140) (lf 8560027915313891016712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 138551552344104) (lf 972878680487919672) (lf 42334217805837)) (node (lf 134702591025317) (lf 8264952079822667284510) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 117661971955796) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386390070) (lf 129751768203276) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 1144026463994478632) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1098963531162615828) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002305) (lf 7969669061156398088212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6509813777) (lf 105562780467216) (lf 6509813777) (lf 6509813777)) (node (lf 97926090784102505085681668) (lf 112161863598126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 127553751547972) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 10066886678) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 109955995164700) (lf 8560262118987189125158) (lf 1105927)) (node (lf 8707709974640019669132) (lf 112155421147164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932489) (lf 138551351017536) (lf 7583932489) (lf 7583932489)) (node (lf 9372026984762366017710) (lf 135249057988616) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43432789811215) (lf 1080962877555081268) (lf 972886377069330500) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 918821190637289502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 138554572243056) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 9445795892225754628108) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 1135030262339436640) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 1153059503383511062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 1143993478645661712) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 1153059507812696152) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391829) (lf 1107967979624628246) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 138549404860444) (lf 14496235588) (lf 11208351879)) (node (lf 131404458745999) (lf 1008923970718318620) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 131954818023496) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 7969885227341442498568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206245908614) (lf 1008913531800387648) (lf 8560262136579375169606) (lf 783713206245908614)) (node (lf 7010591510958326464662) (lf 131951999451166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 91268994875406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 172041) (lf 79167521783824) (lf 172041) (lf 172041)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 891794094777991188) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 1008893184392282140) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 116560312827956) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091)) (node (lf 3309929) (lf 9076870023447705403414) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 8707691955289546227748) (lf 1335429)) (node (lf 57728185999397) (lf 1080958476085461020) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053954476615417994) (lf 12214452278) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 7305586267904576503816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 1134993975838007326) (lf 134155988795496) (lf 1138699)) (node (lf 64325255864341) (lf 1080950779504033822) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 139651667968076) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 78074720927756) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 12886417588) (lf 963870381587218472) (lf 12886417588) (lf 12886417588)) (node (lf 15101305045) (lf 891797947900542990) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841393) (lf 8781623034677966864398) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 855771350710796430) (lf 8264925050528321617936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 8264961095818015064110) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 16846323828) (lf 16443580645) (lf 16443580645)) (node (lf 3522871) (lf 9445840932620074926100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 107212987154460) (lf 127554489745446) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 12214255644) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5302181903) (lf 8265096213702441074752) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574767) (lf 7969741112153366380552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112709673787531) (lf 954870334929666092) (lf 1107986671322300472) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 7527091324072197799966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 139652204838996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 140746884644876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 954862087049461892) (lf 14228676692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 139646433083432) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1153059503249293332) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686305) (lf 9076473705580984451092) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 794653) (lf 8265042144118633463824) (lf 794653) (lf 794653)) (node (lf 47834058006599) (lf 1008901980485697582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 140754333728836) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 129752439291926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 5235040284) (lf 9445831935316424818726) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 13690830876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473472877428808) (lf 7822338331533634011208) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1144045712696983726) (lf 7969822176946659196936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81605370723245044590043142) (lf 1135006073083625524) (lf 1107994367903711300) (lf 81605370723245044590043142)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 698139315229851656) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 7969669057857863204878) (lf 2072701) (lf 2072701))) (node (node (lf 963857191810515078) (lf 16107724912) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 8855247897879028072492) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668568) (lf 1130504672546062372) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326217) (lf 127553281785876) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608610) (lf 123154966773776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 7822284277342989189172) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 1108013062084804712) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490135) (lf 8781541974282720559126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 89620801191966) (lf 16375513156) (lf 13356032135)) (node (lf 1071961176664260750) (lf 15033171996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1080976068271784012) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541484) (lf 9445624753240890982408) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973581) (lf 13087801408) (lf 8707908146763358076998) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 139648580960286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 738675560435449868) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 108861181181966) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 5972860937) (lf 954842291477118992) (lf 5972860937) (lf 5972860937)) (node (lf 12953575583) (lf 8855392013067104190508) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1153059504457252902) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1107966880113000468) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 94560953106460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286921) (lf 131953475846196) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 9076437670186895654920) (lf 15772246187) (lf 15772246187)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 8707755005684329529380) (lf 1335431)) (node (lf 1400875) (lf 95662746484764) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 9371954895824997842998) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 8781325793804024987656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 116561319460904) (lf 134156257230956) (lf 11476787339)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 14362001486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 82472767504396) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 1144026466477916236) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 1008911876090232872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1130534357884059662) (lf 16980353237) (lf 16980353237)) (node (lf 70927023743041) (lf 9003056021156922195982) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140077751713934) (lf 7822230214356251344912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 8855301942174068244526) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 17181925504) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 7305649325995941199894) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 107213926793244) (lf 135251071254566) (lf 4630683653)) (node (lf 103915460010125) (lf 105558351282204) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231113) (lf 9371909865326282195008) (lf 5302231113) (lf 5302231113)) (node (lf 140203907735787) (lf 101164197019656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 13087637548) (lf 8560262128882793775160) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 9297978755151535980574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 138552827412566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 9076626823570268815372) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5838725143) (lf 14362632278) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 1080987063388209192) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124345056) (lf 7305649324896429572116) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 532497) (lf 8855355968876922372112) (lf 532497) (lf 532497)) (node (lf 98531217821735768159698950) (lf 116559910174766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 1071965573368102982) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 140747555733526) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 123156241842204) (lf 118759604551736) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 123151745400860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473472743178256) (lf 13422411848) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7584211049) (lf 9076626821371245559816) (lf 7584211049) (lf 7584211049))) (node (node (lf 96216999387271) (lf 13087719478) (lf 1153040260453302340) (lf 96216999387271)) (node (lf 135802505339063) (lf 10603839518) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687688) (lf 10402988040) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 90169483231246) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026205551422750854) (lf 16912769148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1135012671898681516) (lf 8264961094718503436332) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942183) (lf 1130537657895387172) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 135249863294996) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 138548129792016) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 7822338320538517733428) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 1153055655428358260) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490139) (lf 8781623039076013375510) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751602697) (lf 878307491057238046) (lf 127556637229126) (lf 2751602697)) (node (lf 3691421747) (lf 1144046255204073500) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 8265096220299510841420) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 9076770936559321677832) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 13422362691) (lf 9445777909713082318918) (lf 1140957193)) (node (lf 3825655861) (lf 1008900880973791272) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 85221546950668) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186097745982) (lf 140747018862606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573028832359645192) (lf 7084261372214724771856) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 2056260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 9445624759837960749076) (lf 3424553) (lf 3424553))) (node (node (lf 819750800901554310) (lf 112155286634524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 9372080995515052818484) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 81372987424776) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 101166076067876) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 107212047613968) (lf 8560262117887677497380) (lf 1597579)) (node (lf 15772000427) (lf 1135002771930857500) (lf 15772000427) (lf 15772000427)) (node (lf 120960038027404) (lf 109964048269376) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368016167116) (lf 90169080578056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 131952334995496) (lf 135255903092846) (lf 1155085)) (node (lf 103916265447589) (lf 783713201815928862) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1144037459110920270) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 9395798028) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704491029) (lf 639043) (lf 5704491029) (lf 5704491029)) (node (lf 1548443) (lf 13422362664) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 10403086356) (lf 6510338127) (lf 6510338127)) (node (lf 70926889394241) (lf 6051207677487115059220) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509813789) (lf 7379562399781945344016) (lf 6509813789) (lf 6509813789)) (node (lf 1663171) (lf 918829986730311726) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1153059505665212472) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 91269531746326) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 107214597963804) (lf 8707691956389057855526) (lf 11074084997)) (node (lf 846771849111306380) (lf 12885426204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583948873) (lf 9371954901322555981888) (lf 7583948873) (lf 7583948873)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828891447050372) (lf 95668451000366) (lf 8707908139066776682552) (lf 918828891447050372)) (node (lf 65424633258023) (lf 105563719991326) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 9372026976508780085344) (lf 5973401685) (lf 5973401685)) (node (lf 1144050110474928310) (lf 1152998479011282956) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100615985488019) (lf 1144031966183538774) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1135039055815114792) (lf 4094074925) (lf 4094074925)) (node (lf 794713) (lf 1044920335768289302) (lf 794713) (lf 794713)) (node (lf 1157563658807279808) (lf 91269397528596) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 319523) (lf 1008885487811280912) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 8855446057362144362542) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1153059506604736582) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 891795194289618966) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 131954482479132) (lf 134152767569976) (lf 10134560903)) (node (lf 131403384971407) (lf 139646433083420) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 8855446071655795523656) (lf 14295916691) (lf 14295916691)) (node (lf 8657969257) (lf 1062924286098440200) (lf 8657969257) (lf 8657969257))) (node (node (lf 6420178585566483398790) (lf 107215269249088) (lf 1108013059601662020) (lf 6420178585566483398790)) (node (lf 100617327796375) (lf 8855401012569777553438) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 891797947497889800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653533) (lf 8560027918612425900046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188425) (lf 17046683715) (lf 188425) (lf 188425)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 137999849914406) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8560117993903508357140) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682631049378) (lf 810734797835190300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 1008905279020580916) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582792) (lf 6789032397843495747592) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309923) (lf 9076843001849941131286) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110510650499207) (lf 954870333990141982) (lf 140750776959046) (lf 110510650499207)) (node (lf 12282388627) (lf 783713199668396062) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 117661435084876) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 954875276826345539) (lf 9076870059731589120088) (lf 79724190736521)) (node (lf 35737953542185) (lf 95662746484776) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 1044920335097200652) (lf 1810525) (lf 1810525)) (node (lf 140204310388959) (lf 891790796243107854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269907) (lf 864770297587630096) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 16846094424) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 8707908119275567382548) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707295297670) (lf 123151745089564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 8265042165009354391606) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091627) (lf 7969660047360073564168) (lf 139104396091627) (lf 139104396091627)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d48ca52518b6a493e0e181fca49b0e5c0df85ad03de0ed415c848b0d79492e12580e8811f023c01252498f6e48ec0f65247872e16a424683b4a48b0df4921c539032549068a487b0a47f002400a847f055204ba91ec6bb0d7a16dc8cc523b8fb21dca91ac7b7246a172291cc4ed083948de2b68646894b15b432744a1894a128427e52358fb21f9a919c621246315b434b522f872a161c23583aaa45b1b8419a44b79386274c31689d8896b12d427584b6a45701bc8b4522988da0eaa3f5c2c10fd5489e2d4849507691d363ec874ca44b017c04442ef8b7a018c1e342ed85da0c8c17752238b1e17728d2c1bd23491fae0df87ea8ea71fdc3a9522189520f1a90fc00d0012053290ec009029d1fae2d0805703dd0f061ce83c08eab1fac3aa521b87f6022a15bc06907890ace15b831b0565486628792178a5e15223e5c06f0f951fd625383c08d4b156435287dd10021fd20aac4e709c20ddc383415182aa00540a8521585fe4842909c1c100860772908c30517a53aa675286571d51483e3448a648d3f143c34dc4d10a9118a634f855f0d351896314855d0c494836289872f0a99482e28884268fdf202c3bdc7ef0ef548262cf85cea40f086412a480584aa2014403877ea40b179432352038cee1a62900c64f0cd9065618f83190a6606528ffc29117dd07fe1ba837903fd47f62ba8024a3f704340a751f98ab61574323512184aa1b1489051f78f321fa28fac10d025d47ce2f28626a3e3024406f46bf8d921b1c39d46bb8d76159c35f512782fa449c27e51ef8b7e07fa8f6c36d22b915460d081ab13d5153e2a884e10a9d1e5e40e83170f421e5a8f5c2c723d3205c3c6c7fd0f19479e2db86fb0d71479635c86b705ca12c28f1c1ab036e28fa8f0c5330a91477e0db81a1035627828eec1b9035629ba8cbc1b9232d476e0c080baa3b3117434051d7812203828eac0f501f63a3a8e9c6fb0c8947460e2821d00491ebe02787aea39f0db41c351cd802e15da8e5c5ad07670e5c1d951c9872e016c1da47f18fd61fc28e3c279066947160e185bb0aed470e3258748a38304542508464a37f041c04551bd8b7601840fd51bb90021d2a8dcc64b0fc146de8d787be8f5f0e5c1d9807d0f5e1ffc3a451b587e20f5c67051b3843609a24d5c42f135536766ce828b1a5146061a6918088e311c44bfc8090f931ff43e4496792ce25fc0ce8974a36316bc2ed49f993f2110c4ff4e9386ba0e021d4c395075100c601880391d250ec61cb83b0a35f1ffc3d751ad89d213ec20f41d1837a074236ac6c30da93c8e02f808499a3059c0af81711e45333e8d68cd102b2333a8d6c16702be34628d5c5af0bb119e63658678a3530e542bf83e30751469e10d83348cf319e427e51a58516160401a81d2a3471a4c37351a1821a04aa060c53906fa1c2205ec0bd001603028cfc515083d467636485350d661c1a8cdc3470bfa1b620c9c17d03251ba636483710a621cb438385b7069e144c37485e50261466629886c90e5a0dc43844c3d8e1e330a61cd199187e30e43878c3ca333466465f87131979466638b871d1989465e0d581b714750e4628c86e882631b1c37386e90cee164c2bb412d825a0034098438f838200fc2cb82a703c502361c88319071d022e046800901150f2603683c88eaf1ff43ab43c9873a12b42de83c8a32b070c16c81fca32716040e8470586ee1c128c8c4a7078d155635485550b9d463e2c785daa31b19dc16e86bca3170a0419a518984f20ba28c3c01b029d02960518a4f014a28428c2c10d02a51c2e364870aa30704540a95181843608fa68acd171a2a13f28bfc76b0fc51eae3ec87aa8ed720043b5517d8cee1af28bdc5b322e91dbe08783348e831d043b7409d830202728bcc09901c145de2cd859d213d0f0e1ce83c2a2eb0e741e251738b7217041355169873a45a28b8d1411a1545be12d8334a2db179432240058b3a00128b5c6c903fe16ec2df870aa2d317041e251678b7e07f28b2c1c303fd458e089814ca2c304340a6515f8ada1a628aec21b04dd456e28a8482a2b30e741e45157873a17041e45155838617040ff47518fee1d428a9c34f0719454633b8696a29f144420f514d8a260d4c8a5c6c70dd1452640087a48f9717040fe47bd90261f2a3a1c7430f791de640387788f9f1f6c3e751478f561f643b65145869a44b2382c6c90e09001600280010afe0ea42e791438f4a20043f1514182fa0604070513fa26e44f62f286208f0f1e1c3fe8808a277086c13545e18ab61ae22efc5df0ab6178289cc5670ada191289bc55b0aba191289ac5b70d711fb63a187ec92db0d144b651339022200a378c6c50a5218b43785131869a0e1a897c1c5038e0cd2896c21b048944ae20584fca2531b1c1aa861d0dd51d6e403875aa24f04540c95125873e0e8427e512388b2126a4b6c50d0bf21b623cec21b06a20cd23b8d1170f391da60d681b712d919363b4864b8ffe1dc2073c64b0aca1932072c0e50026039a3cfc81d07021d1e3a3879ea243447437b511f84aa447640c87838fde1e0a3bec8130ef9446e0868024a23305f40ca5117900e201288ac05d01c11d964098764a227206c3b3c7db0ecd20464098810a2230d2c1c3510f86a209023b0c81110261e6a3a2c7450ec1028e8878b6901462622887c0a1014e26e2886c4090839) (ReplayFast.packedGroup 6 0x1f0c8f78ed90bbe1944331845708263b825fec5af092a123c7728edd25f6157c26b84d50d6e4abc28786ff0a992b165608b0d25c63b6c76a92df1d924bfc01a87b30f86022c075816317fa3b72560d2ff25be2b142178c5515823e4262acac525be4bfc5868c55085e2b027ccc5870755315696287b30f8610bc04580eb1f322ff62ef84d70ca24c02562d2df25fe2c349718bfd203216bc7cb81892446058c80d90150bbe135c26a86670cc64b9c287901d202e1b8c3688ac497fb2c3497192df25fe3e5c560cc55027204dc5fe92f915812c3676b92df25fe4b947c9808b01d6041c586803b1ff6489c044818902b2058c7f6842f00a24b143d887b322921d4c06680031ffe3ccc7fe923f200a15f426a846707563fe2586cb0d25f22a12980c53b08a92c767fe8491200d2a1658e813715092c3658e8139161946fe03091bf01114bfe97f83cd1ff14bfe9728ffaa5fb13b42a652fb8b62177296bc36f031d3e662178f991f2214fc96b92c4a5f30dd40c74b8d975a04ec5c652f7933604ec4e552f584fe0462913d2271fed4bce2378c4ea5e300cc2cf92d124820ed2977c51509064bb6279841ea5d7144420f92e989da152295ac03325a2167c95a45d38f861e9a2e8c5d30aa61742973c53303214066218842f20314b9603183c2a5c7018c8cd52e18a72065a96fd225237f00ec8df52dd8752154c1d952d5a2864b5296bc5df0f66194496b52dba5a600d296cc59f07654b5e3e18454a5ab15fc2e652d3a36e1152968c41523514b3e92685dea59b199c2ef52cb9dc63b6c2189018a59344e435b52a3a2724aba926c735011948ee08691fb02a648de1ba92298a664462771c42f085a3b8a913cfff04123fb290ac5bb03f547be29d84d6a3cb0ae40a851a381ea3b5a8cdc5b3078d464e02d924ca2d74494951496d8b7e4792409c5b7246d201e2d291ee8ffb070c8b547f780b648ea3efc397244d1f6e1bf92148fb306f48c947d78d86466a374c6c723451b6e3749198874f1b0c36d41cf837a073a0eac1bd03a9074e0de81d2830b05e40c243a5872a0e920f8c395074d062e0bd818a837f06fc0f843b5872e0ed20f6c1bf03d907ae0df81ea8de71b1437946f98d8a1be237ac6c50de91f56361896c8daf1b0c36b43b7872e0eda36cc6c30db11bde36286f68f430f9c914478f8f421e3a3b1c7a10ec51f4e3ed87d28f6f1f643db47778ffa1dda3cac8070f291e4e40387928fa3204c3e8478990261e223e1c7f70f8515663ef855889bf1f5426f47d18fa2137a3e9c7d709bd1e563e984de862f1e5418b47938f260c5a919c6dd0b2648ca963c56d0c414b162d6805b085e0eca92ac5b9078148662659218a3b3016c92a42b7873a0ada0ffc1c303fd46f60e191bca3971b2c8ec51c18742470201ac05b239500c601a803087231b1c1c851a5841e4692961c36d226104660bf81188d031b2c3404225838a0892381c6c90e051c1e36487068e131b2438441fb838607ea0fcc1c303f1103e1cf840e83cb07040f241e38382078a0efc1c103bd07860e081e083ef070c0fb45f18d9a17c2373c6c70dcd1b9636386e48dc71b1c37143c7873a0f1a142c1c7050911961d0846483bb07040ee419182fa06420cbc17d032d063e0be818e8dd71b1c375516780d6459a256c5bd0959494e0359252a33b0ddc8ce40c18d9203028aac06f22a944a628c9128a5830cac19282e8a57f0c2c1a5830ca55700942b481fa8493034401241ef8b4206fc95581ee8487090c18e8248a57b018c8ac52bb847a0cd2914c03724514ae62dc917485df0fdc1ce84a705dd4ade2f2861ea56b49041d9426383d228ba0fec061038646f42dd825d04c607f2959c287025d1e66030925e8eeb1e643ba41fd83fa4ac61668334a55f16dc3fd51b9a3721732956c09901c54aae8dc85cea553020c00580e2a2cf070c1729166a54f070c16d85bf03f1497e0e1925e8feb16f43fa47c7900e1f1a914c3950afe48a294fc397253d45f62df82db22f94a960369156a54719e427e811508c94a860379156a46f48dc35b45558b3a15528fbc59323ed0eae1ca83aaa50f06fc0f7524986a60cd28f7c1bf250e093492447fb8df61ada3f4c06b03860b948f745558fd21fec2aa47cb83861f2a94fc48f07691f2e16c87caa53b01a48ac525f8b7e497a8e9c5e523a54a6e8a19208a3ef1b7430f474f8e9e47dc2e65299a3ee1d3a910c06d24414a5e23c84fc895b0e7403684ad078d0f161ce806307894a5600d80e8a52700f404452918e524a3e298854c8f23204c3c88316a51b0dc4395838ca5170d4415a52898cee1ada943c5a508660eca942c56d0c914a0e01e8084a5030e742d983f9078949fe0e187ca891300f40414485890a138c244527d869a08fa93dc5db24f3157432452778b62176a93ac32b04d149ce01d8088a4e30c74134526f85ba054a936c4ab05ba0542150c2a908fe1a7214cc2a105320cd2353c6750d4d48862d9839d07ea4882935c45f09f949a62b4856b0049499e1678334a4770e5c160922724aa48ec3db52658956054a8c8c39d0b620fd48c852638cf60cd2400c6dd0e711f7640087dd0ab11ffe3188cc88fe71ffc3f95261803602fa92fc2db03f949762f28648a4b7198c2d78648a4b348c430f51bb84460cd23d2d1bb0f49495e32885daa4ab06fc2d681eea4a7)) (q (ReplayFast.packedGroup 6 0x6129e8c1df0b2e165437553cf8bfa14241d353cd90224e8a3ebc5090fad0a4e3448292a79714bc2a653c98a621c2a3e4c7c908e94f1e35686b10c1e4f16301857685ff0bfc74953c38b26187a9d1c52927454f061a186890dad4e369c68ac2a77f4d8424d538f86aa4e3a9dec5110a914ee605893b88a5714ac1b493a2a77718bc37b53b9815a00923b8c3810ee21b629dbc0b502154ed6394854ea76714c4392854a85270d0c14986d6a71f144c9c753b18b7607e29d7c63f06f609ac9d6c06704dd4eae22f8118a753080c81753a783e6035c134538f8e5e4e3a9d2c72f0a9d4e8e31686f6a74314ac065818aa73f08fc9cec59503c54e6e1a69378a7330dc41a6872707194e5e1a69372858b07a41625395a5d2108a9c9c06700494d4e2af9352a7230174074538f8c26452a9c6c19914894e2e02e930ea713185405a8244a70f0aa4314538580da45823f7c7ef04591e5e36286a304ee1e5a9c1c34f26e54dae1bc936aa70316f41e0537f8e66331a9bec6350ded4a563518cb29e3318d40658fe7252a3c62149c78705254dee1958240a6f30dc4396838ca6ef046c24153758bfa29d23e9c7d310351e5e3cb86f8a6e70db41c6537186da09ba23bc47709f94dbe35186f4a6db13ac24053678a5e4d9a281c33f0a06029c0918184a6d7036491453698a1e152a9b3c4cb0a954d9606c826ea6c716d40fc53618f9e206a9afc5bd07894d762cb81dea6b73c2c0c48fd4a6b3103c27e535794e64d560cc8ae6a6a715b430f535186d60c1c888534f86d2062c37a81330d420baa9a6c5fd1d8d4d2e2c881dea6930664539534780da0f0a993c03f03c14b8e1fc92e2a45f00e49939147245d446e032911aa4931a7434b8279249148ee033923aa52b019494a8156a68b14dc0c9431784aa1e0c18b533d888a112c99e53438a621c1a9a0c06925713e662378f98a3ef019c8fb52d58b42173a942c567250900ae01583e925a94cfe02181e0a67b0ea499dd24100694a8e2c592a2a67314dc88c53378b2246c233dc67b050946560359194892f1f3424b45d180fa1d342e8474f8b3e0f7c01685810e9d4cd62f68224a66715b42ae869ca66303dc03e474f8e9e01f2997c4a3093e13f2996c2a503c54c9e1469326a65701b48bd53298b160ea2993c58903a54c962d2802901f210b43d75323881217c2990c27905d54c7e2d3804d01e6093498ec07d238607b298dc5b326330fd42ee53178b8207ea11bc29f046d4c561fb808889bf1f2426f53138b2e078a981c03907a24c0c0e9531189c212ca987c03f01114c362ad81e0a6170d448965309816a1082983c05d01114c162c881e0a6071dac3f192088ba31f9c2e8530189d61522145c0390b164b5414587ad0e82074a96ec3f901114b5623683aa846f08dc0ee52c9807e090a962c34d070e0c941224edb81ea3b6a95ac03f03b94a060319280a56703fc04152a380720eac0e9846725654a7e2d0820b03d9109e3c582c6884310842728426a5371bec95152978afe4a6c560523b84ca16ec8b24249821a09248fd51f784ca48528f2d2d5158111f623e9296a37f15fc3aa8ac0a2af016494f4007800e3b5a8a1c2350bd21ed2809c36b07111efe019841508a61f043df9149235e4b727cac65720052ff62df81fa8ea7088c2bb4647831212545694057a46a0eca003c0f517fa015c00383fb1ff9033e01d8082800f001c7ff40518dc21892003c64700aa10bc003806100ae0f2c2cf83b30f621ecc8d791490ea61f8480a8ff90afe172432886570cbe400480490030b7617940fd91f704963ccc02880cf1f26061c8fd4bfd800e191c1d6805709760ff45fe925325f12ff600380610c8e10bc29f816317fa459c7ca4bfd97fa058c7cac1751f292ff65fe817520252ff625d848d17fa48ec64950178aca187a607c6a3181d2c362f687b581260892028c0512569191e32380068eab450c2e4464780c2455c7fd413d86e20e32066c36f0719001e0038ed6811f16dc96440079fda405c02b83cb000e0fec96287b90eea1ecc3e1875301ea10bc7fe8ff90a7e46fc22a84130ca2400497c85ad00aa023c125824d200616bc92e400780ae0f2c80b8055085e3fe4586803b000d023e8f280ce800f3ffc2bf92c5235e1f843da87550f661d4c3d891490b5a03d402a842f0b92405490486510cae197c8009003201217948fb8f33000e3e4c02f808e800f195c8018055085e062406780cd049607a4003813d092a401c2db8646811f47ec08681871242247404751f7806e0ea41d5841108de47dc80252ffa26e46c280bc057202e3ff41fb8ffaa02f3fec80b92f982c63e4a80bc05f202e10c48ac85b92005405e02f853f202e4b7a8f2c18723ca06fa96fc16b1e654b462d7858d0cc6176a95ac189019d48fe20991a8a3df174c22951bf806a46dc228501d8b1a176a80dc5110a8d40661bb833498172b4c09a8c0a811f023c0665017a476327280ac57b0cb617227c8c05f23f53b9616781529dc70aa42404ee18b72456276ec50f0905191e328865f0c8e1bec8044edb8a7e115276cc37d1d9314e488c4c558a2210725fecbfd1e7205d479a4bfd82d205ac8054057a37e015a586cfff1ff24ad474c4ac5824a0462560c03325a1015e97f92df161a4b8c5608edb158a3b8c04580eb1daa16b4764805717fa0ed40b187b31dba) (ReplayFast.packedGroup 6 0x37060028cf301ee03b466b805d1a15069e0d389a49b4f369c6e083d107ce36c26d3cda11b4e0f6c6d24dc19b8236d2a12c46b125d37061e78dc0a83b0f5c1f18da0a83310bc44a489d90a221f40ce88de90e320cc438819f11394cc699881ad266205f443b819f11cd505e33485daa66305f44178859035221123c3c1210f0d4c6e9258024a4b7179492d5269879a369a925c17d106206644374ee386620c9c771488390b2066444151fd87f617728e2c03f282d46ae2c691aaa35b0f641f28da0a357198c8d55169847e18928afc3e51b4d3b8e135941899ef00a40178cf699df16d42ed4917a2be18823d0c865033e222a3a7c3f107c6336a3a0c401271915562b68626883333bc67c804f0e9d07be02783b483d705fc022812a809717948e24005800a012c0ba8d70814308146a5404b800a02846c0817f02fa10640a7814d05720b6416e8d5b1b2207ac3d08741122e07bc47d804d0fc6335c8a4804a83d713dc25d84f1095e0e746c885a1091605fc0c0817d07da00940e08d4b0b0208140f7855500a61dd4685924b03d510660028d330832057625d815d0f5b05fc27484f702563b8c0944419883200123d0c3e71ae91d06102820b1a9600fc66b44199a66106401e815d82ba347a20ccd3302ca335a025c03d1aea1e8468f400581423604679817d083200140258d790b3e1d0466b803f1aea352c1e8820f040a35c46ad8799158250746c887a31a6646bc02c849507691d0610882130416352c6b88d5b008a347c0be941d2851012e0028419014236043a08cd70422012c6a580451a3d1d0600284191afa02846c0803f07ee352c10291691ab5012e109820b1ae2356c3e59428800b02846c0800507c635d2002c0a11b02106448b802719e613ec2748005007e00f46ba8d4b1a3e107c56084150f5a1d040e9811d13ed00160508d810832009c6be8cf319ae00140259330922f15fc6ba48fb8b3a173a172c1d7047d012e3a59149158235d2002c17f02fa013c026804b1af2356c69984a902ae0b946ba8d91082a0012479c213042235c49968d4a917b05fc0c0857323f910660508d8108320cc40bf831f030222f401281c10386158c2b8823f1a96356c2d0820519e613ec2748d75083e0f8c8f286510c4522f667984fb09d235d420f853d882a243a050ccf3083213ec0bf84e90302028445e8025073a35d46bc841f082a0f34479853d1afa0fec66b80f90216209a29ecd750ade163427484f7097614f4334861f0dba3634240846b120114f625d84f109d236542a3853d120522f618f8331038208fc2b881c30832163467984fb09e20c9c2748d75083e105431186690cc636241358709117a245c31a88fa935705fc0c09268935309346ad40a19aea26a420c8cf3235a1054050858d0bb635f427884e90cd236542a3853d190502864d480a10b664c6c6bc83ff135526a60508cd71aea33cc20c8331064e46b407c841507ca26a41fa8d79009e495c2d785b5263636246ad826b1a1610b41268b9ea4af163492b92d11b11495e21692570f7d26a60508cd71aea10641f28cf3082a03e48d6858d135204142ee931b86620c9c0c0817d0b5e16d413580e8814310640508d7d07f635d42c6817d263635e41e6938c936b159431340a19aea00fc01e8d1f063e0cc411f8cf309d213dc25d846d090646b420a83e1284a292462780a1010226d20b7c16f1a3d4c961e583f5264a35e2a15c58d0bb926ae66b83d919e603e46858105135550a60ad8d32915705fc0be814e883335d46798d85115610641148d4b284f011468f803f02ce335a20cc4e909f610946798d8508320c7c198824516d15096504803d0306347aa11c17d2719337e1e68cdea8430f2c1f893411b691e961d487a500f9507e0c0817d04ca03a2a0ec2d9243d506e2da81faa557070c9555419830205f407448ab863e0cc412284fb09d2361467994190846352c11484171155506618f8331048a505e0bf8181282d470e8e1807ca82f07840e08561004922ae0bf8181115622b401245cb8ed61f8c2e554158aa225f40cc89728dd3145c1a986e8a8270a9c0ef54118c0218342bb540f8282051c012540d844209baa05c39f0839502630585ff0aed501e34686910aed50161ba85370292064aa01c5670ab61a72a00c40507fe16cc8ac53ff86ce18d4890497786ea05140c741b389e613b425941a7834e25ac0cf8976834f06cc0d389e09c9b0f341f28e4ca7fb0f941f18e82a7f739941f890e092ff156c2b286270cd91e1e2828689074e25fc14a44758bce103a14ac459097e11d20c5c369031509c63c3829484db09c4192826ca7f3184420e53f788b21f429fac72927e318fc9f853f3a58209aa9f8c37b0e114fbe28985310e4a15329f0c51327c1447e31a911f0df14fb61b6826a83f316fc0fc53eb869e1ccc1c6413b8a5a0da4351813aa7d3019c0fb422f843217ec053822e901308640f482508f931f2440453e786d214b437b53e59d4a060c7a753e3a0b61b7482f53d58b2a07829e7c50d0bf21c3c9ea86d89e331a8c78c4503868a140c3448763101e4f3a9f0c73322954f7e28486d8a22707cc185467d8cfa119209dc13b0df2062e889818aa7bb1cb494753db8b2a077a9ecc1e9049d4f5e2889290a6cf143c9b353d58432200c405877d0ef61fb4128822d0cc3081433053d38e8a))) (q (q (ReplayFast.packedGroup 6 0x194468789f519fe33c4676859f253e19dc3258d050fc215f42e649f5800a041403380471b82069c014807d0e92192c6c087bfa53e356a20cc651000a0eec00b80191b8201cc0d38d85282215dc2ca860f08021efc20c89f515e6029c58d45d18ca2069c2db85d11b6a33e46b08d391b7600a41f891c30fd517460d38ced005217441ec8d651a7e1fdc6e745d187be1742676ccff19da33c468383df0fed34ee0828d1580e63452687cdb519f200a41f885d0935313c4193832d09ee1a0436e8706931f15fc1d448f3a85e187a3dfc3d907e236d2082c07302091a962d381ed049a342a1ddc073000a01a4082c1a7020a50c20d3cd8500e20eeca1986a519aa001403581a68d4b36041088d4a8777028466b41a780e234cc6c082111a96165466a8005001223cc0ad8d1e80e34b446c480a10d4a335466b8071000a35140378d7900ce342c21986a519aa00140508cd700e235140338dc1020a270a038c0710b6216343528cd5000a00240f180471b8213c419392d124ee4bec49f8d890ca2069c1e58709060e1aec1dd92db19e635e43df8d7480e3263c0388d90931f02843528cd5000a01b403292d11b12342c6bc800500ca0c9c035833104d2370421989a902022632038c6a519aa00140508331064e05f44c785b30b6a16bc038826b1a1d263e3528cd5000a0024982858d03c600640e0832d09ee350c69d898e9a8b356c1038d70931f0c9c19682eb09e213dc25986a519aa00142c680a11b820cc418f84e902fa176c96885dd0cd21c242a3838907fe01bc034810904d636546db898e9a87163427883270bb64b442ee86690e1236241fa8d950dde4b6c6524d3b854e1a049e285da99ab010c69d46a58142335c0508ce70d4a352a49fc58d282d1a962da858d041a35c496886a5282e1622352c331064e4a9c9d6925e8b130c9c27892d10e1236546c492531a6606f42da81c30b1a0cb427b8d91288633542d186ef1af212e46c68681072e125433a85890d4a24fc2f1857699ab36449298d330b6a163427884f70bb6488c3318d890dde350c1fa8d7d0966124466a4d439b12364469984f109ee35e425c92db092a3262673cd5b1a96080c66b4cd58dde32e2669c7f10d151fee07a8431285905763fd815d19cd272e02081029337057c67647fb8ff635941018d528ff7082c1088d4882bb33541028cd281430c9c3fd805d0662018413480630012057418f8387287a272c04581071a76028492d899a9a77165411d81e093971fec0be807f28291fee69d832702ba0c7c1c3833109e213a41968005007647144d588bd0112020c1e58d19139615342a483fb099e028492781fb05d61fec13749cba662272a69dc32702ba0c7c1c3817f0302017c002803b238a34ec05081c322ce00941ce805f02fe13c427b817d029e022425784cf266134ee02f800500760c9c0ae831f070e020c96e8d1925a2266ca1e4d31a282346607f8004971b09342198b8d153d34262788331064e09cc27b84b11a7634246988d391a863514246824d285105760ae8d1900be34ca68cc15d02fe05f4002803b011226ac8e2945d07f61eb468c814f029a0b74a2d4d199a7605ac68c545d8142465469951c584764712934d2691b69516e27884f728b30fe41fd84ae82bb0574a2bc00900760012a29c0f512f10576a29815d00c20284968858d00c6018402e81811366274497d85b100fe176c8ed861501710576a2980890106001407f945701420fec0ae8d7ca8af05fc0c081c324be00941ce84f1026613dc25c817d1a1635e46c8842f0c8d2746278813309ee12e4193833104d2342c6bc8d5b1b1236444e8824d092a2eb2050cd810142356aa29c59528a60782a2ac5b70c91514e11d89b389f613a420f800500ba018c6e08d0b19e635d46bc842f1365193632681d0a8a30cc418f8181017602f40218240a89f0f4c1d9544d81d61ebaa25c17f0302070c0378024a893107405f544789f613a420e80bca88b080c03e51e58b4e195c1f1820523c926ce20a83cd136601fc6265443a4a616d427884f700de497c8ba915907ea12caa20c06b05b207daa1fc9ab22e950f60be943b9576279651b81a313c92aee0d68199157550861ec9420a873002407454378ba60ea22bdc57b04161732a1ac06701d14c5e0be8b1713fe0674546497b92f606644b84db793b21c644d341a7834e50d46db52f78a1a0d2436c52db885a35e278cc42d25b536de1988327000a019c135805d1a2b05f4687c10b01c9266e4cd89d1886210bc6db49cb82fe06040be938d010200940be89cb108206ec42b49cb835a26fe0cc8874937b01bc98b40a3814625ca4cdc4fb09e213a427b8d15085a343a0d3d43506620c9c0028dc104de069c030806b00de4a9c08284f109ee12e46858d891a6635e46c88431092a26f20d3c331286a0c9c1378dc1034e04146858d891ab610c4126898c931f25ec4c789bf1336272c4e892f71e31069e08384f1286e37042748549034d50de00280631b821944083921b034e14eca1c5435a86a041ca1b54399b02342c6ad8d79085e0f5c96d54378cca370427884e90a9a069e0be81a7286e25940d48970a86f06d40ce897a834f05f40d354358cc60014033805d19ae50cc6e0817d0216259aa19cd5b04163602a18cdc11305106620c8cfea85f474c098542d831225e2a14c4331759) (ReplayFast.packedGroup 6 0x3b5c77382031bd110ce09b8139156904160bf818102090ede2dc8644865b164c92c41ed833206944b841d1a292263a0b7d1b903d900a603280e8804f0744013802919c613c4274817d0a9214fc66d83e1271a0ffc20285b3034e361418f8327262e24fc1c6402b80ba3462014c1d1005205bc03181d1005505be1e59457135645d4015c02b1b620f846d0402b879a0f546d24029805207440d384f109d200ac2a4945702fe06040be924b10e20092015c4f109ee05f4031807f00be12c45428d328053515c6c2802b079605bc014800482df00ac1e5945703a2069c27884f700c6017c258816f076e37020b7c17d12ea260409b8d328057074427884f702de00146e0806300be12c40158d811af234cc6be832d091e26b2196c3d707da36c2015c16f000a069c6c291ab064e0184198805d04d2018c6bc8d5b00560cb20b7d45703a205bc4d5806300c2017402f83b71b4e16bc2d889d11a110ede6c280298aa600a20b7d45702de0214a2b8d850aa607440318da7005105be6c2945702de476c0c080b90c3617620e8c3b703a2018c1fb9457287d106605a861e876f009c66b41d183a20edc0be941d271907460e883b702fa49a49c643b7876e515c0d38433083216222a9c1810aa5106603f8419000916266c281811366154e11d80b8886726cc1e581a7083200a66a58d75007200a220cc17f030203fc03f8d791a1610bc925889500490ede20081d1804e07441fd8cd683a307442ef432d9af2016c6c4817d00ba017c68586a51a6610cc1268773153e1edc09b83b683a307442d885b51b0a198c3348027034e0cb466b84f109d213dc02f84b90a9a135a196cee31af236246ad8d751a16016c1e6880683a350ac6c2416f830202e430a80ba82cb00648e6402b8b4a16b46b44027804e0592014c1a71b0a060405d80b90822089c11d8d4b0b160742013c027005635e41ec8029034e35d4017816f0b620cb44d5416f82de00a46ba802f005635e41ec81a706620c9c0be84190b12154c68580671ab616b42e88d8904d64b6ca2680e48ba3005c00c8d850b1a069c18f84e90bca198c8e98577026219dc30f86211b1a1044113823b0b0e352c0e8c3a9228e07422a9c017003200bc6c2802b1af20f6402780290b1a069c18f84e901e610bc03e87af0e96154c2d291490752362420885e50cc623ca2c4c41902de35d40178027005635e41ec804f034e05fc0c088bd0fb201f43a4864b235e464c6ad81c3004a1624a0c8d0a8b13069c0158d7907b21f64a0f8d890b4a174220ccd75005e00ac6bc83d9034e36442d4832d0832362496d876d0f5d10660d3802b1af2013c6c283d9005235d4017832d083236442d4816f0bca198c2c487af085e19241328d0a8b1305f407580f31a1609948f844199b2216a40bf817d1ab61fdc69988ab09160ed40a687b905721dd48ec432d9b220cb40798d0b00ce01946ad87f71a650cb66c885a9009e01f43d78749085e46bc68580650f7d05be014816f1aea36140158d7907b2013c0d38dc119e64c946c485af24ad05be015807307fd05960158d7907b2508a015c02b07ca35d2015c02b00d2342c1ce80272896356c01481a71b0a05946be83f52356362420c931e82cb00ac036816480570e74013944b0052069c0bf8181004a35d41f2802b02dd05960b28d3282df35f418f84f1064e13a40b783870a9214fc98b416f9afa1eb40b7402b9ab60c9c196919124420fd46c882f11a660b0446840279aea0f9400480050082347c0218d4b00523614013858902da35c2013c99b1af200240028d750086352c2c580411a3e009c01481a71b0a05f46ad804d12d2362498f8d0b228203ac03e874b271a45241fa802b1af925a62d98009000a003c008858d0bca198c4b4499b801200140208d1f0086352c00780111b0a00a42c681a7009e05b46b885891336356c6c48ee3100e342a2c4c5b5127e497c2c4499b8bca198c2d789698aee25a42f2800f00220c7c2748645285e26a24b4c61f016e18823f5c66924651d3e090811f12d100a603980290e9e457c014c0291b0104160e08043004900a608280290082059c68f47d982fa03ac07991d71a151db607580f322e1041601489f50eda1fac082839d2896069c57987d88fd7060407580b90fd6451c4cd47d98fb201f2579c74b2292266a3ecc04d1ab51db6082839d13ea00a40d3817f030202fc8ed822701d62bcc3ec876d0e9a01f4023931a95e736140c080bf0476352a4fac0291b0a00bc0168cd51aa1266e20891a91ae91fae0d38d85044e08ec3ec8d4a8ba335e496d87af083300bc6ba43bb847602fa082c07302fa1d02014c10500520014198832700ce09ac68a4029883236142f28005020a019403383bb034e50842e880291b6a359469f87f728aa373a014c105284200140238dc1034e00a43b9874d19ee01f2014c1a70776041420c94210ba236142f2800500ca019ca2a80291ac234e43f58dba80530014082806500ce011c6e081a719da00a403e8749235e1efe69987df1b211746002806500ce011c12587bf1b6a35842e8929e8f7f00140238dc10f7e33fc6b280290b5a4c723dfc005008e1efc2e8c005008e37043b9874d00fa00a44cd44199b0a1794002810500ca019c1dd80471b82069c32885d10832343c69d824b07b2069c6e08005008e0eec082806700ca)) (q (ReplayFast.packedGroup 6 0xd8c37c86a3027247aaa31d4631829324e292852919251be629286f894c304845304cbf8aba193a64dc0e721412efe5df8cbf17852efe64d8bbf293718b45d74c9b8c5e326aa4cc03b0175522e09c948aa92f0dbca4ac34d0719373e1bb8dcea92716cc2bb4cbf993e32fa981c375260552461b78774a66b097c99a548f863a0e1aa46c1211ec5522e1b186a323d61ee2a44c2f71829245e2c9891684af165412b548784fe0cd2a42c21b225a520e1209481808651fe2c881e2a8fb084482c4257807e078a129c2570626094aa3dc58f0bb6159c34c54798b22090a699c5b51a650a4e2868123052551de01e8128a8eb156c34c547386c64e8aa38c113050951be2c78698a8db003400a8082a8d70914120946980864c4aa33cc1528cb330ca31c6a3196151861b68774a8bf0cec1164af38c822bcaa2ec5e50b761912a2dc65f1c7d515e004812aa89f0d4c6b086eaa89b46849ef544b8caa4172a21c26f04d6019c8eb543f803e004405c543d86a61a4c28b86eaa8634f7c01f82aca85f0f2c44a542d8b1e1a5c2b385daa8530d2c8e74c818bfa3202a11c3b9080550862c8858f0565507e2c98626a83b15b42b286bca833164c310541780d609b2a09c1c5038609aa9f0d05b1fee08a474e53df855a4cc40f053cd8b2a188237cc6a30df146ee36691baa78b16342ed93c18aca18820a2c145027e00929ddd3ad00d609a268cc6cb1a314ece020804305654eb61378269275316ec9274ced99da30ea99ac0972669492e9d48cc09d1f492c0798e8ea753330c3898c3aa72719dc2f0869688b7116c243537d88c213f20f5c27906ea07aa9b7c55d0d2d4cfe29286a30f7212fc22c8139277d4cf6998933f05594cc61568597056127d613c89f49ac30abc2ca8d60a23f14a488f53299a860cd2992c03d02554c7e28c86110dd509461b3877d04a14c76032814ca637104c44a425586ce18bc12a531786de4462981c5370292065a888c36f222138c61b08367182d38b6107902e9bd337a4776820d1dad38767168e1d041e38c2115c2190ef608aa8edc5af23b54af695e8fff275238fa95ed2bd041608447f652f18baa19b2970c05d00c209a214dc32b053609026ddcdbb18754b762db84b8a5b7392481c8203201149a61a8829724d14af670f82051c554aa62b4856f0c8945c61a881d722e14a9e008802302554a8e03b8e42a38b16c48e286b8a53f0d8c9e652979eb2056c7db527983d238aa934c2330669497e0c980652231496640188110f713a3e6f480f91d1d495e66c8d730426360a925cde901de37728f8d1b10bb6476e2d8870aa3b30cac11f51d388ca13f28e6c5b10d7a47162af85da993718d464d4c9f8c62327a8e1c6d11e5946e602e92a8a357017c0a951938f1a0b228b8c03b047d457e0308bfca24709bc13485bb1f3301849274653a10a420432990828b9f0f2c2e74d4986f63522772c52512e93b8e1bc879c9d9f12fc89143158a12105c36c419182721a8c1644147828e0642127c24f062a0b0a676cced19811ff629c837d0ff93b2613d810d0559373e359870a9b770c1459c4db787961722123c351048e0ab26a4c6430c8235226dac615048536c61bd864304d616fc67143918c220e426d3c52926f936960e38d509b4318fc06042bf8d9a087c19a4251857e09426cac5f9043208b206ec17f04f61e7206dc0dd01b5364603581fa9b1b32c425f8ca89b131a5c1584d818a2a10726bed40f032535e62f282408ffb1ff40338ec89aeb156c93c41eb85620abc0f583348ea70cac18e83310ea535c6195831d055d036e06d80249ad3064c89381529acb09f43404d61855e0ac46adc04503c12d9e2fc8b669aa714242868a4a9aa309ec0124d4986a21e74897827d0aed1e460308790950b1ac45424d4584d634cc1374d438812102c1124d3f89d213eca2384228ea744bc3a983349a77010c9824d3186ba34c269cc06724bd34ce033924e9a1f2f046878b389a630d6c5c74d1984fa0cd268ac39d07f9343e0f48c149a17157c2ad86bc99e70d446794d098326446403280e29a0f006c0a941cf8ed6073a682d4550ed933fe20292bd07f933f603081f699f7025c1124cf98eda51540604cf783ae090a679c24119e30a5c19a4ced8e3a32ea671c53906fa1c2a579c6430aed2a16356857693eb0dd419a49d1843e17c2139c37904e526ce279841c935b17dc9ef42478656091a31cc6390c7a15da4d4c44d267907be1e881ee8af716842bd499b8b164c0a4c7c3d7252d26061eb92f092eb0d9c9dd41ed834207b24b4c57d11f523cea0e926891a3019c69848bd809e513a3c3c3430f0d22ae0898ee48f7f14b43df47b986c61ee244ac039265121c62cb9412900f14149e047f7806e3e623fac513276508de02182368fc30e743fa47df80b21f7a14ec36f2451043e14e810e8fb30d3c9f047bf86d21bd23dcc52526dd1ebe29883770e0d1e4602e826c8de71cfc06044dd99fa33ec27e42bf90221bdc37984dd057e1e423d6c325063209023bac73122a51dce29987350a991db629c837d0e0d1d2e88c938c8e9309ac1378091272519ee2468ece86230df497042cb8b26012a0f7c59f0afe482401787e30fc245248d783ab097e07ba164c2cb06220b220ffc1ff0325043e087867a8d4b45243b592a28ba3017c8c245899bd23bc41058ee68aa7) (q (ReplayFast.packedGroup 6 0x35dc8df84152a32114c6bb91bf082a137c2cf84132a361944a888d0d085e015aa8dc9a5294e372426f9234a37f360c4d291bf294e114c1d6951106660c84364923509be027c122951b007e44dc0f0551b9b0e100432d8c50a46b1b3419983290d92191407385bb04d146fe6c18453237e19446bb95110b3e15fc26f92351a19137e8fb8cf51aba137c105951b19b148d691a8dc4a37f46fc6bb551d8b76193a8dfc6512a22360c2cf91beaa370174a8e44539b1626946bb842d08a65484a8d551f81fe033aa8dc9a51b0e529e36686c7294d114e4d28d772a361944a8f8d7719aa114ca91c41519e9114e6bb842d134a360c2bf83ad2a223134200952307524524229552399aa00cc67a4453885a1694a8887b10f820ecc229804701d60592a8fc9a51aee19b4a8dc42d0d9a1b2c0e085912a36164421686cd0d8e547c30f8d872a43104c32a8c6eaa3f54442ea8c56aa3b03fc0b2551b924215da6e2c055085e4b6226fc4df1aed13766e28cd509b936ae2688b3889bf36ac209841509bd546666a8cf489bf137c67a532da88a541226fccd51b0d0a5622c84df052936ae4d28b22841335741048d7280af344c6d580550afe015a3abc045265905de3ab8176aa2f0f641e68cdc9b4733841f28da2934b13e4273841f19aa10724bdd1dd12ca25ea4b8d197298626940d68970aa2354446bd9513879a35daa88c3cb2a225384a895511aa2234dc1f88da8aa2b524c6ae4cd38cea334aa89ccdd2a230f8c69b83e519d20f2ca70c063261d34de0e085911a6d1b0636586c90b7a1b0291fc02f247d524e36686cb073a53823fbc6cb0d92524a1e8c3d10fed33961f68ce4a92716f425386b69a831014254815f1a81062e296818a9a6f1b34365839d29251b0625386c0857b0af41608d36aa1f0c8419486c70d920e1c39c550d88fe1a5a4f0c9e1297352e4571550b89524d1aa84c3d707c6368aa83c6571b1553de2ad86b6874b160c2358413074950de2098585286e115a4eac34f29ed26ee16c81fe936f26ec4ea85fd136d26ee2fd85f913754bb628a92ed090d05be2d0816e939700f44e54d498d923522a82c1932719540e299836f032551a61539468a88b017c94951c9840240e281fc02d2889403e2d691c89feb00e40ea4e33a6d61922714cff51c52394c1008e329feb403c10682071fe9403e8078203207d54061069000a9ff145424054fd80c207eaa2bc01528ad53ee05a8242a9b70d2ca6d838a95fb17ec57e54f989d6152a6bec36f1af953de39986e6a91709dca4554f5869e1cc41c854f38b660f02991c60526451f2640386890f915276033941a992714846494d538a02354a6d3c3671b4d0a0e141949ca8270cc401385f3063e09129a7c52d269d1d26a0987488f2f0d8c3cb424980ca0922a78c1a5035e276aa72c4a929c953b6a7680bea99f0e740e194ce9ce3396c1f18e70a9df06bc4f554ed803604aaa75c31905d553a60098009017d539e71c9029040e414a6f7c0f51bdd539603683c6a9c7004c00480b8a9c317042bb54dfa2ce12baa69c3d31cb6534c73854dd86a61baaa6dc32306320abaa6cc111025553560e094d4a9af082c6ae49658a762592562c45f158927d60d7881e899309f426443df82fa27d21e9c3df21a60f4c87354d5838a0902a69c3d11ccd0f7e1ef83eb218d53462f98026a99f1704a0852318b2648c431354cd8b1e164415754cb8d4630d24b2c1ed0a7647740d7896485370d4414d54c986a6501c3754ddd81fa03ec6ee54c78a321072a62c12b27bd15562af8554a39716fc3f481fea08f02cc0124ac584f62b124dac595264d1a3e2ad89b489931a3c8e544c18982132462e447b89060aac240447788f611da256cce306fa12b40c9503d85660ac41a881e0a03f0c8c08c5019817e042a806c3770e1527860d281bb035e27827f9c32306320ad27f8c27b056938be01e82b49c4f0c64156408780c600fc0434cf1853e33c2710c6c904f2406270ece271c5e388410282111c3938be713821304123872710ce2104163fba713ce271c5e08041068e1c9c5f40f41018e509c4f40347f982071c4d389680f8e25040a08447174e259c4a082c7f8501fa03e39c41019046a98714ec0dd9197035e25aaa60c59b0b9952fe195831d056952f6a5e9027205e084c71554bda97a38fc1048e36a97b082c10390589aa344bc6a88334a977018c08453318ace156c34b4ea39d4608a47fe4d89a6623622262c4c1098a329a683c0131a0d3d7e2b985690d793ace75981831ebd52e60cc8a6ea79f18bc1a293cea96f4f6c9098420a96b072c80454b383322a5aa58c975226626b2a57d1330db1529619a82cd04d1037ea5280df0aed52b62ca81e4850b0a1419a51e985ba0c22142c2e105093d06005800901c13cd6a3691aa82cb00fc04140df82ca007c06f46f99e823d7c1028f34850b044c33f8284858b0d8c35186f923d20b12a55c36b0719377e88e82529afb14dc6be4cbf841640e265ec3630df1298608e8a60990b484c0ee803f1bbd3206126903896fb156c65f4b7984320cfc3c946d58ace1292144d1170daa1de43c982890459136e26d86d896cf2d9c6428b7d0bf632f25b3cb790bee2d9a5bccc8116f152a61aa8334a94f165430f54a5803a005c06f54a38036005407154a186e25252a4fc2f7058d52762318680a3d7) (ReplayFast.packedGroup 6 0x4de41c686b706d63e3c24a88d7026a220224dce91035a21da215c6330bea34ac1ce8f771a5a12ec2b78569292e4dac46f8429085610b43ca8f8b0f9a193c3b6837d0d42064c09984ab09363f2447146339ee2004400f80bb1d2a105407d88268beb0fa40d781ad292e239a1c9c12f10ca008c008812b072606bc4a245599162004400f8903017e029c74a43939ee215bc2b085130a22189c6808f86825f15bc2b08011003e0e4c2ac8183025e11bc45781af124e144c28886271266240405f934c825f15640c18011003e3afc05f8511035e04ba2acc56f0ac2214c41b846f02d20484858883d0ab221140dd88590a2614444358627109a17f487245598ad200641a59373060e20e4419924f107e07a4820439387262192266c1bb10890e4e08f81d590a606b40cc88e1292e21fa097c11f124d00d601a812f224906f642a8137105d04be0be854d07d100d66e3803508ce04bc2a684d2825f122c1908057065e00d42338023002236bc2378d2f025e0abc6ec8dc70b0e0e746df86c70ad200641d091b30796133c4a2895b0d0a133425c8ddb0b5215640de87b1201e493c6b741bd9b5e015c6ac8039037a1b1c2b78561072645243b587dd112a07542fa8411044e189c6e945598b520ae416c86a91ade1fe43db900e899b1b242b485730d720c1c0dd88ee806b371c4978daf00ae35642c386c90ad215cc01a828723660f2c266853f0d6e1ea46698dda806b233402b8d59037a36bc2c3839d1b7e1b242b785690726008c00c8573051a367c8d983cb099a14fc35b87a30f56376c32591af0b5219d43ef85591a8e054c16c82b91ade016c0df8035049618cc3278dd4a36723e41ce8dbf079a36ba6ecc0571ab2008c0088287052204bc6974dc79b5e0e8424094251b8d375e1cf83a11bae376427e51a9869620f283ac9610e26256a80ac39f27f10f6e1ed854f0e6a23bc0d688649f9306b442a4eeb905a06c44324edb9d2221dc0d6882e9d23068c477444b90be112c40f4de38e3a23ba441c5130d8e0e7c1d0888290fb21f442840f1885a10bc77540ed81da03c46f140f79bda03dc748487d833621f26e6d1d510590f6e6e683da91bf06b446f4dcd8ac215a42ed4d418a5e12ba441c17d110534563878960916735044a748ad915a241c2fe88b2915b17dc2fc88ac87b70f6c68a4c7798ee41d26e4c52f0961370e1b7933887bb0db48d943db87ba0f6c1f0839d07aa0fb48644d6d8a2614bc2a348838a6613f21f4c7a111050f761e585690ac20e741ee83e90bba439a6b3c0ff04850fa61ce83dd07c6431a1eec3cb0ad215842ee83d7079a434a1edc3cb0ad215842ee43d387a60f741f983e921910f3e1e783db1cb935062fb890e9a6f0de488c4d1d8a22502a68acd1511f1345e2a285432249344e1be872b1a230d2c1c64d03921e10e44904c8b8d9214c489245c9885a172263cc03b080931de84384951f551d5656083e30ea931be16992b098a317942f4826e960b156c2b2862293f7048408e89fa93e32c1408f89f096c719b41218b6296372a442e38ae693ab275458d83ed1f9606247834b1b9f92062478249d587aa0f5c9ad49a58a1e15224b4c08d070e0d3c39b45c9879a4cec98d457b967232ec2e38c608a7f00e41d544df8a26275226ec6a316890e96217842d1a2d015e26e84df00de170469b805700e60e949158d4122b10e960e084dd09be524c2cb857924fe0e9469b805700e62694a88865b1aee104c91f91490fc6363c29f925705b6364c2ce85c88a7f2c6c4b484050fee364a26fcd77074a544402b84dd1a6e360c32d923f22921f8c2bd8d5c874b361c1d28cd52a4635da1d2cd7709ba34dc6c18057005e01cc26e8d3718a210144d295110afe46a48a487e3074a137ca53853f0ca2530226fc57f074a544426f92d51acd137e1d284dd2a220704a4985971ba225a426f4c51934a544458d83a589ba34dc02b81c11b06361c10585952a29015e02b83a51a6e35ea1d2c3a509b92e962188d1089bb015c6bd43a5874a360c66c84dd1b0e14fe1ce86cd0d9607042ca85770b72362a26ecd770b36195ca88857f0a7e17243f1914915822e9427c84ef09ce13d426e4ba5aa22166c32b857f0b921f8c8a48ac10fca1f0c031803f2a32340c9598d1308623b6a29fc03f2a2213bc19483f7244a54121d2c39d134a544436686cb09ce13d40e08ba519b20e946d48dcb082616e42bb85971b9a31446e1848108d6370c27784e70a9214fc63b4c5189de0ca462843a5874a35da628c3f726821d2a1d2c03f074a018c98a43a583820e94a4985971b1e07041d294930b2e13d427384810826269463d846b1afd0e96209803f073a2694a8886cd0d96139c27a81c11b1616e42bb8597074a35b46288dc91ac531466b6806309ce13d41fb92931a3a121c97943a580c616846c783a5262a35fa1d2cc6f07492e9666c89a52a222e942cb8c5098df452480a4c518caa18ac2f984e709ea35dc3368d8f082631441fb8c791afd2e9601f86550c5617cc4d283290d920704a4981e11aee19b489d841319162e9431a8c6ea02b1f8c80a4dc9890211ac63d4c79890211ac63c44df8fee4262229c5f70bf22da202bcd77134a1b3436581c108a6015c2c885af0aee137c6c38d018826243a26fc6cd0d8e198c30f40579aee46fc209841500ae372466a8d0080af))))) (q (q (q (ReplayFast.packedGroup 6 0x22b4763853d21c9055e0788511003e004405d85130a1e15842b9869703ca0f6c270919902ae006400f939701c637320abc1e50ade1584313866f104e22b40ea910681e30e9c1ed81bd110615a42b080190022007c0ab85db0bba5184a7a938f07f603a405f81e123aa042441180f11051055e0f291990a9a14bc1d387a1004606f4441801902ae15a42b986b707b60e74008801f07d61004041938301d21f2444c885f0cbe196488243eb83ca46642a6852f074e1e842b485730d6e06f4441801900224e3404483eb07b20f341eb8e5c874f0e9c0de47ab87ae0fc472c43a786d64faa0dec1bd0ee60f6c1d388991042207c0d0882e874f07940de87730ade1584011801900220e7c00f80e9272e4dcc3378627066e0d2c2f9841f02521eac04f885310ca24bc28381850ec6203c4ad8507074e1a2446648539146214c09091a89147047c497489983ca006400881090ce2225e1fd8088904306640d58820874b0e940f2839d174a36e2442c39d235a337c66d47dbaa2e368a0dec1e52332209c3ed856f0ac2008c00c8011003e15342978533029e221430f8893017e22b47638f871fca060c0de48938ad215cc35b834d272e0e341b587a10f91221642f856f0ac20e7c68e841f0c4202d443ec82d088a21f2440c0b5083d209e413894e8fb715bc2b088810c421f6c0f2919907b615a401180110ae604ac09484cb0d6e0784a6d83070f42426468e88ac91030f6c01180190022007c9cb8881292e03a409584d101120422440c1e523321f6c1ed85690ac2008c00c80110256134494185d9129e209c01a853311024e32413cd1512b51f6e1ed85610ae654323e4c0190ad2459400f80e903ca0e7488590fb1fd63c745c690508f43235c4b086a3127503c600c856922ca07941ce87a1259607941ce820301e240aa3d0c0190ad2459446b927911850fa6282845902421f2201ac0351bad07ae83a88ee83cb07941f481eb0f42251468e8615073e144420f943f0be6009c64587da83cb1e844a281eb07d2156468e86650c2a0e7c288841f287e15a42b785f3004e322c32793730696008c00881290f5615840f2854d0a5e198c1ed839d09aa100407f8827000d1eae2b085730d321eaa0f5c3e90f4225140f587350ade15a444293972942193a442c88503d615bc2b08011003e02fc313889307d21e844a2873507b619cc90d8ddd1059224e1f487a1128a1cd41ed85690ac2042c8fe8672910b0fa43d0894503d61cd42b78569069e4dcc946864e83d723bc77581eb0fb73b6c3d089450ade15a49b5864e88570064002912506420ccc170c057047d07ae77581eb121e248421b88f883d722143d0894507b6134445192a703d63b6c1f4863f0032008c008801f25561e844a283db099e13441e5938f0e5214c407586510ac20e742b9837d0eda3b640c98f5f01fe10ac170840129ce198c44981e30fb638a47fb8039286d224e1a88d8883d70fa43d08945271e1ca4298863f0d920f6c2b08023003200442b9801f020e00140748c8b02160df43b6850f0326472c95384ab085646ac34b84d507f619cc2f988931146489c119823903d6078a449c5610ae61a5c0e482b31166225c45388990f0e224a459c7db1117409c1029058910b0fa43d089450e5214c431f83db0ade158400c8011003e02fc083800501d222cc645810b06fa1db4313850f032619cc25583fb09a921de20a8ec290db03a408441fd869a07f2435c0d926051e863d08d02906f0d2c0664469869611a23fcc019002202223d0c3e90ff215bc2b4839f106e107427088770c9e1e84422c0d91a6d20de1f485590ff206bc41b886d0e2221aa41bc845035e0fa430a85f30ab21fe4315886d10d620dc4178501068e2156a5793e6908b06bc1f486630cca18542f985590ff218ac2b78569073a008c43b886d10d620dc32788510a421c44280834701b20de421e86d91092200c20088110dee0d7c422818f1b8602349b991ab109b0c7416c8268889723cc64543e9a55215bc2b483e927de215468e88851c66112c0d5882c8897112c426488590ca0664445485f90be066444248558ade15842f9861f0a22009c64543e987d2215209ec34f0279215643b894487d321541f448ad915a255445c85fb12292156954856f0ad2215245bcde312b522ce2898c8a9163015c12048af9166256a440d3fd27f507f61ee81fd258521fe02b83330642090243bc1b913e921661b8872722a52156324883f81b23b6241ec27927bd0fae1ce90cf1cda0fac87a48398396001a3fcc1bb0ff113361bd84cc9067467495f838c8ff323bc3fc87a0904f228c46681cb116d1fe63958d130f6f1aa4185808c8f570e843b5c515090d1aa61bb853903261db416e808c8d0b06bc43246338252121a2fac3550c261b922acc5192029133631f826e8937383c1e68e0c88d30c1c809442b8046006416e926483ab00d4097850f0a2e145427384e9073e11f40ea439384f20c1c1b582e683ab15bc2b08011003e0e4c0ea842b030617d405f86271d8e06bc4a485fd116110ae42c843910a107561c9856f0ac210ac43581d50c4e20dc2fe8f86885717d40d785588727240c0d7884c83ab0fa42fa9497099a2162097c03509fe15a41ce8023003200442b9812b025e3ddc7b8839303aa11a443285f50a220f34215938d099e053c798849b069a) (ReplayFast.packedGroup 6 0xaec0d4882300a6172c37f8d771ae6083c917828b0b9207bc6bd45c98b021b1c6708ceb1336482414387e32292172429f428b841e160436584ef0d9213d43fb828b0fc623ec4b68dbc85170a2c3528d248fef083c145922f0b02139c36384f51336482414387e30d4a1fdc69446a589de0ca4a82810d007a1a9237fc05702ea353a2e5d22b03510aee41181a907da48ac1eb8db28353208c0d488211046014c147c209163d06a602980571046209c14781a9288a082432886ff1a9a357469085810b42172c8d241a986520c841c3820909de0cbc173819303520aec37fc3ed1b310aee37f82bb07da34f20d4c4ef09ce2c2c54081a90a922c42147c32900a6208c10484ef265a014c02b8321065e0ab458187f9051d209e029950f1b2d1fe627386c709ea1fde241862885230a443fb8b490bee2d3a3fbc5fd0bf22f62148cbdd16a617ec5f8428f80ae0a446a78d57051e346a148cd9d051a0a4469141bd8b1a06f23edc0571a9a33d41148d8688d716d47cc41bd8cd218820b7cab30bf22ada042c1bd29662832029c0571046014c2c08d4c80a7014c3fc846b0fb61fdc41194d71aba02143f3874d009a015c6a680fd207d02162d095070b99014e66c88230fee11ac3fc87db010a015c6ae8d4d1b163434a838581040a0934029816e810b017402b808501fe35746a688271b15021602b80851aba35346c5803b104f35dc8f28cf4904711ac6c147f788d6208c6c147db89de0ca41978d831aba209c3ed83ed268216e46bf8d0d0fee539488c8d9305e234d40c482c11569209e6c180571a9a35741028b1e90430fc467247f988d61fe427783291b0620843a5882387c635da410c4ef06524d0491d87db05b254123fcc46b0ff2362c4108d7b085a315a410c7f909de0ca43e595048ff348ac3edd5091b051bfe1f68d628d0b015c19984f90642139c363841f22d11726233862888d7365c23585b5127e177c27384f9083a199c9158d8b1af6544c6c38d77085a104c626446b9b2e17242d984f909ce13d4342893f2446120420e8d7f1b0e35dc6c7841307c211ac62746858fee48842d9893f09ce13e420e832f06520bc46ae8d871b2635dc69a8413058230222e4cd971af6177c33386690ae635746c38d8b0b9235da2b9c0571a9915be02b8d5d1a9a080c66c45698ad215bc5dc862d177915be31a8631196915a664c8bad0c5e32522b0c6ff0d6d1566195831d0559112e00880af208d10ae6688df902b2382a1edc9cb02510e96584830116310e7e4fd89f0873b00442ca804a83d70044082800483cb003490e41d583aa105c2098eb883ab3b0420a90d4837b06940d789dc80470c7ca68914a802300444168023036e23ba097c0d906f2457201ac37926c9007e29b8844803314c4381401183aa23e434289450046214c0088023003222dc4a74019802215a40ea85610bb21a144a2803507b615cc00c84d50d2e14bc00f403587b6008c1ce854508961ce200fc0350a22007c21f812e80331a144a281d50022008c287882319161ce44178018825f10dc48340199046143c8d99124802306f40ea83db002204bc3fc8019110a345a097c02311b206b4424401f8046237c4284019873a1f6a008c1eb074a1944008801f073e00642ac938f017d00660f283db0a76075407580230ad215841ce80190ae63b6c9b585330a9a143c26a8697280a04bc8b28e8d221243e482783d91e310e7e1d2810a83d70e94008801f073e14c40f58559271e40621cfc39f02110e960ea87f8873f079400c801f0a9a144c0f593f1018203a20eac1d5104e06f41ed83fb03ca19c40f283db1046345c194839f24520e94410439f8e5e0f6c2a1854507f607942b78561073e03fc336842b229e189a3aac57f0ea907560de81d507b6008c2a2885f0e72208c645485f8046214a413c1bd0046209c429c8831db5209e1ce8401104e07561ed802303aa3b6a417c5331db520a627384ef0a99209e1ed80230022007c2a288231a2e322c19087390cd2042c0ab8d1d017d208e011817d1db52086011889c903f0ddc38441d583ca03040118561073a15cc268853311061a5c43288df03d60754884842d21f107ae01181ea8f930d240c243eb86d60faa3d0c30723111d0677b8c81214114f61b6913a87d70c1c99043a7a0b6540472043a1a44e222c1008e2c8047008c0dec685128903c612d8c6e804715bc2b083db01e21cd439985450a86008c3108d1d115a36146c391248047008c1a681e507b603c42a185450e6a15a400f81bd0be6009c89283292a1e0e84a818d09232a44ea1d0c87d129d06f62158d1d28a2055c8924023869a0f6c07885430a8a1ccc39a856f0ac210ac05a861f02ae345c0be832700460e1a0abc3331161008e07883830e6a1ccc2b7856107b615142a1842b016a187c0f2839d004621fc89d91ed1a2e33bc46888f30e81008e1ed80190022007c07481090046133c044402387b603c400c801f03ca150c1c187350e6615bc2b08545085602d430f834d233215a401180110ae61adc0a781570f420c1c95581e326f60bc20abc5690ae61adc2b785610c3e22bc84c40f183ca46641ed8569073a008c00c85730742007c07884e10a26055c0de834d272e525c1c680e906d61ae40a688990972209c44941bd81e2144c2b081e50a2246642b78011003e189c05f866f104e)) (q (ReplayFast.packedGroup 6 0x2572011c90f1282008c47588e1110d008e9f780230a261c349e5888a8047144c38680229117243c38686c711d6257448e8937069e4e0c445912f11820dac065813b11a5243e487894a917f15c42b588be921f1c844a0871727de2572309c61329a9242e1b688e2920b2414443819b10c1241648288e182fa1b1c470490792ba1c5c4a5490591d606c44304903a9aa24fc0cf48f386a20ab2477cd8f066906d60da894091cb1ca43b6489f913e2182463c2190c6220143ea4209885e0822462c1ad10c122d6a6894d4914b14cc0c9489f833a221a448c51123c1223629893f490df133c2a74867934a143c9b6485b8e32257237bc5210ded18ce390894a81ef03dc1b5863306da0dbc00b8021029a070c4508887118207a409a8f9e907720ec443469b8a9e255c34d89409077066443046338c6603da418c1c3038240248e490628c670dac46944f58cc6400a20ec70f12e903de07b86c706420e342b8841d037a18ca20ec0f709ea250427c84e7083a242c21c891c8d371c444ae44f581ee0c841c688b509ea158c07b86c709f2139c2b8870d0e6a014c310869b083a20c234dc5630aea1b1c34c84ef09ce374434d88e489eb03dc1908387107615ac2b185dd01ee13bc36484f5038615d418386b91142364c4ae88d30d4624dca2c856e907703dc319c8a1033f070c0e08d831a9a08146ae40f781ee003c00e8017038a071c1a78335000a02fc01385f309f6531a07bc5630aea23bc0cf8633116a22941a583850d32227c2b5856310ce03dc2ee83fb0a9e224441d81c103963cf40b5902081ef17cc3398f55118e047407b885a90cf227c2f988e510ce17e44a586730ad6158c2ee83fb0909219e433886f0a1e066444685330a99229647785f3001e071400b81c7003a0cd427484fb2892001244fc00f004204a2319c6331169226e0e081c3074215ac2b185da90df219c0d78946906320c44a885fb122120c62fe85f9120918ce47789570bf2252c92688c4833f23bc0cf8633069620c4437489191e6226a437c563038615d40e0869912022282418c1c3038220c496d88a090631b444ab4633871a067e47781c5038e18cc19a81c10386339c0be886f10622294448819f0bf2250439a889e8c6718cc007801d01d602e46ee4633870a0d2c2f981c30aea070445083a128de07040e18901001e0074415810b017e18cc472c8e512ad18ce00780210a2a1074279863291cb23944644901a00a40d41018e4491f7036413448f3835e20c2462c941035e218241dc8c5107523be013912f069623cc45a800f004204a445081cb11de070479948f983824022462c1af118923ce1a588c891df047443048e79fee38dc101902691cb1a2449548e3838a071c1a694d529a20cd2470c36f069e44ba42bc857037606bc420485790ae06b447248df91be05ac0b981751bf1237e46f8e4f02d237fa46fc17102ce3d7246cc8d911be057c0b38f2691bf23646ff81591c2123660b5817302c637ca46bcda70ec23a4a467cf75079a3db241ac511272903de43385f9106903b607680f6917f20fc32480c08bff1a8c2ff487b90f60f641f28f6690f737f41e68dfa90e721ec43980c7117d231e46785f9118d21ee06280c910f5222e48e862d129517fe13b949e8be317fc445870909c213b48a5831d0be1222e18c8325229613942f847058dfe1c12357c6af1115234631f870a87a726dc4c289870bee262a025c26f009609a21e7c3d329a60f841e78e5882af015c1998157047e199436040bb8026002405d48cd86de4faa461c50f229e13442798482917314cc41648b786f248a2459c223264522c61bc80d9031d22be2c79150915b034400848a78d5e1aac14748a3aa06217c14e48998436226244ec21b22ba2266134912d073a08fa449c5310e5a0dc4383488b8a6a1c0a442c3530dcd14fe29885130e0e14fc38447cba4a61f2c1fe464d85b233f2016c02d040601343269286847308cc11c8334910716c433f828e90fb14c4073486587ae113c8db92d88f4b00bc1f2804d0f49217e04880410021116e349845a90a726d4210453f8b6e452c2f2813088db162c236853e90a301a41e1484986d21c3c9d1482f8d920df4893482d8a221532413c6bd1c421ada04ac5e7012a103a008c0112235208e0088d7c90430044a6447f9802236923fbc0111aa1051600881448ed3004457940db8022036a3a9c0111a911d2600887528dff004454246db80224f1a360c0110e91041600881048097004402542cb80220b2a31cc0110c711afe008940e8b970044a0445c9802250422bbc011280d0cbe00893b88493004412442e78022474215ec0110db504c60088130851f00442bb402580220092145d1750aca103a104c3d725a637120d4c1a91e1e10bc87541a9885a10c4782405380a6208c0d4828b051e5424a85950906520cbc17386c104120f8c6d642098b920af4194832f05ce082458945c987c6357a15dc769133e06ac519428f80a6208c147828b8516172414582bb104613bc19495050b9601840fd922500760ccc1908057047e171427c84e70d8e107c34787db2a0e2d8a352d40509a90a2e14588228b971b34364951c8577208c91582bb236a0aec2e4c8230b8a014c92b8b1e8577365c029882306420ca414583870d7e022c9b5938c851748aca8441ef97fa0bac0fb41a99afe) (ReplayFast.packedGroup 6 0x216a443c50d0a0e24c2439c6c502f20e6c1cb8959123e24e428685290f8f1b6c3e68498893b23b443695030266218c1cd83970f8e221c4af872d1126153c43786a1097624e441d88730939221e43187c70a1a1b0c436853311da1a7ca81813302f20e6c1cb893512361cb4449854f10de1a8425d8925093a148c44347c791da21b446688630f8e258a41dc50d10630e541cd883a8f8f224c350872d01be14c4418839507360e5c447950327ba1a7c2a7813309fe24c425d84cf127a127408f87cd0f8e11ca443c6db0f9921d639a949490e71ef43e2486d9062222242dc85b135a24a2430c8ff10960d2442d485f8e1a153a42dc6c307360e6428287d1100625344d6890c90af1f4c9d148418a1a1424425483b823e11ca418c19910c520ae1fd810888970ddc22548238696471a410c8210192031456a48219762031c550402d858200b2382d24b0e0a1c7c38c8ccc8e0b492c3828c468ed308c4460474181b6065a382c71118911bfe94b8e488db70e641cd87948c0b181401142f785ee0bec5e946bf80d2466a34dc5130dd51a2e5f58ca90d12330231cc533070305140c9433b86760e02319ce49040e40e2309c9492449172e2e58c650e3631b22e5c7150e1e318a2e4c0d904d915f616e830a8aef164c2f380228aeb15f4345400f801e22722b8c00f128d15ae00788ac8ac7003c42f453f801e1c12236c00f114d112e007853e865f003c45142bd801e112a008c00f00210a3e007882284ab003c4104145801e0512124c00f0ed1036e00780da838b003c37f41c3801e1b6a0e0c00f0c7106d600786be833f003c2e54157801e172209ec00f0aed04c6007832e81ef003c12440df801e0af2012c00f0261008e007828e8043003c012401d8472078200bd2630dcd003e00780211135003e2b58563038622840e083a10bba0f2c00e85db0cce19a40078017004626147fb905b20ba020c1fc80eb20a620ac2168950804722840e281c1060a0c0c47588c9221e03da010c01d114215ac07b834d120600741c1883a803b00841bf801d01be22842b58563038607140e085db0742221c187830d120e18cc1a98e210a26452c0508ce68043008c06f401d81be184c07b88eb1142007406f861301ee003c010883108da0c3c374812a803b007406f861301ee04f437693a510b504f600e80df12ba21843fa81b4803b037c30980f7114204f40ab81c303820e8418681c5061e0d4c33980a11c4219c42b8856b001e1b1c00b801d0fee0dcc32741578ad6158c8fe413d81be184c450813d02ae0c144c2415781be1b1c30980f7061e0d4c0e2830d07be210206fc89b01ee0d3445094d50be6069c46985710ad6070c00780170382037c95e819f0106242c4ed888a81bf15ac2b185db113603dc1a688a129aa15c42b58563038615d40e086630a7a055c2b7883b06de1a6c06f82550aa51a6e44d88a10386055c2b7883b06de03dc1a694d50cc614f400b801d10d9055e0ab889b01ee0d3445094d50be6069c469800f002e02241fd869a82af226c07b834d29aa22fc45081c3001e005c0e0888725b6020c44580ff02ae198c3a0482b9142070c0e08ffb2056080482a446d9eb222840e181c125b620c44439039201215ac2b18017004217741e583fb07f241cc844907f08da016c2d687a3235e455c1da92471f6e122c93790a2904b0d9c890427388fa135212ac873105504f607b88ea8047241445a80f7104a22a42b8856b10ae21049b58533137e22ec474813d004621d410c91191c6623c446e80c304e6447412a49db8c9e19c24e5c50f09a926fe299920c917f07140e0927d01ed21d639288bf108109ce6d3852b117609cc43a49b7885e3c6a139c1c3038a036413949418432095242dc8eb10b62502319c6331281269628784d10a8d267e1a88e20933714cc4468d08924324846cd82011ad5262e06589c2930f0de44624985838607044734485808a12124b6d27f29bd07e69d881f90e05258633885e50ce51e7e1af879f27452256267921685c7075c3fc42df85c60b7c19a47df882a0f3444a92410fbd256e36e832c92af15b43114955a48224ba4a8c413263619548f7494f85520c2a371c58f0b1a1b8a4a5c2a726252526006800902a5251e0bf832f282525165a28b430e262c6249dc93b13b606b4541493b8332068c4f9489d86e6086c13481f30d8e0d5444e832f02fe521a44ec3550d8e0dcc10d94132316227249bc367279d08e602b8238905f14e4417445b8a2e116a499c17d1dc5220e17b948a8be31c8c2f841c7838e220a468c37b11a11e861b587a0925f0f5c6e2492b8b163fd2493c58f24051d261928748812b106c04a492180ae355248ed25f1ad124561b994a484a31b1412849118b2233ba3cbc5250f2d243e02b926891f30d1c6ca48e186ce447a256c5390959230602b8cf08e930ccc3a4428185021a02456d243115a3b6229fc7250a7d22d630988b482af003c01088c126e60db40ab890a916b0d5445a88e08c270d5430948e3816a36d2470c1c5038e04f446248d3838a071c36483710669231636394a8913f0dec19a489b918a23aa445c5710ac607140e0823f0832535209ec13d11411e962c587a4910f070c47c9039040a424a09ec89b027a0c341ba8841913e26fc420483b91c603da09ec8e11075008e4a58023121e1c3438a88eb027a))) (q (q (ReplayFast.packedGroup 6 0x16ec6c849f3a9d204024f8c5f70bf62a724eec1af14391fa63f484ae93b7175433849c18bde0cd24d9ca59143618d453b499b953e18b455249978e1e52c2127c2f9049d1e7e38b879e8f4b080c3d2401d8b2a00724c9c37d1335208e1b588228c730dd431c43e9897e0fa22ffc3630bfd15862db85608e2b1c5467647118e2230e24c6c05d2a3d24a6961821b06da504c1a68928931721fc67945ff827217fa4c3c0b102151b96391849706a6261409e84e30dca182c0cf846d1ac926161a9813d0dcd25de51e8443146d258e10e821f081d23a605880ad11d1257e1a986910dc9257608f8bce92b306d40c949579382263431789c692a718bc614492d804e24b4a0949319262193a319c63312f9254601f803d0ab245c2319c98b132514d6319906283f314d48ce81f8929b047c4b9494792621922016c5ab0059250e31b8022927b32845e2863519911c6638c8bb3018e2a8a49cc4b50bb50b9e173823e894b44d42db84a4926b3b5c77882051dcd24c610f8d788fbb0dac3ee46df8dbe181c9ac492d8be65142064c0c9151124a6460823e924b1634a3c44b5877216c425a492389c248e248fc5351b9d246e1b7940512330c2c1c345e18abe1782489c03d09051fa63f484b0921b091438f861e92173ff481682052101241ea418244920b40e484982052011240e10d834d273e451247fc55b202d1dbe0bf876e91fb19c44b0864e8e43138c4519385095d1c7e1228595047d1c6606480c515ad1c5638a87210e3e331a388c7110e421c6438f8cca8e2b310438d8c468e2323f43888715188523f6622871b189523de27189b291eb234c3b648f1824a456a476c69529fd23ae171823e91d306d492248dd8a320952239c53508e5221e4438aec91b7086c4c348d59dee03cc72448d389564912465c0b7084123260bf937c8e9f1d3c4b7811d132d227e364821b113d22fe2f588b58132103a17bc8b505ee2fea45dd4550e1122d617b88b48297052c0a18020916b0c045e648ada3ee186a454cbd3188e1a2461848a79ae208fa451c4e3262122764e489d70d12266230dc27905e1182630d860900451d061bc874088c3006c23093589137186434e488f84fe2312445c32524be0b9a06dc53706f244640c9814101b522268ed893e910f2b743448aa890f312c49af84b290e718d46ef8da690db06e40d7897290d3157c4ab4863a9560c2a42fc1c10cdd217626883fe86b70d6c134485b8c62481a42bc6190c0e008a047c08f04d5213e8c9881690975074a2a48478abe4b1a128c251100520ee41d8be8908718bc4124841a266201a41dc689194d20c60458e1c8fbb1b2c8c547d3982604d457047d1835a29aa1acc3590fb91f1e1b6834d0436499c96147c5939a06ac53545bd8b7a33fa3ddcd19104d147e28f8c988e974fa40fb806b25ad1abe1ba8639012248a22f8cf5703063ab2242c5110ee50d6e089806b02a507760ee935d0909093e3c4877d06b607a412743c98b7a0f221acc863035e0d622b5c5d70ce50f268ac83c90a9701a418844bd872e446224ec3770d5a1c2a24bc6370be111ce35988d087330dbc29b83991b8511c61be856a87d70864412439b8c761aba1ccc56303250e5e06a80d100410e5606a897686b3250c44e839906b214141cd873312b10d6644e839b0e5a257c44e87350e661c341ac893907320d6424e8395097a23da1cac5250d8a22741cc849d11ee25644a68471087e232c2a58395072e1f4c09986a107d623521cdc54f0732119c1ac888e8733216c4768399125a257c396850f251d0e5e1cd8397092d0e66431889d02f21b141ac849d11ee24e4439852503322224a8188cd0266256428687c6872b1b1429287c686b30d64265892d113a0d6441895030956224c3dd874b0a1612ec1ca839b023e11cc3e2895f02f20e6c1cc86c511161f42418c83111111d2e3dd8179113a0d6426584bb0a5e0e541cd83990e9620b447f8507023e11cc3e2883110f2540c25588fd11262464362889a906306643dd474b86b2132c49687bb06b2132c44e8733110e1cb40bc84bb07360e64418874b12c61f1436287d10a52248a418c17907360e64361883b0f8a1f44445895e8f772274297849d0f76212c423882d0e6a217421f884e8f7712744238437109d1d2e2838359097620c21acc85b11da0d644af86db8e5a153a1acc85b11da0d642a7873512990d6629788a106b2228424e88fd088e23d22a5c179109d0d662a5886d093a217c1ac454b89fe21042a543598c5a14a4362839707321b6c42b87bb06b210d4061843f0e95210642d88410e66210c28588da90832104434850b1225228629793bc913b216c476489b8a521f423e3c39b072e1f1a256ced9268212b2447c49d09a921ce261893888e30e541cd88070d1211c225ec4bd1271125e36d84968fa71b141cd83990a4a1f4c3dc48578d8a0e6c1cc852910ad21b60bc843b109521862898738893b127442dc1ad10c5127624e888b10c623b443688cd0a66127443084bb277a153c3868735111e0d2434f888710b5218624e886d0a6623b4a818133119a218c43984cf10de4ef439a8861111f248c489843b12a5218643188ed10da2334a818133093a21cc430888b8a52247a430c863069223b443787350e1a21b429984cf277a233434f8887093a216e362817907360e643e888611006) (ReplayFast.packedGroup 6 0x48c13847ef868208643ea81cb0bf21fba46dd25d0ab644f2468c20b1da90a261a186c30511215e1ba83808e83146c73847279ca6059c7b04285a66a0a1228dc3e107da0fbc72e44d980ca461c014445b952e336c553429b801650e20f7c08100fe0082007c1ef001e23444af400f83de0d54363800f297205f422d821b006a03641bc88db1a32226413480dd016204c42dd806b10ae1d0414d84e129b9116ea5c800f03de257ca4894970e4e039c9a88c15177e2cdc26c845b0d76519484f44d98e962efc073851b1e8a059c0b58e35209213642698081141a370a59bc1ef06aa257ca5c836f070e003c9a894970e4e52440be86c70532087459b943d024a049c11a8397051e04042e892d6966f515c0fb8c9e8a3730545e081e90a362cda64fcbbf01ce343c81942f985f24d8465e4b21816233da3c2c5b70045003e0f7895f0f0a5184a5c821b02fa00d406c88db107e22c489c800f28e11e164af878517d6327c0f7895f06aa5224590891b29712c865908c9f1782305465d8cc3196209dc31791ea993f07bc4af836b19b21cc4a4a4c93840a40ca590c1ef2732257a546c96309f924e6153896891a3187405a824322524b141c7810a8e47156c89b8d448beb02cc08542f98a4a23420aac72302aa0d4c06082f90c7617d2358d11d10110cfe19f82190d611e865eb91748f1f034ca0641ef83de257c3c2d49129711bd63c28ece8c870af4210451986ea0e54546818e83df07bc65d4517a4264ad40804345960e09dc58841ef92be0d3c1a294b906de21640f791cf003e22c49a886bb12922f141c58b391986518c64e862d2122427c89b825d03c240dc102900687174bfc92985c883df257ca5c836f10b20d3c5e181ef071a1c346618b3916f62f0460a8c9d101244746d3422f960a40720f7c95f297221641a2836f069e1b1c13c83df280a0c1c28b838b0e1a190c11785191a8607bc211422f96f6330c1178bc087270e4c0b881611c2d0e4e72a815f1f7507be183827906d602cc99e944d02560e4c00a81ee8a372c8421d8b2886c70c1c13c94cd0bb633bc2d887a0868b52e44af893927061c341a791cf05e62164422801f1162146c09983451986518c60a83630dea20743c782c704ee2faa1a2c939116203641a28395151b04fc15e810692732dec4af83450a320d3c9e8885901ce2fac5e18939167125d6546819913fd1d4e1b7834f123108be6498975102a1de4641822f0876295a1a2c753190508be1a2822e9787338464f8bc2975f2ebc0f48b2899c318bca4d4cdf802a0024a62495f92be30ea66dc1cb15191276942849c99b3336464148dd8c2e237266cc7531975257e0d68a6e8f3749d41784797864609f6195827d00951b9606c81088d6318d43cb453f83962c421cdc17d1db20df43b680c119f61eea17cc72307361b920aac4970e4614fc0aa86b112bd093e17c824f0f3524e60e590028ea710ec64e46438dba3582320c9390bbd09561aa821b048244b41bd86c901ba076436086430c821d4c274825499a7500c8c7479b8f363a4a4fac37723124c844fa870a848f0acc36e824699a317f442a44938aba177221ac4930869332e28987330a9912ae449872d0956153a65ac50910a9329e04880e899334dac8cc88930e5a16dc94286a90d79322e10c93fe98c704c4964810a91a7239446993b48a5b14b46314c81869214944cb4c6f917e338a636c52327ed318e31a80cb1049256629b8958989f030c0844c4d8e6a525a625c68f2855310e098824297bb14c439483770f5e1c240e186ad0d6218dc3398925004507160e287ae833f1a340cf47cf97ba0f023c2c7cf0f0930e60e2870a985309e415a4bfd8e664e0a14dc29b28d5163e1aa86190b1e1baa5f8d175056e52ea5c6c30f171a0c325eec85117ad223e10d8373111d2f5e2dc922b04d92abe82984151d3907f60fe91ec8beb17d43b64a49827204dc557453f8e46125c4c2855b0a7d257e35681c5033e257a512cbd7144a04845244bd7823a047c5eb453f8c7614fa28bc5170d26513a3c4c7b902722f722ffc7890bfd19fe02094ec8beb1af406086371b421db41be817d0d9219dc33f85f5066a089467d8bf08457072c11548d182721a8c767463f84422c0a1c4c31d07110c4629c80d90c7e2344188916704d92fc6683831097d300fc085484b8eda1cfe42580c0899b1b241bd80dd04360d4426693af01a615c409882e50fed1bce15f86f30e7e3412499c6c906a20f7c10e837704f205f415f81d903ae07140a28ce3115a0c423ddc5b70f750b861a8821b05c224ca5eec6a3277d06460f48190977b2ef450e4a41835e29025c5d35117152f66a658bfa97a706945704bc581b24eec4584bbd9b4e296a31ec8b1108a13bc06c837902fa0f748ae87c700d618f4927451f90222e646248da71855147628e851e9763072c1164ba58bf6310a574c1cb20012a6654c85fd15d12e361b991c696c707d418549db8c7a276a5a9c0d301ae00825a7cbf30fae2d425a4c1af147d0e961d2830324212c2e54881cb15352c0e0838109007602fa579c361118d2a8e0d28aa290130d844044439835e10e45274ab78e6e525a552c1b912e52a7e1c28334887306bc21c8a5a953b0694a774a858bf64dd2541c37115030e3495f808c946f08a45b44a338e564672506c0d1051d27064e0840e93eb)) (q (ReplayFast.packedGroup 6 0x22c41b686cf0e3214ec39b896926e60c7401a82690b764652131ca9d154a10e441983811272283450e854114d6284452d94050c6a28bc3588a02837318d4162413d837204f20d2c263133504f653c8a3f12e61b2c4b9854108720bd409e834f239e0c2c54e81a508711b2e4758a9d0d961d4a475ca9d280a29ac1c0c5410702296a170c21b06a223ac1704a07816a4512502c62d14b5266e5cb862d172525968bd866c906729ec38cc99b035e24e439583710e3219ac54047198e560dc42a0896503222f4c419808c8c671c64319425984b229aa4fccb7913b127ce02f814e93c30dbc9a249db8d8a1b0c666495d863653aa30cc1e91fd91456280895c88f711ec6244501823a048451c4443942628ac0e58a048703110c1c0443d8c3a4c221c0c1af032229ca1adc82f08c90bd605a861d06aa44b20d2c0d90a31064617a8191034a06bc21c853b13c2277c1ad86ca832310e417a81910c3204f44fc42f588720e0417a83e9153a06bc245899b0a2a29921c0c1a529de06bc21c85010702036428c8a2e87030bd40d7850113360fa421e8a2f07022992280c88314f50e0621c836f035e0d0c280851901a20e0405981450326248c2f986d9100620445de8a7a887b296c21e8a4485eb06bc21c82f5133706bc0dd8a3e86b70d6c05a89288a2b1cac0468975248a19ac060876d0a2a18ec8c643818216467c04084ed070125d606a92d711c7017c08448dd95b22374550433984c62df217fc33905fd186630a88e30d2a02d498542558d920dec17280dd04aa2d4c2f986190f2e009c3ce42c584ee0b121c5c6a30715048e1a08122911f0dcc9f94789a9e225d21b1c34b06c51c86292878888f7122c5ec41dd88f6077238dc71b187918361b08bcc8ad718342b544c5898a363234aca0d296d049e34a812685cb02c417246f782fe223a36fca0717111b2e14386f688c31b1c36f40ab89c21c82054c17f08c1005e3658016800702ac00180a89323484c95a810a91e30c749b848dd95b2266a436cea32105213e85390bb08de3d72422cb0b02462b7241bc5fd17491ee63448c8c8b9309bc0fa8748814b2c6c56140a3814a028a17ad4f514f10b1617a82c48a3b255c31a862d1321135e1ae835f1441096612c8a7a8983231c5b8413d86b6530c21c82870dee0d6c29d89e1107e007c45880d90b92146435d813d0a3a132442f84d709824d1c8808cbd03762f6461641038166020408145c986b606ec41b451d8d76276c0dd8bd914810d6e14386f710da2a7400f93511162036441f8d0702660d2c8e782f3108a13b428e937306b604248d58b030b9206bc53d8a6b04b21ee46c0866504da079c1c58a2e8f7328bc3c4845914c9172625d88f109890e2e42787b886b70a1c37b886d26a20db454e801f116220fc35d80d906964dcc8e7817d0a7617241c5873706b623740d78a7b14d6096484348dd87fa13021adc35b1292341c26984d70d2650f400e82b5024a17448c288dd13e52cde27d8b368e3f0194a0b427d8d920dec06e8351016a09f4a09889e84fb0d4410d80b519ca0b94122871f04fa0082676c37303e6186a675c1f50c3523c622f88f099cb0884069840b015e027246ec1ef0212042c06b82bc84fb035c13e4645a2460422290c55b0aba23720edd10d0c89049e09381db297d1476290851c99c345cc94e418f86f24eec0c74cdb807e38ba65fce49197e424a4edc53b09a61314880485f93b6055c2b5885e86230184041413d81b204f4188873a99b3135c97748b3a54233641364515a30a14521adc32b06b504f61a98611263e1a4434681c1116609b433685b50279172606c83792542172466cc269227244dc2dc874885cb086c1a882e4997b3c4c21790ec993f01b41e446f7834a32f2358c3670d621bda56ccad90c6a18c45754ad9993e2b6265ec19129dd327e3178ad48fd345543f44bcd84324f625a7c10b16934c1c0834aa38c9e16bc3394a0b820e4e440854a0783222a8a4eec233046210820c8c19113b920262b394748a2b14e41be86c90a2a202448e4a01969e2f6a0c8c19113f306bc51449ef8d462f324bbc34716a1254e1d092b529790f261e48ee119c506460c881bb12a62d22382c53906fa47343828ce292a7344c0d7893994b6110c5394837835e25da404c4f30ed51c168ed927a84c718d44a94191837606bc4368a3f032220dc382419194f610e451f836f0a760644a7a893926a2296c31a8da710321e0c5088cbd29ea14ec4fc8a0083230d2c29d81910e6e033212cc6a3145d064621c834b26a2296c31a8da710321e0c12c8191140a284c4048a3084b30d2c9a88367271202d410b8107018609641318a028323369c40b878d102a445c1b7838705e610e464f8cd9141627bc0c88a0699b318d46d388190f06280c65ec809145d327e280836f0a6e064c92f8141057a10842f986d9068e28425bec63118592de6351899c906f0d4c38680cc8e0b1c3429d88370e0924e6894861d127253ea59bc4f926512a9e098810a952f0354321491f857a042a456c37d2606247c359814911591ffe3ff8ca4873750741cd4a0d816a1854210495f8d920dbc0be82cf05ba0e1419a933519c50a160be86c906fa03043b68ed9050a4912213c27706c22de4213436586ca4e82335c72b0d5114b60ef8b7d27b64d2c3354271843214b2091c8070d12) (q (ReplayFast.packedGroup 6 0x32b23dec82314d51e0e77288151032445c3c18941170a1ef44038b508f7b3b9440c8783128218bc3de8afa904732dc64b88c716ed1ef629282f907d620945ad8b6d042e0c1c439882303ce2482214c9db026619446668cb90ffe329453d8caf0a1a148c0bc8459023e0fa45fa8acd170e1f5440187bd18da10a424c4acd816a042c9a885d11ea5232e46594970e1a2b345c58ca4959b18bc5cc8acd1dca10ec40a8c8d18f6445c4038bdb26a20be46044b99992e10ec63f48cb97322b4464b441d853a030c4668a95083a22e4a4b88cb17332b34568cad1171710ec6474ad186ce10ec6468a4f16d21c3c4634acd9946329452d8c8118e1265e2f99308883b1074465cc5d087e325a20ec70d053a03544668a95083a328c6528a5b0a4a3b941a48815132e445c63887d525ee2db42f980b511960224085441d8e1a0a7406a80c3119a2a54291843f18d231ac522841d06ce231c40a843b16ca445c62980b525ee042c2f9930f29f52a569b58a95174e2e745d94a95952a22e49b58acc952b4dac54a8acd959a2e6254ad36b1766144454a872d26d62f245688bbb112a2e72568ca9526d62334568870d0e1e22e45da843b17512b465688459097e1c8454a88cd26d62f1c5c883e917152e7621f8b9c974f14cc34f4ad1a6d62eda54aca9526d62b425ccd36b17652b460d68a1c959b10ec5d34a9988b21c8254ad36b1731294629787351059293638c81cb0d61283e4f88cfe94133604276869e93e3156c9e0497b95ce2bb42fb8ace83b745b40ed492d941217e4528478993e22a542fc8ad089ef2a6456641eb941e2a145264129826e04e455940b782fe0c7c0be836d016e2d4c06b802b000a0e1c0208ccf029e347c98e830705b2322c1cf84e909ee05f424184cb0f1102de18f836d070e009c2f98331063e25ec496941304822634a3481eb00ca019c05b82a5199d02dea0980b702fe13dc0948c8b0ed60e7c68f497b830205f407080270be60c7ca71897b0fb232846e080270be634fc1e9497b82fa25ea645cce7284e322a650c73526e5327600281eb06620c7c01385f30482511a645cce728fe50cc66b4c879ea2059c7204c8383d214fa632c6bb1cad2f36723815f1f691c9e393817102d238025d7cbaf179931866d38ba498bf10ec0dd4c5b885e1142171c351066a1fdc17180b10d8931269989222987f2e54619c1e917f115ee2bd868b211d1b1618d91d88d6b0cf43b845ef87ca30ca283c6c706a60f7c1ba853302fa112c289856d0aca17a42f786b729ba50f427e916b08ca186c00a81fa852b0dcc35a8cea81bf0d4c3738683279631046558ca101be233453981790a0e047c0cc8adf159a2bac29184070d8a0a52530c529191504f609e8a60987b04f4a5c4bbf827a2efa5e1c13d17850d1609e8344975f04f45d7400f827a003a345c13d0d15219609e8864841304f4104457b827a15ea61dc13d1b5530ce09e943696cf04f45b34c2f827a36ea616c13d1c61309e09e8d30968f04f45a34451827a1142611c13d1905115e09e845688ab04f422a4b8f827a2e3a516c13d14592f2e09e8bca980f04f46034bff827a2ffa5fcc13d17f1305e09e8c16983b04f46174b73827a2dca60ac13d18b5299e09e8a66981b04f46194bed827a32c24f3c13d13cd2b2e09e8aca97d704f46114be5827a30725a6c13d16992f7e09e8be497a704f45f64b6b827a2daa5afc13d16bd2cce09e8b32960f04f45834b01827a2c0257bc13d15ed2c4609e8b10962f04f458b4a3b827a28ea538c13d14e1290e09e8a42949704f45254a27827a289a59dc13d167527fe09e89fe889f04f42274a57827a295a5e6c13d18192ca609e8b28974704f45d14a19827a28625cac13d17292f0609e8cba977b04f45ef4ba5827a3272572c13d15c92e5e09e8c3e972704f46434b89827a33125bfc13d16fd2df609e8c5e96f704f463249af827a26ba5bccf791e86081479c406d80da017c2004b5da16e081481d4b5796862cf438e8b189673111c21f8a46957706b40cc8abb157210ec55e4a3d947a068c4f44ae3835a25ca552c71314f5284e55281ad14252a9651f81a313d52a768ef8a93934e068c4be49cb8a62153c4e5854c94df024407f9498948306ac4d34a2b947e284e0cc8abe93db311c0d181ad13d9273e394919c9337002c00482e501d1228626788a0910316348f8481b8e9209ba3cac58d256d1d9e9b58cf88ec340c4720820720b51d0e09e8a6e8a4f07a417fce9b03063cfa0bdcda70ec20bfa065c5090d86149c0bd84071b4e205440c881b0f2a1d0c3b380ca903b2bb4567850315b91f5e28680a70fae20343a29377030910d60348ee086cb144444040cb8a4a0d9431a80cb08691d1e6c086dd090105be0b78a9286774e8c40e874706751d0607a82c48a371d0428d83f107ca434a22dc13d08b524e609e8c6091d703d4776484190821efa434c13d182920ce41988690e3a1c4c664486998821c3c6244833998e333438b8c468ea704f459c4719827a2dea36bc13d15c51b2e92c86d68d6304f45f5451f8a3e200a2a0c86908c90e0609e83808a7f04f45e0453b827a519a21cc5f90bee2d721c0c53f16ad0bd609e8ca8858b04f44e74263827a30ea0ddc13d184d06be09e8cc08323330c09ec1bb035e04f451f8263154a2a7400f8541058a064453542c581b2) (ReplayFast.packedGroup 6 0x1b64401843f0efa042c5f2825301022c5c0a28c32849f3a840c18f4a825f06b405a810701a2030c08188610e3a0cf450c810b0512020409789ff248a04cc0a2824f14590a2652b8651087e298a081c83f020621840d6812f8f3e27fa081c23902062d7c0978379043623ec2dd8651107e06ec8b6930908762faa081c239001e194441f871101b222c43728289172e06ec19d8bf908762fac672810302890cee430823928e6205488b87d514750a2641f81ad14e206b441f8239001e19443888a5706be0cea11cc00f035e08e4328828901ce2efc38d800f0e6e4282144c28904720dbc0078651059d0a2611c82890ffe208a144c2390ca2007c40c839b051229c45138a67110628b2144c39b0ca208e440c80d9003e0a245d287d5068e200c5e9929f17950e6e11c871a868f17e41a382270faa200c40588110ef610ec1cd947317260424a5b883916750e6e60b93a306262ec458842cf81b2210c45842898472194438c800f156d08e63a98ed9248a14e41b7839b059e0a241a68387047215f4671423986de0e6c29c92451db20b3c1448239107e19446ba91b109b6078c0218be889573d3c0b38e3e859f459c8fb870a85130b3c11c839b1db20344922800f0ca2254c2ef8289027e2a5c0f78b670ec10b3e16792451db2257c144c2890e310b3e1cd87b6847320fc00786510472525c46d80c084730e6c922883f0a720dbc00786510472211c4f888db27b6364467182cf11020e82167ced9248a0e144af891b0d7908e61cd8ed901a20dbc29c925f248a20fc007817d0ca20d341c3944111120c2c09f814505ba0b3c098870b0472251c95e88ff101207bc01e92ed0af50e6e1cd8ed901a2030c1b7853924be1b24007817d26a20a2438c949705c61c3410b84ab0be61d0c0d78ba510d24bdc3188361100912ae1b7834b0a7220fc9228ed907364d443fe82890e320e1c92f817d0ca212ac382918509b61da43a1852710d1136e6b392bc873720fc29f4289907e14fc4308ed901860e6c39f8ba505120d845168bcb0fde2c42144c5f9068e0864463885b144e1dfc88b84db05110e6e143839b0e85208e32886cf10451ffe38686510e361ffc425439b844e20fc358834b11f21c343ff839b0ed923e65d2883f1db2030c3a987d51006202c3be877b0fda14fc330c5f90c62094c33088f8973f04740c24b7d96fa080c7d1815b1e892df67ce815b1e75091e3748693048e2b465cd830c95771c746464ab9860a3102468c8d12186196c86048d18caa195c85f4211842237ac77482031dbd08461088de7040a3792108c21111a1298e20e8b7c947b0f6462d479f860a06b419e8a570f3e29c251aca631911278e56889e3035a2ae24f2cabb147a279421d89e3034628d2497d1af125d0ce61fb92e4834b0ce40d28c4496f32de40ba81611fad2de685c81631f752d7627193008df31be40b5816916ba402a37ccb7902ea1be25cec2fb16312e6e1a88c2897330ad413c830c933f0c344cf830e97170ddc61c49db891a123c7ef47ab93b60f8c3d54b89860a28aa5c3cfcb079a3f02595cb2b082e104c7584b77a71a111c55eca3d035a066455e4b1f963e11ea5adc30505fa2fea595d0ab082a3ad2568c1a315a12b26524813515912c7e0d6825885f70c1417d8b12855b0c341564afb9d6e10548574ad1833228d2566cc7518061a8c63e4ac7962e06b44ff4a95887e111c5634a8d976618b45e44a6394c62eac3188c7294c718bc3168b9e833b29ac61a819d15c1276e4ed83e5079a39a24edce5d07b243224b4c7e124aa006219cc1a506722e6a4a0c39725cd0cc61988a8c926f139497e490d89ca4ba2206c41708263aea04ec21d015a0274206890c9243489408448bb8a620c9410d821f11764d0a465c1a315cd22165f7812114c521ce289888490c3003c0d744ab9db203441be84ab12b12096386800f0d521c5239fc70d0eda1ffc328883f0e7d1ffe361853906fa1c34384862b0d92003c0be8651233a1c543a18869107e525c6e18179069214fc38c80c3266a08641b0831704ea09dc19a834b0d611b9600786e50ffe1c3c0d747ff801e1c6c5c446e58ffe1944412801f116221344a492250dca2092426c8b101b20dbc00788438e6e25a4426838c904b194400788238e6e19440738bc321411ffe20e843f0ffd20661bc800f0e6e34423ffc1bb035a295a3ded09b0cb6424a3c1c7110e7a4282294c62f0ffd11ee5ec847b186d149621f84471841107620e84c1835a291220ec93904a2307a1b3c54f10c2152219dcc2f0675094614e80d101aa2334a818a9504a205041b38895099e07bc28886db154e030c568852886cf0a7406882512a06050406a80c3119a2a549b5865106ce039c20e88b9057a486438684c10a4a10fc294cca3194a296c5b68937165514966348c6b148a2d9449b8b1e89830a3c1a6810b12364a4c8b88217098210fc6358529108513066528a5b192218bc08f8f5289570d34590891a883b107421f844718e110a65b6843b16d1107662b843b18a50d9e255950284a3194464c829d01a203540619503119a0dbc54a936b02fa1944073841d174e232c28888b911221c3425d84290c5e0d9c05a834d070e042c0f78081027e107c210830b09f217cc3fb8217098232dc5358c130692094497b44c18a4a210a1b3c3670f7a1e0c5328c910982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21544068aa90e8a2e7a17ac5f30a1a0d249b584d10a9e1c3436c880d0e8a0bd404f81850687066408e8aa885eb13442a787350d3e13b4275850f06da4fac085919f1226240c3124035a6a200d413281230a1e0d241b693eb26d6145c504869f09a213ac2a780850e1a1cd41c282f5225a26441a18b810fae322217ac4d10a9e0e1434f852f09e213bc2758a090a1e500448980ff03fa0bd405f434383320d0a28bd35104ca048c1b680850e2a014c3b09145069a086c2b885168ec34d441328123010a48643e7936b13221b5a042c0d711c602123a7c12324321f3c9a8826526d61b5c00480d71242021239fcca10e6a19bc18e854f0ce2163413584d116c6177238ec513001d1c56386939726ce4dac2a7899109a21f3c36bc275023a06645858a9115c22b5c561807b075e3cdc9498e228d2b066457742cf806a099434a82cf062618fe06c86d70c7a146431f42cf8d9e0dcc16783128de732fc9a592da8d2b20fc1898264824700d4091869506e60e3418e8c3d0daf0dcc06c92d705b223ea34ac12326a21b3c132812d26d64e5c34a8275023a06643148a9b103a2c2ca5b8f3c8d2b4dac13293510d9e14ae0cc888686d32cc43448b08824700d413283690e1a4d441c2812d05e6048a28bc33504fe04c222dc181016e2c0a17ac2211229048e367862906e61ac417a83e9024621ac5f64369806a0994149d36b070a1c349a882f306e60a4c0cc8adc85274dac3678629025a048c13ac1991551048e08f868902460a4c6948d27033209d48d38b0a84cb1d0c13287350e1a224c9a8818a86872aa45488a9b0f122ba2175c34312ed062e9b58a0314f628a44f58a7306860da41758a5b2746205488b880714ca486453581370316030c0838109016a484c41c8a1085d7293c2fb8509140a2152132c74311264d449cb8a1104ca26445018a7314f628a438794b484cb4d445148743272e153c1328a1114b6293c2fe8437148a133c2688a6b0f0e2992132c7430a9e0dcc1c6831d0e224e5c508936b0d9e4d4434a8511105a4f2c27582650f9e291450189eb14b629ac03d83af039604dc7118f9705030794044426590be13443148280810b00d49a8911301ae1b9201ac373010a02348e7831b063a0bac01a93710266030c13287430e1a1cd43968a7314f627ac0c58a5a84cb099404291cf063a00d4046845b0e6a4d5222dc085239e0c7401a831383321b5a132c0852586473c19b834f06e60c6c175831d006a4dc4132808d0266030c22d8199011a2b5c18986d70e5a2bba189ca9b011a1c342fc87d51006202c408877b27460c4c5d88a9088b71c34651845b03162bb222dc1af0e5a3332132c085239e0c749b880c306e60c6c1758133006a0d3c046870d26a2099439a872d17de116c5558bf717c6062e0c5852a88b74d4404291cf063a00d45549351011a099439a8bef0e5a02148e7831d26e2030c1b9831b05d604cc961845b16962d540c5884888b74d4404682650e6a2fbc3968085239e0c749b880c306e60c6c38687d510061d94408934f17e909969a886b0810b0214046414ba0b241541048eec810b0dcc9a891cf06360d3417482eb03ea09943798ce50e2a1d4c28b85190212041c01d814b000e116c04281cb0332289a38ac7350a221cb40ed46f3a6a20dcc8e7831b05d209941a68517069e0cdc386862b0de61c5439a872d0e3a1cfc97f871a8e7f473c1a7834d0e2a1cd49b5845388a613dc0cc81ea88a7114c5c285fb19191c7638e87378e6e1cfc57e8b248e7f17e42fb8af48e6f322457c85fd167d1c769b5871d19122d0459f8cb5151d1c769b5871d0e6e1cf6543843b15111cde9f38815222e1cdc97b89ad13ed1cde592843b16591c76593843b165d1c6e82d9001041e422a38ad1cf069a4d441b9831b05d2099428b81090ea61c5452680068e2b4c0c61e471186e64e9a37ac25d25811bce33286248dcb0dcc3cd46bd82062b92302c4150c0a2b02330c033082a0f9407c83a90c0b174c22b457b8bca1a3c327435f93a60d7c4d34515934606b44b745018a2a14045114527823a048453244db97de047444243eb835a29021cdc9b90356293a1afc71713b10d761ae83d7079a437a1aed0cf07c643d21a3c629025a1d3c44e8f62802f1b9c8a5801711350cee049802084a7047c5ef41bb801e0b12097c6170c09040e11c8103001e04bc76c8252825f08e40818289172a06ec318812f16be003c32880c3068e303419d85230e220fac5cb43478472040c1448b95025e2d7c430800f0ca21c54a028a3b15e62fe219dd245051208e451d8289047206ec60685230266030c0818b95025e2d7c007865108762fac19d870d104a1db40608cf917f21a8446d85eb06c2360442d86f518390cee061823902060a245ca8861025e2d7c3ea880310161df43bd87ed0cc22c5a144c1ad0e85094e3288252825f08e40078651025e040c129cbbf01ce1e0a097c861020604bc1298289184e08e46178d530e3a0cf43b885f7035a292a144c25306fa04bc08188610472003c0be865105120d4413c86f2851306b438e833d1aa628645258a2706ba17dc180877084a708e40978beb0472317a097c239001e194438a8239020604bc5ca81bb0c62003c32882530e7a326a129c0b5020e0344061812f047206ec4308a3b0692143492289970472040c5ca863110c2) (ReplayFast.packedGroup 6 0x2d4c18584c9024e008a092d21902a21aec562812506b907760b784d124320b443e787ab0e6a177a0b7d21905a21cd49b5816f0212035c0ee87cf271a177c1e741dda43250020b7cb5d0a1e486401a936b05a21cb41b68085063a0e1c11082230e6a4fac4898151061607745628b53004207bc58188b300c2177c4768621271a1aec4ea8b1b04ea0f5482190f521de3f2c160816e84eb1aec8738fd5121643f47858647075e2cd2042d219010a0db49b5803502a209d456283c68903332494a8c1884eb486401a936b02a209d41b693eb05a21cd439686bb010a1204085810701a633840f785df0a4f4e341ae825909ef18940cc84e116362a540ac84f71efd120690c803526d6054413a836d05a21cd404294e9275a338407f88d909a2149a13ac03505a21cb490c86bb010a1cd41b693eb26d609d42648151158a120405982bd16a613fe97081088903143c08592e10c86107c97689f10aed09d616880850e6a0db49f584811186042c9708275001a0222240c08505a21cd41b693eb016612045a982750211120690c803526d60544042836d078f4eac18d891884eb4b8415e8643122e4bb2092d2190e9d021628782d10e5a1cd4386836d27d64dac01a863f19ca486427f803d25c200840bf812502221c444f889170902150c2688053078e11f420481bd0d764e341ae82590332021413a471186da4b8401e8a09011113fe31f810b05a21c44084870d09a2014c06b82bd06da1dbc1c2921919c24dac96784fe8e9f09640cc8ae1010a27bc5564745a1321cf632a909e8e2318fc08480d702160af4088812506da143c168873527d64ef44918917090118fe1b6863f0e22035c97081008e2318fc1b693eb05a21cd4312872d006a041c3918d5b021600f45a98089024a134418586f308522e02379c86d02ea4f8231fc36d006a0104a7480bf01a64eb21b4c3691685149e2ef84fe8a2f45cc8ba44e1970e0f8c1eb8fbe866f04dc09c8ab0863f2b245248c04862718941cf87371ed60f8c7bf42d186da00d454042758d764e341ae827504b1062e32886bb04b2284484c8a851259023e577870f15d9021655a8ae111062bba01ac36d26a200d4189936b27d6145c042870d272e02341c682db05ba0b4418e831f064209ac13487110b6e0cdc04784eb09c214bc38a834119c2153c0c5812d09a24a4c2ee84fe8317034c9b58119090e149c26a855503de1b5a047c26901a609ac386936b105a22fc0c5808f0a9e153417784e30a1e0464314852703de4e344678555910e0664221d20f14f1023e386826b04d220b445f818b0b6e4dac46c808f0c4a198c2aa863f0d6d023e386826b04d220b445f818b11b24dac04786731322153449391910a1e149c43d938d10de1b5c4438199241e110c53681371e3d1b5e796815f1c09023e135936b011e4bfc31fc4cf094e13fe3d5938c866f0db418980850e1a0e3418e8035011a0b6c13480d304d60c8418f82d105ba4e5c28b93eb26a21acc4468531105a22fc0c583370e1a14c4416862527ba26444e584e30a1e046431481ef1202321c368865d198d0cde3868531105a189439b93dd1396138c287811913f607bc132cf2902be38020c5c12d08fa4da2042c31306da4fac9b5803526a2021439686b3111a4e6c298808d105a0b6c16e86250316099439b81991fca04dc4fe42658e7a2a3a0c5d39b0e5a1bcc95a89050db60fec4e5408586260db49f5936b0316099401a831303164dac3508085066e13fa1a0c55f29ed0cde0cc818a851b2344149828d211e196c84b42939f2a3ffa042c51703160d0401a831326d61a84042874505e60a4c9cb819910890216189936b006a1a8419b8803102218fc9268085168a1efc548463f99921efc57343378626062c9b592f70be64d54189818b066e4dac01a935106da21d49268ca10e6a02143398991063a153c3888c3b23221b5a0c5c51706260db49f5936b006a1a8453c89eb14f61efc40a9117100e29940c58a73249a0214501418b86260db49f58a7926a219440c543378a2e0c4c1b693eb006a1a8419b863f14f229ec3df8815222e201c90c8a648c7f066419bc33706264dac01a86a113d613fe57784ff06da0c4c9f5936b15da19443ea92f7153617cc503897a89ff4dac40188110c7d0cde189852f0a2e0db49f5936b006a1a8490c874505b64d5c43a8ca10e6a0cdc18e882d279609ac27f862b0e9e2a6c40e89ea8e9f06645088a7914f633445274745811a49349bf8cc915ce2104655473f825a237a38ac80925111bc684786d98cae427231fc6f115ad145e28b93511451145e189936b26a209d2042c03505b60c4c9a8836d10ea1cd4042899124321bcc2a785b7120a1adc1fd855f25f50c4e61e82f585ea00d41b6863f291e22c48b388fa85eb1d0c17a884d06250bd641f8c3c859f1ac41818752806b00d400782cf035d09960cc8aec806b00d41b693eb26d62bb40cc8a788247422c32a908c810b0db439f4035a6a20994091850d0692224c9b580850c5600d404f82f515de2aa408e81850ec6203c28b80d715ae1c5431686d915ce17cc39a866e8a2f4dac9a8836d04de09b48f6831d03e62a6c65087150faa2b9a17ac19904c9021628b8035a6a20994091803505ea0214085930f23021d3a28bc0350be64d4413281230a1a0d24449936b013e1a5404287150db2)) (q (ReplayFast.packedGroup 6 0x280a20ec4a9070110661d0893a880f29cc0d68c408807117c24343eb8cae41721e7c00f06f50f1e38e851306f50f0e0d68a64875f47741628103187907461d783128003113c43287c1000207421d1d2b912c90b8e17183c287231cd4168438b93f2273217ac629073e0da47b142e39dc24bc48ac427596b62e720f3ce4d1c960f6485240d986a61cbc1c8407b80f60c4a00fd36b01b23b6400f83a305ea14ec35d81e709a6131484341e781b2042413a82f326d6040c1d182f502de007c06c8ed9178218f41bc911909da13ac45881330ba2341c5818a811b021c34332876b04da1a0c0f3838b06921434171438b94e228b41c58a6684eb4dac1d182f506f20e1c18e827487474dac0f6438188021eac189437ba3ba0b121aec3a306250d3e5268752866b185433943138626130460f4313866a26c4189938d18ce24e439a836f292222e462687731a2229146348c5316ca143c5ea850318b10cd60d58a4485d714c41754313883a4e32175c72d10590b9627194f884a704dc09a8b0e827b04f41298a26816702cc7b983cd1ed102ce1eb83e31ecd01ae16c806b0166493a15dc3eb12e502ce17282bb24a60b6403594230b8216fc2dd83cf05d614dc0a084af09c60c4c05981ab0a92290a059d31716ba0b141cb810b001e298c05880b312fd0c4e29b854917ca06b452142eb829a0454257852f12710b9615d82d905ca25b429b921f0f964892172c2d900d60aec3268115029a1f2c00f808a85774a8492982d903ce04cc17982eb0626100c17282bb066a30545ff8b7b0716172c8ee800f135d0cd615d82e524a60c4c20182eb05b201ac19a817d083a153c8f084e7069e0a741b7838502a622ac8b794a2869f14cc3288366866b494c189840305d64e3215dc2e524a60c4c20182eb12724e3420e86db05750b9616c92530626100c17581e7026624e4172854e86370dec9e442e585e60b92189d25305b20ff430942eba4a60b641e58613079d0b963868c67127231746008729071631aa11cc66b04722f02171c86903221b2c5f642c196522ef40e58b6a85231cbc6b6428d84fa0a340d58a64851b1a240d58a7884fb2f9c13e8be117ce28a408f817917e60a34369870d05221414361868b0a9e06644438485189a2f6c5a88407014e06143ac8c6d107610dc2678bd4851b28a4295828d05222fcc5f385050d1612146268bdb16a20bac5008a29101a047c05393d285230a341608291110d0a361468a2885832fbc3458251145206ac4cc4291833228a2146c1ad115109f6454827d0d12095213ec1ad145109560d68a7881bb2fbc66386891955027617286c906f603745a9821b04aa09f41a884cd013a13fc144c57105c509d61b68bc484c706b413141ed8512098a0eeca2d03d228620ddd24500ca3b620c5c381179505be0d781bb02de465a04dc09b0669051e29b80d5028d05be5e0816f035e062c00782c5069e06ac06689e6831721840f6416f8e6206ba093c37507be064c09f888a824b049c092810b02de0224093808505a2042c092816f025a0db49f58629021e1cd4312936b006a00fc2ef830b271a0c4c4a9871b27520a441468303165632220b7c03506da4b8418e8918824f02141b693eb05a2049408787350c4a042c396936b006a0204083845b13220c2c5a983870636049c379842926ad049e096830b0a86151426783fb02a2046427993570c5218940b7923b08520e849f083690e6e05847f141258216043c04282d10e5a1cd4386836d27d64dac01a834b024a150c2a2845b024e054490f84cf2449049e08380d726d6049c0c585df252609d40ee8b39271909d66448c6726922b6c58d89e9023e0e8c7b4418b820e034c25d862526d6133c0f783fb04f646ec207816f26922b6c56f8ab315322baa0b7c6bb03161d1475484290fb6029c27e8acd063e044408f8f20824f041c06b80d3097618949b5825f024e05bc26780810fee1f6c2148b6f17062d6454c8b7482df4bfc949816f26ad07769c68199152905be9c684f71671049e1fb8516824b0d2ca14810f06da4fac16887350c4a042c042872d26d600d4083845b16ba034c06b812503de020413d816f09de14bc3fb815104be046415281dd2502049a0eec62503b905be13d8b5d0c4a152427387f704be05bc13a811909620a940eec1dd0d76062c3a2842910da058c0cc878915c212347e64275a2c2054425785e127264c9ca5f416f8c4a4a040b7916126ae194c0b582299e9e196c7a8416f84f60464152816e824f049c0eecc8903aa4d2456d84bf15bd05be3129357024f194c7548293085208a40b18fae824b2d742ef80892526487c092852f10f1049635d87cf0a4d043e961821b05a21cb439a836d27d600d4391830b021e24a4366841910fd043e1b6803504360b4439687350e464b0c04293eb06160374172892902562d4c05a86c122464eec95b8ccf13150216168870d006a0db4042821b2586043c1e58053061603741728b530c89043e042821b069a0db49b58035271a143c268869f16ba13bc27883350906043c4334085a6d605bc268938d02de134490c81dd25ca0b4439a836d010a0c741c3816f09a2177c90c803526d61cb4386812502a2049c270843303122b82111c1991521049e0938f01079a3c1a093c3e307ae3bfa092c4d10bbe097c12d92190d76088c9b585c3024a) (ReplayFast.packedGroup 6 0x2144084469386261a4a126cf9f1f62093476546bd8d7a3f640af8e768d7b05cc0b18e1a8d2701ec73e467d886e26e2211cd430f6a108a33cc15103ca47ec41e466b98aa33548a7465384321c62322c9d7137225cc4e4850313110a46570819914d505be2678290801f003c35e816e8c8726f49b18cfd070118fe33b87848c7b131c618462f99660c4c59a46158f761c222e6c0fb0c09171e1f683e120d10f2e7fe83e11ff101f61e5807c8a370f2c2e644518796114222bc3cb08ad11561e5845487570f2c1d541f1879607c21d4c3cb07510ed61e583b487670f2c1d943b187960ec2227c3cb089d0c4e2e3831287cf0f9c189444988920c4a220c441062510fe21f8312886f10dc189444d889a0c4a1f2c3e506250f8e1f1831287df0fbc18944c389860c4a1ecc3d906250f5e1eb831287ab0f5418943cd879a0c4a1f9c3f306250fc61f8831287db0fb418942b18a360ac21f5c3eb20b1141e1a888a680030f5c000433186660cc21e7c507079d184e4cd8f408c0b0f8c302460781e628f22f7c02f0bdd178633187948bb30f1c4c240d981b20f3a128c2510205172e43983ce8b2f2ff4007458f937e003a2b8c3c729b9006639480188a6f323c3898c8c8a6b4b94a7984048a530b9ca3b43e187c20c4a293c29b0a2604aa292d05b0cb64162263c4c70625147663b848f091a3ed228dc9db1faa125487e45059f5231dc248907c85633f2c873849121e9032615889d2818f270427e40c5818a032453f40c5818a031c57f407980f20c4a23cc1090589048e23c812289c3042c162447d9c7e195c72144798cae196c84a44619de203cc71f443d8b8201bc29791588853158c46f435587024d043384301934e0c044cc42b18a3a255c31889948503017c140416d80be46ac91b814e824f18bc52f4101812a103c04c8100816702cc0b981631c2d02ce7eb815f1ce900460078127002210f4059816d09a20ac2123c131072e041a093c00f00221ccc27f93eb0dd2091a008c0110e3a003c1aa8127119a1ccc26f8ccb09fe4fac2a793cb071e13ac191832506d6135411f815100fe04c44a78118824f049c0b6c00f0e3a47840b642e7801a0054044412786aa10f400786c7271e00449f780b3024e133c158c3130a4a06b459c4267940606b458c412789aa02041fd822301ce0ac4509853304ce049c1f542b193ca14cc1339059024f09d409383a484cf0c3c093830c8447007c50940b3887a02cc007938f0e3a088c55e837f0e6613fc9f580df048f0dac1854223801e233420341e782620b9a059c43d0166003c9c781e709a2177a0f3c00f271e1c748f0854f0e662af2059c00f243200449c7871d06aa088c39980b30dd6099c268831325ca0ac40f3800f09a21c741aa86eb0e6600442148b49007e091a214c23b15a20aca158c00f0a8617cc01386c708f211f423080950557026408342678e3a003c9c782230e66099a059c00f24321c7434984290166099e8f08abc8167134423f831325ca02ca111c00f243200449c7871d06aa1b9c2a786e908fe134418992e503cf10a4059416d801e153c3998a1281a724f42948a8c8023004438e84050b1e003c9c780d30b66176a069c011001e4e3c1ff84e08023004408440178b8216d41c04011930e004411180d701a6003c087801f00421bdc00b830905ee14ac0a884cf095202a60f38312802f088c06b80d300421bdc00880170ae2003c1aa810f0436007c21e871d0d8e1fdc3fc826702da02a40a8830d055a146c158416d84461bdc28280d30436007c21e800f271e0d542ae85650c0e1a6c12089d1055605442ed841c8023005c282822301ae15c4069821b003e10f4007871d06aa1b1c096899b0ff2008400894d909fa103c2f3869b0556090200bc5050446035c2b8800f06aa043c10d801f271e1c74275852f0a861b9c08580b102621bdc00b88c504c2099c0a88119025a2af40b6893a802f0d54191827b002d1416111800f271e132c26887cf0937177c1c04223887a003c9c7871d0d8e088c26584d110a20e042c785d90aca126c03284d90a6603440c6810b081e449c098449b801e088c26883130a0a137c23f887b02b2059c24d45058e3a0e042c7800f044613449c785d90aca10f436385050ae2279429980d10326042c2078323026211f49d54505801e4e3c21e80d513c90c9e46e81370ad1088e2828223001e4e3c21e93eb13c9088e11180ad0215088e19385050a260a6c21e800f271e1c74074943500d20e042938535142613fc1b5873306fe039c18580df02da088a29ac71d0b1e003c1aa86c70a621c948a5860724b6103c38184fd08da19f2293c43d001e4e3c26f89e48a27006c00a80e88a0b10f4007871d06aa1b1c0be88cd0a66034406a810b0a9a04c405886390a0a144c191818d0a4e1bac11d846102220ad4184852b85ee10aa293c71d06aa1b1c36e82410b2e0aac27e867902221a7428dc2a704ea10aa155c4f3081e046415593328a2705f400788c502262292282c32512c6449a27fc00f0e66023227bc00f0e66153a202c51b080a0c4a270c3130bbe146a223c4470625133632f905882db05b496d86592006132672184c1840640ca0b6c94b055614d432c8e431ea605b482e44af95722cf2243c3fb0bbd120e5c4893a88bf321c32a845b9c86059c7a9442997de047453942238446))) (q (q (ReplayFast.packedGroup 6 0x397a189d0cb07ca39aa04ec09d06a2504c08581071c42017410e8313126603a2189c3512826388410e810b020e017413c8377057e2f749cd8531048615cc31c88ad0ece0f240408889080e099c189857fa0d20f3483b457386a2504c710821d0216041c02e809d01d1152e3388435070111e623c8c468a6f2e641874501882e439227ac4f507ca0f8c72844f59c960fc485444e187ca3f0219ec33d0e26235a246cfcf1fae12347f344dd9f36384c1018fa0891f123c253c3cd07b23992247ce6f07ca4342245c3e51cf511e62fe8af08137026c27e44738a0204b44548f6288cf4d1c1c040db81b62cd222acd07129202fa21cc1ad14f510a6744815f02ce3f9c7c49457230907ae0f58a110bf624b21edcc4708720f6c5b0426584ca059c0ac8e1487b717e441b8c8887a7185438343cb8796435c1f28e7887970f841f78e64876f14dc61243b595ba06640d18a38876328ac0d68aa4852b0a5407443af8b662fc21d5c0ff085101f603e906707ca38f21a7c40b141504f6314813d025a3df217acc9f0a960f22149c4d9021107f618c927083e310b42178efa83bb0d3c03541c5839601aa0cfc775035d063e2b687b51a3105d644381a11139050e1b9821b25c103f609682f481f703ec07e8491092a3c1207ec67b1d9903ee7848f11091e3b4a079c19f0b9503c60e28637103d02e6110821b0171036e26e8b1280fb0fbc1f08e3880df1bec1db404d809a0eca035c04900de387a024c0f100063ff42b98d4b00fa3a64024807f01fe001c0ba816302d63fdc7c98f3300d604347f681ef07b6024c99286d3243245840c78dc3158e30fc0d681dc809301f474c804901e6468c01d805d0f8a02448eb80db01c503ce01d804901e2000c7fe85731a960b144e688a1243229bc05e8ed701e64b9c8d092de81e718cc0fe8a9280fb3fe402480f101f6105403e82c5139a22844dc407d80063ff40788ff902d63ccc04f810700fa3fec1fe92f901e21bac01e8415006601240868b53293a3fb402d83b50f6245240f88467264901f604f810701e201fc0018ffd1ff205ac799803d01f60fe47ff86050ca20a4c32d84350b7240048b6925d02c611c45a98f9302864582024c0f100063ff424580070092020407f8e991ff205ac79980f71f26123c7fd83f9254210d47ff8fed052616843aa4049800603cc7fb80fd1f2601ac7f6848b000e012403e8ffb0b4e10d4801407d8916001c0788ff907563a640248ffb07f210d403e8ffe809303cc0248ff68757122c003805d019d03f607880031ffa123c7fd83f9163a122c2de40f3800605d47fe404980063ff4245848f01e6000c7fe848d091e012480340f39e6a3e4a078c003079501f6149875480df000c0b98ffc809b46dc22a404985ba3e4a001c00307a60e040018e1f00de0f4c024829309c2133c0af8f9300da3b82024c0031c3e138403784cf07a63ffc0268ed701e601241048ffb1ff215fc01792a11c3e13841e98fff1fda4af42d0807d2532146a026c04d01fa3fea026c3d31ffe000c02692bd23ee03c469c91772006387c270804f085a0ecc37b87b281fb000c1e9804d257a138403784cf254101360018e1f09c201bc267804d1fda0eac7fd92a502be3e4a026c0031c3e01341e98fff0b4213847fc857f005e146c3f3874d01f90eae00183d3075a0e02032c0e501c60194a81400387a63ffc27083f71ff6167c03784cf000e01747fc84d1131a3a6420a8ac10f461e9c8d787510dce47dc7f6805b076a0eac30286510cbe196c80490012536401c24a8f93075e020407b8f3303062994001846f044e48cc80243af891227244a68f328757263407d8e9881e3138403784cf07a63ffc07883f7000e3fe47fd83ab074226348fb8e991f2a400c20a85cc87570f4c7ff84e101e20fdc7fd8ff900de133c003898d09e903c67fb81711c3d01be7fc84e1075e3fec1fb8e1f005e0f4c7ff857f00de1f8c8a483ab08ce13841fb8e1f02be3e4c25484d280df03c403783af1ff60f4c7ff8ff90afe13841d89007094e10d47ca90030b36146a1d8c3d31ffe3fe42bf806f09c216742e740f189c20ebc7fd83f701e2387a037c4e1075e3fec1fb8e1f07a63ffc2b98d4b257a084c00b8ff700de03c676b80f308f101be93f89bd00de47dc0788f95178219c433683850dc21cec2399158875f3fe41e983ad07020ec400383af131a3a62373cf95200617362168000875f0f4c7ff83af0b9913d64c78e9887630f4c1d683811ff20ec476b874107a60eb41c08ff91ffe0ec476b80eb075e08221d8c4e109160f4c7ff859f131a3a6456089810f46016c8d78fed076247dc216900289c30f4c7ff83e31ff10f4e07c8e1f07f61b9c7fd83cd1ff103f607e807c81f301cc3798e9901f213843798e9901f21b9c7fd83d91ff2105427a83d32362176c8018599085a22f4365d1b708a10f4e3798e9901f23fe427a85790b1a249433090012416195480186cb226e4fbc1e946f78f8601dc22a46f38dce3fec1ec86f309a2057c0b38f931e6601048d046cb80e61b2a379c07301fa1b2c16244f58dce3fec7fc80fd09e91bae2d285ad200647dc7f644f58ca217bc37590010b4a13d2375c65107b217bc8008663200610b422a91b711791b9e1fa92811c3e0f947fc46d385aa0a62365ce1f0212042c0b3815f1e66158c7c946c1a5ca) (ReplayFast.packedGroup 6 0x3a268c4d1001d133e267800e8a1f143c007453f8e5e003a29dc729001d14c6298800e8a671c94007452d8a66003a28cc735001d1446399800e8a1b1cb400744cd8a9e003a24bc54d001d110e2a4800e886b151c00744278a8a003a1f7c511001d0ece582801111fd04062f3810086f717cc0138905197e00fc9ce827900390ce619c843502110d861d2830f07d50d1613a830d099a418a18dc31b001d0cfe21685a504c50cee0108959036a407a18bd14f001d0bf632b8c92859f38ec71582c980b616b40df42c7801e14442d7925b221a1922162c00f0a2216bc0ed42c3801e042c1fd92ea85833504007428f999a1a8c60d4277a7de003a127c10d0da6010419d422b801e01042b1810d02da48648d0421d82d6059c7394219888609f210ac6cd0d8e507a100c00f00a61c3441441ed8f8a05442198fa483d316f411589b8839b217400741cb8dfa1bec4fa400f801e30f20dcc657214106be6998108833f0d2c15a41918bd209aa0c5c5a7085a016c131418580d6239c100820d1c5505e61d082572979051666a8d3b0ce504ee551866e8237313c09d4103885a10bc82e91f71dd9003e8ee82c502062f0408d81ed06de0dec8ee82c5033e093c4c8801f001e1b7c58081c5168d003e08d8c2d035e062c0f481ed028a370c06191dd058a067c12789910236064417e817904ee2d3430c81cd0c1a4774162810303da05146e1811b032240a40c582fd030e003c3a1850d06921dfc3c0875b0eee06143028661042906160c28e9b02ce03fc7154179a3ba0b140f6814513c204cc1278187001e1d0c1a481790d860b0c3c586530f2506be08d8c2d03da05146e180c3049e067c8ee82c5030e003c3a1834902f21b0c594834515ee2cec10c8635062d05168ee82c503da040c5e0811b028a1a8429d872b0ed905160dc8145031606bc8ee82c5003e0d8429f41b9833e0b3a0a2c24f033e4774162874302f2046c00f8133248a05145888b0116522c1c5998af7067e2cea0a2c1ed02664b5c061924523ba0b140cf824f1322046c0c8818b028a072c5a68b6b16e606e45bf41cb8c3208640e588e10581062e8ee82c5033e093c4c8811b031506be8ee82c5033e093c4c8811b035e062e0c5806a835f0a3c10e81ae851f093c0cf874302f24774162811b030e003c361801f16222c04583842715ed093e0cf83b303d9087610e81450f1a205c0cf811b23ba0b140f6819106de040c5e083b313222a04185870d0e563fbc63081ca828b47740a282c4843b4774162801f190506be0cf811b23ba0b1400f82c9058e06bc0f48344833f1d4c8ee82c502062f040f68d130236093c1f7821d092e2c84147853b0d7644441b7874302fa067c3b482a50be1125e1f7824f0466067a1f7c1ed06de44440be88c1033d093e127819e8733104c20b8ebc849f477416281ed22220dbc00f817d1182093c083810b19f61574993424fa3ba0b1400f8cd51a762c342e7419f83da0dbc8ee82c51a22046c0c88103178225d400f818700d60fbc4f08dc30282093c08592bd123e0e643348c8705fe104c2f7819f24f22e8a17fd029040638e2127d1dd058a040c5e0839701a2046c0f6819112ea1d0c07f81ef007a0bfc10293e522f6199c12784970a1710b41e44497a3ba0b1408d801f175d0fbe0f6836f23ba0b1468881031782344c08d8191003e1aec29d9037040a080c8488e4725c6199c83e909f085a2eba1d9c11b06de0c2c898437b8e562a02047c08f15cd0c560349178850b47b4a2e83dc84c71b2c1d94239813202448a7422b888e16f44e941d590da07545b441dd928a014a08ec3ef07aa0f8472c40a7814e07744e9834903320b1439a89b90a1625f44ce836f189a34440518999023a19140c293670eb217fc4e640a7814e06644be40a7858a07744e9873508d20d244dc850b0a66540c6269405011a04cc4c489cd05e6029c4cc89830c8a04744d28185098601ec0bb875c83bb26e421d89c2835f2e3c13b86de804b125c012419f9596046c6034191803e1d2a0a2c01f0a7d04f639482848237046c0f6823906f5046e1bd81ed003e4d4429f8743023604f443086b1023a067c0c8834918c2205488b8315184504f600f810317821c34a4b852d03b9046ea02810317824d4400f853f0ea60e5409e8743141a146406881af072e215c0a2827f09da4eac08d82630216027c430850d06921f243af871904561ac20cfc50d0f92067c3ac426381fe467a0d7c00d057a247c0f7803d19b1067e4088c61032104f609e8bc102060dea09ec1af033e1b3ca02813c835f1d0c9a88262833f06bc075897106ea067a0d7c2c50b1e06ba262c72f0989134e1ba83950a322294068813f03de247a262c611126e315209ec68b09a6131409e46e78a960422063c4570ba60ea204dc09b018d1a6e21d89d28a733a740778eec8a3b1b2429c84fc8a0b1474282467b96562da231cc30f09e905c631c817102d237da31cce3702ce3d1a0e5cb7f1676072c5e946159e1a058c76845fd9f9a058c87445fb90ee43622e7c66d02462f022e6c5cd07c60f3487745cda1b20f5c86545bd889a112464444258a22019404c8091084916ae14e8ed9032a1a6c39c44a389460f022d1c8dd034203222d0ce0902b237da2cec5ab0b4616a4822459b835a291a2b9c1ad14b50f2683683cd20f50c4e18983cd07b2)) (q (ReplayFast.packedGroup 6 0x39bc2948f768917184426684d1091611dc51544a195a6066452a449b833a0744a1d448b88ee068c0d689ea85030b4426c8281021111de29684cd092e143c26a43c187c6122a139c3a50c71014e0068c6280a31c3402985f30cfa109c2a1827302f601441e083b30a6a009ca728381055611d627e84a1022a135a1e0c2730cfa542c02882731e4605ec24d405184e619f40bd80510a2223fca72833d8bbe07961e0857e80a301440bd82730cfa542c24d405182f6177c0bd82730cfa109c3868053067a132c0f2894903d217cc013803d007e150c1d9801f24ba0aac23b840706c209e45cd805119b50cf62f980270016135423a84a082f709cc33e84270be61c340298669004e1eac0bd84a107020aac791800b08e905ee3d585f3004e14fc29d86690a3209cc33e8543084e1c3402983810f6205ec19e84d7022a0aac27e44d782da0e5c4f9433d89aa12f42f9802700a600340f28949007e05b4155801f018611dc1598b9b05e60cf40d68c470a3e4bda19ec01f142228fc19e8a5d143e298453e433d89ae14242cd8a53067a2852284c5090d6905ee1c0817b097b3e442e8803d027d05ee1c0805f0be6009c0298a13055605ec27e9183027f0dd409f84bc82f70e040f2803b061e0e9400f87b5035a099c5148a5b14f605ec50e47b5947e0f0475947b18a32478c15d47ab84e6542c33e427384e614643d58c2504e614643d587b08f670e8407e47b1886e30aa3d7c7af07c60f3487947afa19a0f5c86e47ab835a296c21b8a4e8f3f1b041c0479b9f7e0f5c7e047958a322a723c9ce0d07c6384a31ece7f07c6398222ec16702b238621e0c3d707c64192139c5df04e60f04045838084e70f0433e8543084e1c34029853507020aac13988c909964c9429a83c1080715fc1eb83e31f7e05647b342738cfa0aac2f980270a861c34029827308050aae04a82ab08e9100e29a83c10cfa0e041d98543084e117431282770a221b74370916d080610fea1d843f1579100e2f3819306460dd435d80ff09aa100c1cb803f19b60d8429b82751912120457d445d8022117436692450e71117631e845d0a6a0f0433e8543084e1c34029810f070213543c98107053602223c9c5f3004e0254935813088bb14d41e0867d070217cc01383b30a86109c386805300260054004805d00c211d43aa810709aa13f422e94e90c7a1434142916d0d6e1dcc31785690f1b43c41e690da8ee71be446e80a5220a43c424a8fda8df3066409b824d142e10fc50d43c18ee619f42a184270e1a014c37c87930f1a0f023c9c70d00a619f421385430df2132c3c9801300c611d49979457199d1e4e8ba878d91fe144454e46f982fa179c0c9806910a20de4956932e8d7f195c836467d8cfa146428888ff0bbe1afc1e284048d7f19f428c85df07a919f633e85df0d7e022c202467d8d7e022c33e46bf8d7e19a429f867d07aa018c258874b17e21b04915935f0d1e14bc25986f90f1750ec21b89e28df30504a029325048e0c3401f89510df209d407e46bf876614d45f883d48cfb19a4202435b89e64d4c1ad87388c7b2ddc4f145358cd2177a21dc4c3035110d6220867c87ab0f5421d441f87de108420f866909da10d2263c4c7078618f208ec11d07db0fb472d83cd1ccd139697186bf021112c62de85348603478c18043ed87b20f9486341b39042274a037c52f09e613940d985eb096201bc21a41d5848607521eac3ed07aa0f848644789a062080c720478788ae174e2e9942e8f0b10fc22089d283030fbc0c0912a8f07256c19683c708691e062c99150896b12d4a11477f882a41ba3bec8f1239d1dee008835327bd11e623c8b148eef171c840477387662fc221dc43b218e0f5c869443b879a0f8c8734239975a10ec5d0400f8472003a212c425001d16ae2d5800e8ee34534007409d813a003a09ec13d001d134e269800e8edf273c00744c5898a003a335c66b001d03c6078800e82df05bc007476b9b92003a3b3cedd001d0196032800e887b10f400747659142003a1c8c391001d1d8e528800e82db05b4007476198aa003a00cc019001d0bae175800e85cb0b94007410f821e003a092c125001d0216042800e8ebf2334007475d92d2003a3add3cb001d1d66504800e8eab25040074753a5d6003a3a8c86f001d1d3e49b800e8e9b22ec00740df81be003a3a5cb5d001d1d0e486800e8e832e9c007436786ce003a39dc8a5001d1cde4e5800e8db71b6c00747358ece003a399c891001d0d961b2800e8e63332c007472f91a6003a396cc4d001d1216242800e8e5721d400746af8d5e003a225c44b001d1ca69de800e8e4b264c0074723912a003a38ec9a5001d1c669a1800e8e2720d40074711911a003a383c8e5001d1c0e433800e8dfb230c00746fb9126003a37bc87d001d0cbe197800e8de722e400746eb905a003a36fc8b7001d1b4e414800e8d9f4e6c00746cdaa06003a26fc4df001d1b2e9f5800e853b0a7400746c3a036003a358c7af001d1a7e3b9800e8d171f640074661a7ba003a329d291001d19169c7800e8c6b48a40074619a7ae003a308d367001d18369da800e8bff1fd400745e9a6f2003a2f3d2e7001d173e926800e8b7b4864007454fa47a003a0cac195001d15368f0800e8a93483400745478d3e003a2a2d199001d14be297800e8a87150c00744cb8996) (q (ReplayFast.packedGroup 6 0x173c28c8862867b14b4366819306ea0c3413a8c6483a325cc05389d680f3014c03c8973035a269c029807909965054366875f09a2022c4ec89d7014e12142ef846680f3014c26587c500a6134403c808b0aa206ac8f181d1089a29ca0e8c6cd0e5a1214a858a5b014602f40e88de080f301ec03c8982815314b424b40538996134404783d700a602a419e8109020e00ec173816d0eaa10fc33283d88153134402984cb07ae02a4083810900760b9c0b68755011e079496683d9893650ec1e4ceef08620f22054c107021200ec173816d0eaa0224030808f0a1a021428c80e70bbe048c1ec80a9064e1e321ecc24d17721be4550433d8a320cf2029c4d107ae0cf402984d107ae023c1ec80ff084219a40f243d987ae134411443d789a2132c3604341821205de083806324e502a631781370149014e26884cb0d82134404780a90a32177c286805300a2132c2e6838105ce03fc14e816d02ee4d4435d84b10902111c32d831f1f5905de054805309a2023c28c85df070200ec0448013017e0d3403082e7099603fc0b6829d010a1434028868b0a5214240b4815907ae0c2c1c1817703c647e41a08123049a1dcc5dc41778702001c120832b05e21c5440987af024647fa054c4d102ee02a491282e70eaa1e2a054c4d109961b04268808f00a2030c0bb805309960e041ec80a9061a1abc4f18a2b082613921ecc2750d5e120a0bbc05309a2132c01d83d909a2132c3cf405389a2132c0858b4f007e000c360810b011e0144083805d00a605da2c2c30d04ea0f5a0bbc58502ee105c51b45859d3e0f34750451f8ce2312c33743d787ae0f341f190b286ff002c009801b0112247a0d1c37f035a068c1da8887291a277a272c4d509ca023c96683c920ca10b42b943d989ca08a21ebd0a907ae42921e1c3c70a7e1b8a12ac2550d462f2400f8aee84ab2e4400f8ab4845308a41e683e51c7508a671c83d920c905de83c83cd20d5048626a80c7897613442678229006e0fec06381210d160c3c1d28524824318a4090865b211d0486091862b00e60da413e830304aa09441e188870a3e1c3409085f70bf21a2463d930916e104866668cb7195a4f9c09b812102ee205a28fc65d0f790f0e128865105d61b3c2294255861e1492063c03707f6133c26880c70ce61c3429f85190c520c3c1d2825504fa417a12ac51f04aa0f0c618451f94d606b461a425587d2095462340c797de031c1818b3c818f134401b84070d160374314807f0452031c185851f191204b426d84131ed9147e01a836b07de10849848761221a248c15e86eb084613ec27c827f153d031e07590ad0626104c8088c892612264201bc4d1025a147c01b822909a203ac2c284db018d16162c2830f02e1161628f810b02120244267825107c2054401a80288a3f00dc11484d10b36147c2e3865d08be1614724850d25fd171e18783a51c6d147e26d851f0c520374702459b89a204b22c2cdf71c7e196c26d451f8d16101a1f0c15f02ce3c821e8c1671e950c4e2098786806f13440968651045203ac01b8df7018f17bc7a440378ca208a40b380eb1c72104c2c28037018d08a626882290626042a1e0c71910663a1c0b38f86862739040af8c8706263eba114c2290d160c3c1d2905a845313441e083fb07ee1344075908b20f23bcc10486510cbe08a43de43c181fe1084314909720d63a9c20a827d0f7231ea114c229212e18a4288830f074a4f8a114c12d0d0616ac114851100220c3c49d92b50e3508a606e906b211641e41148ef312aa0f42189c04123e905ce6598cab198e332422c83e90e422fbc9a88c188187030c18940ed82e63dea061c0c30782147a061c51f0b664cac15b80c301da4b342f3810907ca38543fd8e8481db0f946f640c3818603aca79852f0b660adc8bd80ed092e0fbc05d40c3a9e61844297851f092e0fbc1f2851f07c239cc9108e15018637b49a0835d8cde177a061c0c30312179c56e835d0aff04244dc451f8afe4364995851e8aff0fc472f451f9f86057c72f45098a120f5c1f18f668a133dcc1e68f68896312c41f183d7219d131e7c681591fd1130e2a1808e896343d41e690de89170754045447f8332237221dc30f0c360c321f6c519099907560ea85df0747171c3bb83e320cd05ee1d192b902f619c21eac3ef22b6244c086802083ab0f5426686690a320fb428784b10b7a153408e819d098607521f6c4cd0cd2146426381d5075e0fb21eac3d50876110c29786c08877133420283d500c60fbc02883a283ab1d0c3b084cd0a321d2c3339281087607549c58106887700ec07f82e7244a1d543b5943b087606721a1c16102d23eac7a6803d23410a460d18281833228fa0d2c1a503462372047c4cd09a2184439b848b011e1b2c1b586bb09be11fc374847705021b0414884330a1209641a181d1181e32921a1c3431e49023e30884cd09a211dc1488611099a134423b808f15ae023c0cc8a5a8a13184426684d108ee122c14086c11fa2133426883cd0c221334268847709160a047e3408f8c221334268847709160a0436081d1011e04dc7d4408f899a13440e8861108ee122c14087370d822bbc284808f0a3e1aec2198ab50d463f4228fc48b099a1344308847708d20dac554872b13222a440e28a9a8a13184426684d108ee122c14086c11fa610cc0af815908d2) (ReplayFast.packedGroup 6 0x6dc1a340258a5a15242a38629004a0c3c00c810b0102041c1d280d108e6215c0d686bb04b24182012c30f099e05bc2de874b0e7e18a40968025280a0bdc22481b7068e020403f810701a20cea012c5bd025a05bc314830f074a068c239401986d200f4187803d03621c4429d80190cc600940bc81f9254246f41c0402581e204f438880e5007a0da41d28eed018a259a00cc53b0a621c2418c8019007a0da41d280f1027a1c7433885d5004a18a40ba905e81e314ec298871d007a0da40aa85d701e20c3c096813d03861332172c4311df1070e26783fb02a214aa012c53b078e00920aac1550e2214ec0d88369007a04f4338863b099e0ce41c0825729fa0c3c20c41558a7619c431d8531007a0da40d8871d0e2217fc1728cff080a1dbc3f4825706120bdc3d9413d807a0da40d8853b0a621c7438880c10e0e0df4331813d0b1e1cec92f91cb23d20e940bc80fc827b06c401e836902aa182c30783570279055629d85310e0e4914060863701e211b423f403d836214ec298871d0c1a133c21580c10e0e0df40aa82f50cc61e040e180f10b2a0e0401e82b305ba1cea01ec37d007a468439d41c3838614ec0d8842b0e0e030431b860d099e342c1cf41c38a7614c438e81b10856055438387810c1a133c1be817d06d21c441a881c307a6450c119830d0a0d10ae1b48a12873f186413b862686e310cc3e943698a761bec26684cf0a8a1b3c42c81b10a621bac8f98d0b0d52173c16e871d06e234440968781012e3d540ac8fb2838f0da41cf8f54836314ec298848d0bae03c454181b1091a120c415860c836314ec298848d0bae03c413a830d0e3a1c440d8876d0a4e144c98e860d07f610aa0d8c53b0cde12342ea81b10a62175c07887110d561c040e389490e760a6a0e3c48d0baa120c0d8853b0cde1c042eb856d038e18fc298871d0e221834063903d23421cec2934483891a14ec29885d701e2126c06087070c6e11b4241449b953a14ec298848d0bae03c4541448d8a7619ca241d24508ff341c392444985ee11ca214cfa91f5a082476543d7853204b20d4ce2503520fcc26e43998a3219c2120c5190ce5074e3198210836314ec339866f0bae250a0cdc1d322fe146a053c241086a06c40cd8a5b035625e44d0875f014d06c64e181b114b503ce07987708337270c0cd8a5a814f029c4e242a7937232242228c70851f39941f890e084fb058427a41298252304409a8ade849b0e6484c4045821a0114010423184621e6a120c43518e611244e3423b8cbe1974845423986ea04fc0c9423187c60f347e5421f86de05420eed3b3021507460ee932e8353384470683e71c25067e31686311441046e0e889d88133004c1a686cf021e0424083803b015a026402b859119aa5204118811b099a0fec24385dd0aca04ea08dd3512502146493b92ff0bbe176c1fd807f13561d2c16087f702a20e0c13e8b788133004c0848107016a00ec08780110d9e0d3404c811b047614642ef821f090e01fc120941b0656067c11581a928f61c0c09641a982124a043a5876b26a2471413e828f0352093411c8bb88353058c0d484a0851f10cc246427d8e961dac24d419f890e1d2c3b3827d285a067a13ec4870e961d9ca3d809701a6427211dc4cd011e0e341fd80891892515c1b58ff30615087e2c685190905046e1a685cf070e1eb42c68482812f155413e402d9c2e059c79540138026024404b80e900d2039407f86cf286a00a414d802d26a2087c08d858d24b608ec80e85dd07da146426780530a4e0a3c35d86ff179a09643778694851f1aec029842901b62df470b811f82b2380a08dc21f012e0394009829b012200a4a1a80ff01d201a40169351016a00443678513069a21fc1eb83ed0b9e14641c6824500a604ec3d6862b094a149c2ae82a704ca1774267811b15ba1bfc08f84c70da22bb208fc25915c2047c21991c3051d046e37f819904b2131c3688a6d14fa046c51843d7a6a24bfc2ef85db238a0f5c2af855d081e12b41ff421f812e0394009829b012200a4a1a80ff01d201a40169351016a1b3c28985670ab615942d885af081e087c43f82450bbe0f5c25686410d7a02cc23f8258895b014c2a18427099e515c66791d287af09149a8808f0ea2515c132845b146a0c9c32a841309023f1a122c5190cdd087e05a8011069a08ec1d983ed0a320e342ea805306463124a2b819e805b02d41a6947f043e00b448383d7076500b610f85b10ab6159c1a686cf01320044113832b064a450c178872b0d32177c06384b5048a00b484f849b8a0a15a2016c0db0902240432a85831f62390c819802d00d509160699094843f02d410f832522861cac2ef80c707fd087e10f8011069a241c2f9858d004e187c01185cf0fba0c2a10fc34d043e241c301901c813316bc498409780260d34087836d016e086ca21809725a2521204bc21b06da50a4968898a8027004c0878f411252240a009c34d01ca0a6c50589250216004c04c8097048a0d94241889707d9120e1d985da81c350bc8a3892a80cf019c070446780a61352226cc6f1db1077636381dc888f542c0f2443f80a61a9418643d987b233a41f18cdc87b30fc41f28da880f31e4c1f884e080a71344029808b07b20e0403c84cb09a210fc286875c887f13440298079095a2a721ecc07909a2143c32985de87af))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc39984cd0e521d943a1874b087a248c67f890b13e206743a384bf07690526082808700d20524099806307ee033c27b87290eca283c491413380d20414010807b0265052600c83990a3216e442f88fc82670414202402387de008a082c0690b660fbc08280238046443430085da820b0fd4071c58d01c5021e03480870b6618241fa80e2810f02d40438063019d038e4918728810f0084034840500f7133c95092bc804301a4043807b0292156c1dc83bd0eae04142f98cd5034e0c5c279840b0042101401f8083264e07bc12b873304f6046448782d502a100862ad83b9077a041466a87570b8216e403e805703920eb41fb802110e252dc14f80e309be0e649e640e3862e13b437e85f30ab60c345c580e3019a036425d810b1bba14543e28a9d13121164291837503260f7c099821709321f343bc945f045a25ac1a48c4681c7042c6ee89d308fa12ac10584b72065008666a8317081613cc2f981a701c60c3c18681d7121e0b5497a802081c74edc29e80e30b120a7431941058eae10843b088f70086041420581e303c2008414b876902320b5410f830c829301a403e808700f6015c1f780230b2a10844918761046e13ec22183f7099e456494e81492542055c4ee83dd1719055e2ca81570841052603483ef010e01ec03e80230b2a10844918443099e4a748ac83f7137a05240abc10929c505262ca842100fa02d40ec830f01ca0a742c48649024606ca03ec3ef00f9021e1f785b30b22008c03ec409221a335418b407b80d201ec1fb84cf254252f203dc7430cd501a6915807b00fa5384a5e808700fa538403d80690086042c00492b9073205247a086cd2a160e8a0a4d2b90a8a48ac14e87a103021622034c08700fa538403d922b0292055c3678069053a0f742c480e501ce06062d186930365039628c833480d348ac15b806922824d042ad853d03c60394212836f121d055e03e814903c24f542ad917529c610820a4d4e1276e4c345f8408780fa538402b807b2456021c0ea844708ce14bc24f8181297a09cc18694050421021e03e807b2456021ca5e807d010e01ec0a4846708090526186815702922a720abc07d010e01ec202830d010e48ac3f0843b03520dd407286330b1101f603d922b00fa0a9c3f0950b02ae09040458831061a10ec0d4837503a5090624f950b0fc214bc91583a1061a0c3c21d940506520604108c34102bb0adc034829482af01ec03e82a7093e542c029852f24561b340ab86eb07420e0c1c2851117e208041a083bf266206040748517006a0cac18582b525264af20abc2a72a161b343f086fb00f601f491583ef011605741ec932f062a0844319836d048a2f5c0ab8240854f01ec1d14245a4562f5c1368269226e1d220e9c0e503a506a61b9843a80fb48ac9729381268e119c0ea87c503523894192849107ce0fcc731407b8b6617742c883af22f616cc15b932b250253cc915807d0aa6014c98c92230fc2177c2ae8901019a0f0c2208431113a1d8c0c2830d08760ddc676864f00f6390a002c17f000a0af464e41e983d201ac106820f1c7d07a6035947d1c6d068626f890101ba05ee10c80970356094444e413d812e117436b40f1827a03c208ec3ff023900de01b8c8906761c3405d84cd090e0d0c11d86cf0c4902ee01b80bb03d202ec01b8c890e1a023c0ea84d50bbe1074a2d815f00f102ee01b8c8906761c3405d89b9099a023c1a184cf0d9e17a4312834b024102ee07582a7006f0cec38680a7027e00dc591803d137202ec1cc91f70ce64af466a8ddc817704fc19d829d02122b3c0d089b8806f2c8c053833b01761cb4386836f1a224d2c296871d025a2894314808d0d9a494c09f86511202086401b8dfb1bea06ac3c34037814e1c3405d852d0e3a0cec1b78d110c5204fc04686cd24a61cb49a589010bae175434f84e3099a15f43a8925f11561a0401185e3025a2894910865100ee26e422b80370f8217847ab86750b3a32344848c7b0d0e0d6209fc0a706ae0cec386839b07da023c04084cf07f60e643158c7b191e31fc05d82f90a5a1b3409f8c088177293c0cc8ace814f029c1ab833b0e1a05ec4dc808b048a16cc8bd82b7017509161cc85b906d105ee1f6808f048a13545f883bf02f5029e1ab833b0e1a029c1f68391011e13543ad852f09c6091447e8399088e4b72122c2450bc2147ca4b8098848b0e44122813b0b5e124a053c0a706af0cec3868019019a0d5c21a4369878a4d0495c80bb81763a3a1abc01907da173c04784d5251a28cc95f433b876e0cec386801913c61cbc23b4343991e1c3c646433b99122aec61243378b2618fa0dcc3370372424a19bc6590cbe4232192ce2509ba1244740904d0406408a181cb190e2e2d1207dc63301f5071695a8983038a26620cfc6331de9049e4d9819f024e285a180c337181503362b98c2b0602296c0d5819913862b5c2c780cd011e1bcca4b8ca3069632446388b6d0a062f82180c5190ae630aa0b1c1631f49090e192838883f30fec39441eba3ee04220e1c4d503a906c612181b0836f53a490f9261029906c69f0867a83470f6c0d681ea82eb0c0c182834317a212fc5e7416f8cce4bfa0aac65f0aea155c6db413d82be056470340f19c36059c79740c5817e53a48c3403d8a321d44373402594260c3c29685470a920094180862908e6) (ReplayFast.packedGroup 6 0x19c40a291bd0286001a036c65108220e6428c91bd01ca15ac993800702ae03d449a400580be020c010806d07fa505402f808300da0004010841101d603ec8af8005255e021c4c680ef02662af409382eb01422b62099d08d20f6082477a40ef824633540778006800b000400240fb800203ec002c08700be020c03f80050002014c03683ef0822263415e84970da61d3c27586f7124619ac8a180070372050c55e81330119050e0758156826719340fb82d3059a0f5c08c41279542066450d40fb81d6017c041806d00021044043898d016a284c175851101ce038c66a89f1000e53f40ab80ef832650bc3d387c308a20bf477884312119038e063812326a20366240812902a23ed205cc54300a61b1c29986e109fa039ca6c8117056a0d842034087869e0c5a041c467091501b62ef83fb0ea601b41fd800100be00841f7898d08861d2c26684ef09e2248c93b8cd52286020c03f80b5015e0af4a0d808702a23e441ea81130fd6033c17480b906d60672067c93f05aa48b44f840b985660ba41b58175076a12fc42740b791ba02860cc8126810f0084000805f07f6263426683ef088601b493b8083016a248c49f89f10a2214140ce4083a8da1f144f980fa80db0fec071405f87de14bc02f8442804717542eb802280bf017c297800100420fbc1fd808b0bbe033424b837f259a282c4c6850b079101a69928447080501860918abc80bf017c02984cf05ce4c9422380210805017e297872880933eb432b8fb0804b09b41b985c88003008402f83ef02660ff402984cf035200040248025131a02dc02e806908420c5c34284890cc21b343af8f350e9e1f1c9a8923313e2076c025817b0de1012e26d80dd1ea90096099802100be0ff426781a928da000414e89f30092009483b8ef11f5a10bc3e2813728a5012628c885e804b00041b6802100be04cc1fe84cf03520094628946d053a27cc024879104da09bc8f681650912033c0259419297e47540e289888097151428884df025e06e4121917d03ea0762024c00106da1b2c010923500020db402f813307fa014c26781a9004a3144050946d08ca0fbc02485310a1a1bec12484fd066e153c2ca809508d2001c102820f00961e6429c834680970dec81a865f01b90126142913e804b0db4210803b019e02e49704001835204cc010805f07fa133c1f78411004a248c210803b131a033c188826d00da000437292af092d0006186827520b2414c82a8eed0a4a10bc0004025835204cc010805f07fa133c125802500960a1c030898d00ba003c034816509120de417083a1061a0ae4041831d06a60a8c13580490cca217a024c411227a15e489b804902921bb4a1787a30f52452432587f30fe21f8c0438205205640d479f859f08de0554482929b0d4e40da043c1b320ed020e010805f02660ff401281a900c201740b283a1061a0ae44c6831709f2003c025806905c2122405080530496104429b8b8d0b2615dc34b93350b321b740438049037250bc3d187a70c961f0c2278067040a06fc02d907680cf40ac216903280c3008402f813307fa009402581a9099e014c20881fd04da0184186837304f209a410d89b5000e019c04180cf19b6164c34b81c104921b741bd8149126a0d7ca1780ef0f463a844978ea480cf04cc010805f07fa133c0128061061a09b402583ef00da33b49578561092d0186012826d03fa06a4099802100be0ff426783a1136a33540b28143113209d41bc81ec80970c3c0bc4025814204cc010805f07fa06a40298061019e0c5c276806701b20c3c1d281c9004a0c74137804b0596185c82f853911390096099802100be0ff40d4806103920c3c26780cf062e13e42768489153a065c0128f3522ce1bd416f41c986f22a7206cc0610912059406c82b30ab2164c02587971c4d0366186837305b2065c54e406783520184067831709da0c44005848902ca0284099802100be0ff4267805300ce47dc12d8261004a036418681f51375036627c82b30b2615dc92486970b7e36c413a80d907d61204830402580a60c3c1d28361004a136c7a341a98266008402f83fd099e007c0d4815100fe001467281ef010203ac029841104460bac1b683910a9e072418587f903a623dc21087610232263427c82a507ae001c0eb825d0246076609484811f69075e0ab8149126a50bc3d387c308a210bc83b865b20f1074e010805f02660ff40d484cf021e0e442cb82eb003e054404080eb08224f544f88f9922da0dc47c9815705fa3eb20e4c10f0722165c02994290242254c4f88f9883670b2481741a9806a088a0c0cabd17120faa099c02103ca017e02f8105026609b423585b506e6206a099c3ef131a108418b84ed03f201be29a849680bf0fbc2c6892308422634099806104da017c966849680bf017c2c6876112460fec2eb86c300fe01bc94d85050f8904ce01d81f9011104160e08249058901ee29891f080d3003c88a402180d201ec0998181004204143b292a0810f41a4043804883271afc83441818b664074210413380f601a409983f5083d04ce034807b00421084a678105a57a0c5c1fb874280f700840348411020a01ec328813300c60fdc067898d01d61ca43b28007087a055e3c38149a0d2021e102902880f705240828087004201a40c0807b00d2008404381050292055a0c0c3f702af)) (q (ReplayFast.packedGroup 6 0x20cc515804f1195000e2ef802f00120c3400a800500b6019497f804500fa000c16d8017203a1d12001c0050042104400185f301f101962ef802f00120c341bb807b0b1a0194034400380061e2432a80f480cb494c9228a9c80b7177c0178009061a0094350805b0a620ddc8ed870b058e003c0f9925303fe2a7202dc04500fa00bc03b835f13864bfc2ef802f00120c3c00a80050042000c1018067002e33bc80e85210e72013e85086552135011697f85df005e00241878025000a01142908cef001e034c72140458e7220cc724402f8bbe133c00a80050042104401783630a9e1bec97f804f008a005c32192511a66407438f829d0f8a10cc02d838b00ee382202dc74500fa386a022c05b008a01dc723405b89020e2c03b8e430caa03e2027c5df099e00bc1b1854f0df600540028021082203ac0848d33008a120403880f8808b000c81b8e470f4a41c2017c02f00a6334c26f8015000a04b40d092530d9a04f2017c00500a604b40b84015808a00bc66a804f1222011400a80050215013e022800507de008c06184670cd21d6a022c5f30b220014010804f0bbe176c48891b1008a108426785b1290234ec39e80b500d21bec1b1853d0716034c951404f8b22008c23392fb0bba14bc210876111ee16bc0218d3b081612e433781b5141a1e52022c591000a177c2ed89112362108426785b100d2520469d86fb06c614f405a8481084a01f46f789d2805f001406180230842244469d80b5002b016c03e805b034e001401084110ca2038400a804520f240c4061908b009e16448d8842120d64254a34802f067e425c2c389a8802b0014010841101de52f42ef807700ea0054103902b067e40ca022ccd50b2a00142b780210eae01140ef8871052e0e042ef901d062e27c426f85cb001e0c346a180cf07c1011666a80050466187403692d1062e102c0818045276e14f403b806501920a740cf40458466040c2ca8757061a0c3c4198739008a243a081c545133d038600280210b8a0e0202dc0051c82335401080051c760e0402d80230451016e715805b0822177c0708e431bba0cfa07cc651023a0e0407085df000603d417f858b285e00e43d191af0f1240742cc80f91c7638ac4d4818a81f3080c81580671179038696891b11c8240c42c8820301f101c601080050702008c08e85f30caa1d8427d8071001e0b1c07a4071800a0fbc33092ff01e901a61f7910d1246108401080050702009400782c7023a15bc004830f050e0c34208806900060bfc0708227084601c408187390ae214841a982a108be0f7c55e410386ee1c2c14c82dd01f70f842d04071903e1dc441992da80d351a42c88d3b0eae44a45c5876910661ce4022c2d50dfd009627d80710ec1003e004830d000a00841878411001e108401283730ade09e43ce83811a76092c08e810901ae15bc15c800305fe50bc3d1864b059e080c0af81671f3e093c79f4025800a0024187830d06e615bc13c879d00420e0400784211a76092c08e82b90822000c17f942f0f461e9c32587c3059e01f4101902b2062181c32a85532066097c14c81671e7d003e004830f061a0dcc002827900420e042c692d1004a49dc03d800f05e21c7c034810b1bba12dc721845b008a130403540f58992000a034c0050042073408e8009061a0c3c13c83730702163493b82f123824b4438f856f0f3a0fbc69d841b049e13f4296854325b6011e55e865908b5002607a8069000a0084208800901f6040c0238381122201ac1068075024d040e002802108220e0407791f7122201ac6f4820d20aa414c2e9860681f7001407d80ef23ee23ac106821300d6244423040fb81d601f40028021008e07d41c08911203a0e9c035820d2895011e1b994bd030a223c13585910b621d22004c0f500ee002408180f50042104400a80fb040e019a00ad055009e049a004c103000a00840e6841100da33bca0d949d002a00240238105074a23ac093d055067e4172082c12b2841040e00280211aea46c41c040f580d2001401080f5074a2ae407d810301de16ec0828d7501ce49748d881cb28b61ef2082c005004203d407d810301de47dc08486df1539040e721842d1c7503ee1828c2a81eb001471b40efa97a4cdc0c2407d80ee274a036c00500420e02034c27500da001401084111c6e4154027807d00d2417203ec02120aa001471b841107fe133c03e810520a615e42c88d0b005e0ea40c290610f46040c2d491af117901f671b804f03d252f482c839d02061494432406d84ea00140108e3720aa01b482e8d75276246c4a5e406d809e1044034c42d0b4a01dc131400587de0014034808b28da00048dc872302da179a034c0050a5a000401083ef0a9a01b403484cf01020fec037801b10ae33f403e811301ca0c3495f8661053a0dbc2a780e7131a170c21083170c122cda072c3ef0a9a133c040806f022614b425e83fb0742021c4c680b5032a50c44a9408782fa041c210818d003901f637986cd248a179c39c830d131a004442983a080df135c3aa406980a60b9c2ef806880db0fbc002854d0a5a0004010848500da0b9c2339405028e0af4210806f0b0901b624283ef0ca6153426983fb19fa0c3450683a100fa4c9c4da855b2401017e26883fc800b50540008005131a021a002c05f01060014011800100da284a050c1070ca2) (ReplayFast.packedGroup 6 0x440108069011a0b443ba84df002e23f433f836b0b32500c22a80db050e3ed4036815900723dba034c021009a163c49d4021809a133401880ff07f619cc66a86710ca200cc1fb807f008e0084075804f242a16ec16880f3061e052a026c4cd006203fc1fd867319aa19c400c803307ee020403f804700d2013c9d4921500120132034c05d00661334267803101fe0fec3398cd5000e160433880190ca2011c4a2808d05a215ec47e8227292a16641b5851b06161f8c14381ce80bb00cc26684cf006203fc1fd867319aa001c2c080190ca2011c0758411098a01744a282d111fa166428d87e50f86115a02ec031098a02d43798411099a133c07f83fb0032011c050804d85a201c2018c4cd07f6013433986710032194401884cf0102011c3a78107062e04fc8fb80110b1e4f544f1808d05a201a43ba801709b20dac18f8fb4809b00c401980470e9e0c5c32f8c888063013420884cd09a202040238021155e0174018830f061600241b5872b0eea025c918877f1d5500c626683fb00ba258433880190ca2011c0108aaf009a00cc267808101d6041c8fb803100ea4d44688836f02a201dc30283711d2d01de1b88fa680eb0c340048071876227b2018c2870022172c2ec93d505521664035803100da08140a484151d3501b62c0819a80cf03ac214404f81d601ac49a8205009e40aa02ec4cd082201340238021155e016c1d984d107f601741e38277015245b40dc88cb01bd01762668411009a011c0108aaf00b60ecc26783fb26a6189403386cf292e0b449a886b7240a05440dc81d880b70c3c185836b071a1b2c1a68624809b00cc26683fb008e08ec0268e9f08263a9a026c0eb0c0a105c8354033899a0fec02d804d00ba00ca02cc40d0bf500ce0758ea520d2016422b80330f0e1f040359149071e0ea42c3908e80d30b4436584d906d6036c18f81431f25005e2db801701e6137c1874067861e0c3404e883280bb13341fd804704761944026805903721d3c18b83b3006e09dc8b6404d80b613341fb83fb0102011c07f804d0ca208ec7789077037210bc02a830d001250ea02ac5e505a21bdc6ba86eb0e62187a026c0ff099a0fec77880ff099a016c26783fb01d60174168829d00ce015421780cd009a325456a85990b5a16a409b94fd209a49b47d04067899a0fdc1fd907680bb13341fb805b07f602041868009287610bc83b405b899a0fec023802120b10166752841520d1013e32f8208808f1334839805d008e0fec02c80ff2126167c075804f004a3bda027c04701020fec02e804f00b203fc26784d70036424c089817f0822104c77b80eb085e082406681b921360ecc8b6925d017e08f444f4059808e013c2678081020e03dc3a783171d5e41cc20a8f590306293a027c05d008e0fec7db806701fe3abc849874f062e013c839859f00b203ac3028ac100b6260432887a323ee04e41d9925d0c9640e412581be809f03ac33987bd191201a420a804f21c101a675f84131d8d019e7db805d008e133c1fd85e700ce01a477b842f0c8e428a034c0691dee10bc066830105ae06245448ad506f61ef2033c04707f6133c02e8fb70bce01a403f879900cd01a6034842f03122b5a034c1611df9019e2f38fb700ce1254851406780ce067425082d10df60c9c07389b680cf19c490a83910339017602383f720fd011e023805d0952003a02ed07307c60f3487b84cd07f60f3483f405b83721812027c421191218142804047809e011c02d806726820174023805b00c63edc2ef815925263dc41f18f8480cf011c0bb805a80bb4a04338405b801e011c7db861100b6056402e8f7680b718440238fb702b2016c284805da8ae4a4a02dc5df00b601741e692931ee1016e06683cd085e3c0a027c08b008f011c1f883e31cc9011e0238e83009e16cc247404f808e129c73782b7008e3a0c2ef805b0cc63a2c0278df080cb010c1dd405b808e016c2538e6f1cca030c2098065268223542bf4065808e0d74741405b891e0f2c1f7805a808f3edc023848f07ca45eca79861102b6515c7b8405b8946125a027c4310199011e1f2828e804b0154217826280431c34047870d004a011c02782f3011a070c01086710b1e191413a83a504f203cc1a985b70b76337c33c82ec809f011c01281c300320bcc386808d128a09d4182804f0baa016c55f801f00120e540fd800d0102061455381450215016e0468280809f02343388a2b0012133419c80810701011e1798025008e1c340468833142614c40e1876d0182007c39a92850aba1794a0e8239099a1a5c090808103b9011e00882f30e1a023413a83a5095e1dc41a985cb08961a4434683030006188c11785e503710096179870d011a0094a028a12805f10dc066402585e61c3404682748043175407983a4802f179419b40158cee153a007c08f038500164f583ed035a2afa001c0050006008408e4003804200140018380801314b411c40038006008c00280210451000e00a8053000a177c267802f00120c3c18680250006005c2b7800f00d20b1c2c69277009e186c1ba804707de042c0848497015e106c07485130959011e029854302124b6c2938046809f4704027852d0525013e1f784fd012a042a022c5312019005e2ef802f00120c3c001830d000a0b6c00b8cef24a60b4c80e85210e76248c0f5870b0e72))) (q (q (ReplayFast.packedGroup 6 0x15a02ac52d02fa21fc27e811500ad00be028800d0036005408580bf06a20044084800904f602a400587230a5a05f427984f90202103c45f89630136443c2b2836f06fa0634017929d04ea1ce41c980cd085a415200ac051001a002400d854d00161c8c1fd80550556103c2f5941d002a19b40918ce301fe12041268c8880ab00342a6852d02fa015c23a8055065203fc31a4057801a002413d800b0e8214b40be873b0d9a0c64194830d09fa5364231877b1b1101562a6800b0e460034004882f0d7609ec054852d02fa043423a83210666015c15a823f055a085428c82510fb612042f88a1080a3002c3918051010201ba028c0a900a2033400580190ca21c8c027804d0e82042408580d5072e04c433f804305c60e040b7800b01d6321c22d806b062610b4832405180161c8c027804d01521d0402880550e7206ec9228ed9089a054c0688397116a0b7435681ef0aba1a5c0ee405580161c8c027804d00a2153400f8741002209dc073801501a20e5c45a81ef079e042c4a4867f01f501460058723009e02a43a0852d02fa014439c86c70ae213f4346846480a3002c391854d003e1d04296817d0376491428e91c1093a054a026c0a900161c8c3a082ab007e0044023804c809f1b349a8897502a501360be873906b61472023c54d0152002c3918665002a034406a81ef154d00fe155854d0152002c39187410a5a05f401f853f0cd21994347801501a24a740f78380807f1894363854109f900ee0be852d0d8e13f40058741025a153406380a9003e003408a94ad01f60fec05c403987de002c3918293006a054201bc01b141500ce2198a8a804300540058021076633fa010c0210022002c08480070246322401987391db22af2019c1230016042400880070e1a1434087829d26aa296453b8a6914ea286c06589e8804300540058109000e1c34083803b1606006c049806f0042048c55e850d26e24d545088a5914ee286c13889e88043189427b89e4802b041c084803b0016001c1fd8543002a006c056806f006614643988625004100ce08480150036041c01d806f142500560058109000e150c21383f709a20fec083803b03de02fc0bf80330cda0e643078cd5055608f400a84fd065218d401b40158022045c23181110d2e4a2c29b8014806f002c08483fb00660e645094033820e042401d80bf0022002c0f7817f09a20fec003803311fe33549a982ab12b608d411e80370a1a043c14e86b729fa00e409681c707420e0c185809704fe23ba01cc29d021e002c08480070a1a07bc0bf8543084e13441fd807f020e00ec3fc928b26a208aca6c84fd03b2541c02483271b9500de008817f001604240038543084e0fec39c899f0d9220bc27e8abd022e0abc1b040338212002c0f783fb000e048c01981150bce2af4010c00b018e14340104033820e042401d80bf0016031c1a8887f07f6048c00881ef02fe001c2a1842709a213f4198840f0ada15742b28697104e16ac55e850d01c500c60919356805f0a5c1528118804f003c28c8667061e00561d280368017005400585df004e003c015c519142500560ea800b0bbe009c00785190cd2119ca028147087e09d4044803f00760052013c229075e002e005802702120e049a085450071009e0ea844700164914013834100c60bbc9a0808906360a6a013c1d5088e0134118400b83aa009c01884270402111c2338053005e011c02882310682018c24f80ff00560224949917509fa002c2b3855b0aca0a2c2108003006624ec027940504ea0f8c7dc405183aa00c42138201088e119c029802f02c20564026834100c6127c07f802b01124a4c8ba84fd0016159c2ad8565051610840018055009e00ce39886cd00a21a74019405587c63d6a028c5190e621b343098620809f075421f893a809b05640ea82e700a64c94284404783aa111c7d68159004e3d3c17381d500a64c92013c1d5088e01e4013815f1c7e075422380390d9a00bc398807902b209f40af838102124d0402980a5026a0f8c35f8dfb18324e1c18380dd0c7900e60ea844700f209f42338381021604240488273061a50140ae4027870204249a0810b03aa119c1aa866d0732109c2f9805119aa009c20d824103a100be0ea852f0986070a00bc519011d003e00b800e802b10840d8400f802a003c00380470a5e1bac01780a6806f03340f882e52169003e003800e8067025c01981591eda0f8c7c140339fba0f8c7e24031811e0054266800705ce4c94223867108064d041a04015800e1334023808300a60b9c2ef852f088e4c94018808d0e621bac4f08015006e100c03194e10682310c07f805908a60f8c8354031800e020c26685df008e005c4198031233a0d12018c83311ea2af200bc3c7000e1d6c0074015899a014c00382e7010614bc99285df088e1cc43758403065a189402d806329c204c4362928a800f133402383fb000e005400b8b57167a08ec02a81b8802f00cc023865f000e133400b84070a8a17a402a834b018d005e00a8007006203fc26683f70066133c1fd804710660234168829d01ce005c66a80c70043038c9a886ba802f039c075804f0266190c16c832700cd005600384cd0066133c02383c704ee02a432f84070d96137c1b5801501b1001e01880ff099a00cc26884cf07f6194400c86710ce63354003805d009a) (ReplayFast.packedGroup 6 0x2c03f800522b215942ad83f70e86001c0048511006600c2002c00b00360fdc00487650e4616f41dc8005005600dc01893510696002c003850d078e13a4297808100fe4d4c3c186b9114602ac0a691631b123fc41c1801c806f00ac005876500122792015c00b004b001c010c00900550016005801b07ee001c00480210a320a44002402180161d94003800913ca16f40058723078e1d94004850d012e18a49ab80090246189408780b72139006e005801b099e0ff200dc00b005e001c286801b26a200240a8839900420dc402440218d76076200dc021005e002c00385110732006c02f80090c52025c36c804a8043002c02f812c803741dc02780370036423400580070a1a10b400480b7006a0c047d6401b8016001c01b85110036013c00480eb02a200d49a884d90042104402f80970c523c5c82591030b4e009201bc009009a50ea00dc00b000e0024023915f0036033428c842d085e441478a84d91fb612540ce401b8016011ca7e855b00fe07dc8af800701020114288935103c6006c0288385006e048c06382b1196500de2b2855b0016020403f80090c420ecc05a803703cd01461b5895d070d006e00594fd000e144403f81f726a220241b5856700123e4426c814f05b2006c8988b0313e21d6400181c6808b002c03f81f722be0114004819d034a441424a8fdb1f220b647c081692181011e00480471f3216fc0288055061a0c6c0a88597021e27c4091812909023f7a02ac00b005e13fc087877d285227c407f80c70e260492028c00b000e033428c830d085a09d48604047808e013e066804d885a4232023c0350012018401a8009009a011c49d404d80160dcc3c781ef03ea00d400380090f320c6c39c8801050604bc4f2404780120602021c03b203900fe0048109194e042a01dc56700060eca019c61f06ca1882009c58d00120b441c8859700260db489e8191037900be0048a12804f0024030401f8092003612980328013003400a80090de6002c3b283ef003e14b401384710d920064286837d1db20bd448e802f188200fc07f8401058e00ea01fc00b004e0064006801500121bcc286802f188249143b281bb02a6044c13b801f0ffa11c43a0810b058609d41868421010e0fac07280fd11e6236a017c00d07de005400480270d9214b4005876506fa247476c86f30a1a006423882fb080e00bc01d82c3061a0faa01dc0ff012a117a017c00d0de6002c013850d0032007c942800304cd009e013800d0016005400486f30e1a1d0401781ad087228bc99f8a64805f0034013800b0eca1f42013c00d0de61ccc25d870d00161d943a080270a2212141288172804f00340058765002a002435d847b04ea0c348304015801602042fa40119ea605ac842400d80220f1c00f801506de003401380e70a1a1bec36d88f50e6a1aa4a0e4027801600641f68519292a15ec68880c6801b00542a2829d0022002c017803b02160cbc01f800d008e133c213804f011a031c02d80cd004e10b40214047802a007c1f680d2807f005401d810b053a03441b7801f017e1cac069403b802a007c00580070a32034a017c0150a8a0a7406882510d9a00440058741005e001c04084270a3200240da91a109021aec7c4816b21fd00be085832f08b5005600883c7003e002c00a8427001e0424085802f0ac600ec00480b1007e189400c80cd004e15ec021842d08b5010e1e88e3a807f004400a8427001e042c01d80090162010c084802f0ac6002c1e380c7007e4ecc16c8c87001e011c96d80bb08260bfc0354047940606b423c403f802a002c063803b0022139c0be8741003e0f1c213800f02160424068802f031a158c0048043016200fc1ef84cf26620a8c94e87270702508445786970d6215b409d81a2807f0c7411294bf031e4dba01dc011002a109c0078109021600bc2b1818d01aa034400584cf078e139c00f817d08aa054c089803b018e0a2401f874d01ce1aec1e08b1f0e7a101a01fc00b003219bc2f6813a8077450c95d402f8e760dd41868011002a109c007800b099e491439d837504ea00bc35d8b1f02be3ef2017cb1f0679009e007800b099e0fd42a54015802a009c13a830d02c6415a00ac027003e002c00a80191db203440178081036a0bd438283fc805f009c00a8ed90016006400883c7023a042c17a856311d2189401781a302ce03b2017c011078e18940d1821d1c01009e0058395001250140409400802b14b41b38011078e138c00f800b0e8200540a081470fd20c3413a802f00e602049928397048e041c31a8195013e0c8ca188c8501fa0e849408026805f04241d5810a802b002c3a0894923420c3458f86bb04ea00540b590bc802b1aec02840118a9a02a400587410a5a05f400a80c7025a0aac017803f009a011c00886cd04a2256c9a991c109b6037469484fc805f15340058015018e0aac3a080a90e46003441780090d7600bc28c853f06120bdc3148473163e06b410c90c4805f15340058723001a002400a80c7055620bc3a080a912b600bc00885110075014658f8f64805f1aec0058741025a1ce412884db01ba12047c64015815214b40be80510036003413d8015021602fc0088351005e20bc02a873906de44441979127057e1da494593c310fd01560178051001a006c00a810b017e0d4400480a90a320154032830d1d92)) (q (ReplayFast.packedGroup 5 0x1c005800107de19844ec400d800a000400689d2800f001400089d30006002c3af8007001b1c3c4eb400780022674004800107de001c3918547139a4cfc4e44007800e00140008784801700044d34009800214b4a0a40078002270a002c001000e001415d4007a3c6001600080070e1a000c39684850d3e1d7c1b780bd0a1e133468880050c52046c051828d1d55001e00180070e5a121400080bd0a32028c7574007a3c6000415d40058a32023400c85e90df6119c35992be80075054000c0030012002c0008019000a00bc1c885190daa003c01e803f0132008ca7440058002002c012810a8003000c004800b000a042c003802f0a1a039c89c8125006a1d94000913502a2036c0064005805e000c004800b000a039c89c824b05a20db401a810f23ce004407f912304422c0c3b2800102a2004c006c00d1f690046001800b000a039c01a82d12272479c087824b001200443a580150a5e1d940db84b2802b00240a880130d790046001800501ce0b4400580352272479c1258009099e05440098bcc800b0024005853104ee143436d86fb0d9e0bac2a38625001e0234936801c80070014084800900060a6c08580910052144c005801501660044268812a802b005401785450006034a00ac00502160024017801702120244001829b0052144c09580fa802300b40af811e800700bc125800500120b442868519010a00d40878011002a054435d8013000603c4a14812c802b042408580910016133c3b28c79017d000e002810b0012054435d801301e204b415480150082536433f8d65000500560a8801f1679004e0048259033209545704011821e00d404282d1000a042406b801b00264fb4195831d239e1464288850d001600140858009002200743b28015057a1aec010812d055253645e68d650006036a010c8f702310076229867f04c9006e01a81ae802300e40db4005801600141fd87430036002404c802b000e14449e2876101024c1428683f90e96114c00885b10582426400e8107024a136405b85fd1d8a409487187df1fc10076005801b000a002404c802b000e14449e283fb0e861d8422980110b6242643a583f9058216d4286808101fe031413685fd0c2a02dc21786471fc10046005800507f600ac00d918f0e06002404c8743000e14449e287610a1a007408381250a4e004200ec00b000a0fec015801b231e1c0c00480990e86001c28893c50ec2020428680ff017e19fc0499371002302dc008401b80560014004801b008624ea00dc02b001600141fd874300121d844f240058016001c010801b001601fc002915900120074013803b1275009e013801d8036) (q (ReplayFast.packedGroup 1 0xc34d89b8800700045718001000e269c1758001000625f43af89d713b20034a0289cd0012014c4e483e926a22662001c187000500260048728800f) (ReplayFast.packedGroup 0 0x40d58005000229cc2228a5a800300044e180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31416 : (runProg 6 (evenMask 217) (s31416,get4 s31416 0) p31416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R (R Z7507 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z991,(R (R Z5084 u78 78) u84 84),Z991,Z991⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5669 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2763,Z6759,Z2763,Z2763⟩⟩,⟨⟨Z180,Z4232,(R (R Z7667 u24 24) u88 88),Z180⟩,⟨(R u93 Z1293 93),(R Z5196 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u98 98),Z5807,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2942,Z6872,Z2942,Z2942⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4596,Z7832,(R (R Z400 u80 80) u88 88)⟩,⟨(R u12 Z1425 12),(R Z5335 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,(R Z7131 u98 98),Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4793 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u24 24),(R (R Z5503 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2526 49),(R (R Z6470 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3539,Z7279,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3984,Z7549,(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R Z5114 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5717 u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2782,Z6795,Z2782,Z2782⟩⟩,⟨⟨Z261,(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z7684 u24 24) u88 88),Z261⟩,⟨Z1345,Z5231,Z1345,Z1345⟩,⟨Z2219,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2219,Z2219⟩,⟨Z2999,(R (R Z6973 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),(R Z5385 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,(R (R Z7176 u24 24) u88 88),Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4851 u103 103),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5553,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6534 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u78 78),(R Z7596 u98 98),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R Z5147 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2037 40),(R (R Z5747 u60 60) u124 124),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2828,(R (R Z6824 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4410 u60 60) u124 124),Z7719,(R Z299 u78 78)⟩,⟨Z1380,(R Z5269 u103 103),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R (R Z5866 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,Z7017,Z3051,Z3051⟩⟩,⟨⟨Z551,(R (R Z4698 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1506 29),(R Z5414 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6272,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3328,Z7216,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4879 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z5578 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3690,(R Z7356 u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z7641 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1191,(R Z5173 u78 78),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2862 u24 24),(R Z6845 u98 98),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R Z348 u103 103),Z4528,(R Z7758 u98 98),(R Z348 u103 103)⟩,⟨Z1402,(R (R Z5300 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3199,Z7090,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4728 u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z7243,Z3456,Z3456⟩⟩,⟨⟨(R Z932 u84 84),(R Z5062 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u40 Z1829 40),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6722,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3793,Z7388,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R (R Z7511 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z998,(R Z5093 u78 78),Z998,Z998⟩,⟨(R u109 Z1905 109),(R (R Z5677 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z6767 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4243 u60 60) u124 124),(R (R Z7672 u24 24) u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨Z1316,(R (R Z5200 u84 84) u103 103),Z1316,Z1316⟩,⟨(R Z2188 u98 98),(R (R Z5811 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2965,Z6879,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4609 u60 60) u124 124),Z7850,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5349 u60 60) u84 84) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6106,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,Z7143,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4810 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1654 u88 88),Z5516,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z7288,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u103 103),(R (R (R Z7568 u24 24) u88 88) u98 98),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨(R u40 Z1978 40),(R Z5728 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2786,Z6801,Z2786,Z2786⟩⟩,⟨⟨Z271,Z4326,(R Z7691 u98 98),Z271⟩,⟨Z1349,(R (R Z5244 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2224,(R (R Z5844 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R (R Z6978 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4659,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),Z6224,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3298,Z7183,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z787 16),Z4859,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z6548 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3637,(R (R Z7334 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4152 u78 78),Z7614,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R Z5158 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2043 40),(R (R Z5751 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2836 u103 103),(R (R Z6828 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z310,(R (R Z4458 u60 60) u124 124),(R Z7735 u98 98),Z310⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨(R u12 Z2260 12),(R (R Z5870 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7054,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z557,Z4704,Z557,Z557⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6350,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3351,(R (R (R Z7228 u24 24) u88 88) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z883,(R (R Z4886 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1817 u103 103),(R (R Z5585 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u60 60),Z6656,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3710,Z7363,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4183 u78 78),(R (R (R Z7646 u24 24) u88 88) u98 98),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z5179 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,(R (R Z5786 u60 60) u124 124),Z2144,Z2144⟩,⟨Z2877,Z6850,Z2877,Z2877⟩⟩,⟨⟨(R Z352 u103 103),Z4538,Z7777,(R Z352 u103 103)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7101,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4755 u78 78),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R Z7251 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z941,(R Z5069 u78 78),Z941,Z941⟩,⟨Z1833,(R (R Z5640 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3800,Z7395,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7519,(R u65 Z23 65)⟩,⟨Z1005,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1005,Z1005⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨Z2774,Z6772,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u84 84),(R (R Z7676 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1327,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1327,Z1327⟩,⟨Z2199,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2199,Z2199⟩,⟨Z2990,Z6896,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4614,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),(R Z5358 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6136,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3267,Z7156,Z3267,Z3267⟩⟩,⟨⟨(R Z772 u80 80),Z4822,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5529 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,Z7307,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4126 u78 78) u84 84),(R (R Z7573 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1127,(R Z5136 u78 78),Z1127,Z1127⟩,⟨(R u40 Z1987 40),(R (R Z5735 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2797,Z6812,Z2797,Z2797⟩⟩,⟨⟨Z285,Z4352,(R Z7696 u98 98),Z285⟩,⟨Z1356,(R Z5250 u103 103),Z1356,Z1356⟩,⟨Z2237,(R (R Z5854 u60 60) u124 124),Z2237,Z2237⟩,⟨Z3043,(R Z6982 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4667,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6242,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3305,Z7187,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4865 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1786,(R Z5562 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2603 113),Z6574,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,(R (R Z7339 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4160 u78 78) u103 103),Z7632,(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R Z5163 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2052 40),Z5757,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2840,Z6833,Z2840,Z2840⟩⟩,⟨⟨Z328,Z4474,(R Z7740 u98 98),Z328⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2279,Z5966,Z2279,Z2279⟩,⟨Z3169,Z7063,Z3169,Z3169⟩⟩,⟨⟨(R Z561 u76 76),Z4714,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6362 u98 98),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3375,(R (R Z7233 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z906,Z4897,Z906,Z906⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨(R Z2653 u60 60),Z6680,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3733,Z7368,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R Z4192 u84 84),(R (R (R Z7650 u24 24) u88 88) u98 98),Z139⟩,⟨(R Z1199 u88 88),(R Z5186 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2157,Z2157⟩,⟨(R (R Z2891 u88 88) u104 104),Z6863,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z358 16),Z4550,Z7783,(R u16 Z358 16)⟩,⟨Z1412,(R Z5316 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6050,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3232,(R (R Z7112 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4763 u78 78),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z6450 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z7256 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z962,(R (R Z5075 u78 78) u84 84),Z962,Z962⟩,⟨(R u40 Z1837 40),Z5648,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2731,Z6747,Z2731,Z2731⟩,⟨Z3847,Z7494,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,Z7535,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R Z5110 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z5702 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2778,Z6776,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R Z4292 u84 84),(R (R Z7680 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1336,Z5218,Z1336,Z1336⟩,⟨Z2211,(R Z5827 u103 103),Z2211,Z2211⟩,⟨(R Z2994 u124 124),(R (R Z6947 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,Z4619,Z455,Z455⟩,⟨(R u93 Z1484 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6170,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3274,Z7168,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z4835 u60 60) u124 124),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5539 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6508,Z2575,Z2575⟩,⟨Z3613,Z7313,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u78 78),(R (R Z7577 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1139,(R Z5141 u78 78),Z1139,Z1139⟩,⟨(R u40 Z2032 40),Z5743,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2817,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z294 u78 78),Z4364,Z7714,(R Z294 u78 78)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨Z2241,(R (R Z5861 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z3047 u124 124),(R Z6994 u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4683 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6258,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3312 u124 124),Z7208,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R Z4873 u60 60) u124 124),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7343 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4172 u78 78),(R (R Z7637 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1174,(R (R Z5168 u78 78) u103 103),Z1174,Z1174⟩,⟨(R u45 Z2084 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2848 40),(R Z6839 u98 98),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z334,Z4516,(R Z7754 u98 98),Z334⟩,⟨Z1394,(R Z5291 u103 103),Z1394,Z1394⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5984 u24 24) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3182,(R Z7085 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4723 u60 60) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1553,Z5450,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6400,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R (R Z7237 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z927,(R (R Z4902 u60 60) u124 124),Z927,Z927⟩,⟨(R u40 Z1825 40),Z5621,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2675 u124 124),Z6708,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3756,Z7381,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4219,(R (R Z7655 u24 24) u88 88),(R u12 Z159 12)⟩,⟨(R u93 Z1281 93),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z5798,Z2166,Z2166⟩,⟨(R u113 Z2927 113),Z6868,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4580 u60 60) u124 124),Z7795,(R u40 Z366 40)⟩,⟨Z1418,(R Z5323 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7119,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4776 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5499,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z6458 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3528,Z7272,Z3528,Z3528⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5080 u78 78) u84 84) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1854,Z5658,Z1854,Z1854⟩,⟨Z2749,Z6753,Z2749,Z2749⟩,⟨Z3856,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R (R Z7508 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z992,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z992,Z992⟩,⟨(R Z1869 u104 104),Z5673,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,Z6760,Z2764,Z2764⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4236,(R (R Z7668 u24 24) u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R Z5197 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u98 98),(R (R Z5808 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2946,Z6873,Z2946,Z2946⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4604,Z7837,(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1427 12),(R Z5342 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z7136 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1639,Z5505,Z1639,Z1639⟩,⟨(R u49 Z2527 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7280,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u84 84),Z7555,(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R Z5116 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1974 u104 104),Z5720,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,Z6797,Z2783,Z2783⟩⟩,⟨⟨Z262,(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7687 u24 24) u88 88),Z262⟩,⟨Z1346,(R (R Z5232 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2220,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2220,Z2220⟩,⟨Z3018,(R (R Z6975 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4643 u103 103),Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),Z6192,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3292,Z7177,Z3292,Z3292⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4852,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1723,Z5554,Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6536 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3632,Z7328,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u78 78),Z7599,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R Z5152 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2038 40),Z5748,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2831,(R (R Z6825 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z300,(R (R Z4412 u60 60) u124 124),Z7723,Z300⟩,⟨Z1381,(R (R Z5274 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u12 Z2251 12),(R (R Z5867 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7022,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R Z4699 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1507 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z6278,Z2467,Z2467⟩,⟨Z3335,Z7220,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),Z5580,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6632,Z2626,Z2626⟩,⟨Z3691,(R Z7357 u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4179 u60 60) u78 78) u124 124),(R (R Z7642 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1192,(R Z5174 u78 78),Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z5781,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z6846 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R Z349 u103 103),Z4532,(R Z7759 u98 98),(R Z349 u103 103)⟩,⟨Z1403,(R (R Z5304 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6002,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7091,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4731,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1566 29),Z5469,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z7245,Z3458,Z3458⟩⟩,⟨⟨(R Z933 u84 84),(R Z5064 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u40 Z1830 40),(R Z5630 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,Z6726,Z2681,Z2681⟩,⟨Z3794,Z7389,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7515,(R u65 Z20 65)⟩,⟨Z999,(R Z5096 u78 78),Z999,Z999⟩,⟨(R u109 Z1906 109),(R Z5681 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6768,Z2771,Z2771⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4244 u60 60) u124 124),(R (R Z7673 u24 24) u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨Z1321,(R Z5202 u84 84),Z1321,Z1321⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z6880,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4610 u60 60) u124 124),Z7851,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5352 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z7152,Z3263,Z3263⟩⟩,⟨⟨Z750,Z4811,Z750,Z750⟩,⟨(R Z1655 u80 80),(R (R Z5518 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3574,Z7289,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4038 u60 60) u124 124),(R (R Z7569 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R Z5125 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1982 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2787,(R (R Z6806 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z273,Z4334,(R Z7692 u98 98),Z273⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨Z2225,(R (R Z5847 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3037,(R (R Z6979 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4662 u60 60) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z6229,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3299,Z7184,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4860 u103 103),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R Z6552 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,(R (R Z7336 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4155 u78 78),Z7620,(R u1 Z90 1)⟩,⟨Z1148,(R Z5160 u78 78),Z1148,Z1148⟩,⟨(R u40 Z2046 40),Z5752,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2837 u103 103),(R Z6829 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z320,(R (R Z4459 u60 60) u124 124),(R Z7736 u98 98),Z320⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨Z2269,Z5871,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7056 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,(R (R Z4710 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1527 93),(R Z5435 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2484 u80 80),(R (R Z6354 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3352,(R (R Z7229 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z894,Z4889,Z894,Z894⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R Z2650 u60 60),Z6660,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3716,Z7364,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4184 u78 78),(R (R (R Z7647 u24 24) u88 88) u98 98),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,(R (R Z5787 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2888 u88 88),Z6851,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z353,(R (R Z4542 u60 60) u124 124),Z7778,Z353⟩,⟨Z1409,Z5309,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7103,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4757 u78 78),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7252 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z958,(R (R (R Z5070 u60 60) u78 78) u124 124),Z958,Z958⟩,⟨Z1834,(R (R Z5644 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,Z7397,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7520,(R u65 Z24 65)⟩,⟨Z1009,(R Z5100 u78 78),Z1009,Z1009⟩,⟨(R u40 Z1936 40),(R (R Z5695 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2775,Z6773,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),(R Z4264 u84 84),(R (R Z7677 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1330,Z5210,Z1330,Z1330⟩,⟨Z2204,(R Z5823 u103 103),Z2204,Z2204⟩,⟨Z2991,(R Z6907 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),Z4615,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3268,Z7157,Z3268,Z3268⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4823 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1659,(R Z5534 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2553 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R (R Z7308 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4128 u78 78) u84 84),(R (R Z7574 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1128,(R Z5138 u78 78),Z1128,Z1128⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨Z2803,Z6813,Z2803,Z2803⟩⟩,⟨⟨Z286,Z4356,Z7699,Z286⟩,⟨Z1357,Z5254,Z1357,Z1357⟩,⟨Z2238,(R (R Z5857 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3044,Z6986,Z3044,Z3044⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z5403 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3306,(R (R Z7203 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z792 16),(R Z4868 u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1788,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2604 113),Z6576,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,(R (R Z7340 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u78 78),(R (R (R Z7633 u24 24) u88 88) u98 98),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R Z5164 u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 Z2053 40),(R (R Z5758 u60 60) u124 124),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2841,Z6834,Z2841,Z2841⟩⟩,⟨⟨Z329,(R (R Z4502 u60 60) u124 124),(R Z7748 u98 98),Z329⟩,⟨Z1391,(R Z5286 u103 103),Z1391,Z1391⟩,⟨(R (R Z2291 u76 76) u124 124),Z5974,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3171,Z7066,Z3171,Z3171⟩⟩,⟨⟨(R Z562 u76 76),Z4715,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6378,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,(R (R Z7234 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z907,(R (R Z4898 u60 60) u124 124),Z907,Z907⟩,⟨Z1822,(R (R Z5605 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2654 u60 60),Z6688,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3735,Z7369,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4198,(R (R (R Z7651 u24 24) u88 88) u98 98),Z141⟩,⟨Z1200,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1200,Z1200⟩,⟨Z2158,(R Z5795 u103 103),Z2158,Z2158⟩,⟨(R (R Z2892 u88 88) u104 104),Z6864,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z360 40),Z4556,Z7784,(R u40 Z360 40)⟩,⟨Z1413,(R Z5317 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3233,(R (R Z7113 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7259,Z3505,Z3505⟩⟩,⟨⟨Z979,(R (R Z5077 u78 78) u84 84),Z979,Z979⟩,⟨Z1838,(R (R Z5650 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2734,Z6748,Z2734,Z2734⟩,⟨Z3850,Z7495,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7536,(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z5111 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R (R Z5705 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2779,Z6777,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R Z4294 u84 84),(R (R Z7681 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1342,(R (R Z5219 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨(R Z2995 u124 124),(R (R Z6959 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z459,(R Z4623 u103 103),Z459,Z459⟩,⟨(R u93 Z1485 93),(R Z5373 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6180,Z2382,Z2382⟩,⟨Z3278,Z7169,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z779 16),Z4844,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5541,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7314,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4138 u78 78),Z7581,(R u65 Z62 65)⟩,⟨Z1140,(R Z5143 u78 78),Z1140,Z1140⟩,⟨(R u40 Z2033 40),(R (R Z5744 u60 60) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2818,(R (R Z6820 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z295 u78 78),Z4378,Z7715,(R Z295 u78 78)⟩,⟨Z1368,(R Z5260 u103 103),Z1368,Z1368⟩,⟨Z2242,(R (R Z5863 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z3048 u124 124),(R Z6995 u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4684 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5411 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6266,Z2435,Z2435⟩,⟨(R Z3313 u124 124),Z7211,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4874,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1800,(R (R Z5574 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6594,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3682,Z7349,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4174 u78 78),(R (R Z7638 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1186,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z5774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2852 40),(R Z6841 u98 98),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z340,Z4519,(R Z7755 u98 98),Z340⟩,⟨Z1395,Z5294,Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z5990 u98 98),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4724 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7238 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z929,(R (R Z5057 u78 78) u84 84),Z929,Z929⟩,⟨Z1826,(R (R Z5622 u60 60) u124 124),Z1826,Z1826⟩,⟨(R (R Z2676 u84 84) u124 124),Z6712,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3763,Z7384,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4222 u103 103),(R (R Z7656 u24 24) u88 88),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R (R Z5799 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4590 u103 103),Z7796,(R u40 (R u16 Z368 16) 40)⟩,⟨(R u12 Z1419 12),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6074,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,Z7124,Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4779,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7273,Z3531,Z3531⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5081 u78 78) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,(R (R Z5660 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2750,(R Z6754 u98 98),Z2750,Z2750⟩,⟨Z3857,(R (R Z7503 u24 24) u88 88),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R (R Z7509 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z993,(R (R Z5086 u78 78) u84 84),Z993,Z993⟩,⟨(R (R Z1870 u98 98) u104 104),Z5674,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2768,Z6761,Z2768,Z2768⟩⟩,⟨⟨(R Z189 u76 76),Z4240,(R (R Z7669 u24 24) u88 88),(R Z189 u76 76)⟩,⟨Z1304,(R Z5198 u84 84),Z1304,Z1304⟩,⟨(R Z2186 u98 98),Z5809,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2952,Z6874,Z2952,Z2952⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4606,Z7838,(R (R Z402 u88 88) u104 104)⟩,⟨(R u12 Z1430 12),(R Z5345 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2335 45),Z6090,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,Z7138,Z3259,Z3259⟩⟩,⟨⟨Z696,Z4804,Z696,Z696⟩,⟨Z1645,(R (R Z5506 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3542,Z7282,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,Z7557,(R u65 Z34 65)⟩,⟨Z1091,(R Z5118 u78 78),Z1091,Z1091⟩,⟨(R Z1975 u98 98),(R (R Z5722 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2784,Z6799,Z2784,Z2784⟩⟩,⟨⟨Z263,(R Z4306 u84 84),(R Z7688 u98 98),Z263⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨Z2222,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2222,Z2222⟩,⟨(R Z3020 u60 60),(R (R Z6976 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z495,Z4651,Z495,Z495⟩,⟨(R u93 Z1490 93),(R Z5388 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6200,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3293,Z7179,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4854,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1733,Z5555,Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R Z6542 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3633,(R (R Z7332 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4148 u78 78),Z7601,(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2040 40),Z5749,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2834 u103 103),(R (R Z6826 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z308,Z4450,Z7730,Z308⟩,⟨Z1382,Z5275,Z1382,Z1382⟩,⟨(R u12 Z2255 12),Z5868,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7027,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z555,(R (R Z4700 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,Z6286,Z2473,Z2473⟩,⟨Z3337,Z7223,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4881 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5581 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6636,Z2628,Z2628⟩,⟨Z3707,(R Z7359 u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R (R (R Z7643 u24 24) u88 88) u98 98),(R u65 Z125 65)⟩,⟨Z1193,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1193,Z1193⟩,⟨Z2133,Z5782,Z2133,Z2133⟩,⟨Z2868,(R Z6847 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z350 u103 103),Z4534,(R Z7762 u98 98),(R Z350 u103 103)⟩,⟨Z1406,Z5305,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6004,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7093,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z574 12),(R Z4751 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7246,Z3460,Z3460⟩⟩,⟨⟨Z934,(R (R Z5065 u78 78) u103 103),Z934,Z934⟩,⟨(R u40 Z1831 40),Z5633,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3795,Z7391,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7516,(R u65 Z21 65)⟩,⟨Z1003,(R Z5097 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1917 109),(R Z5682 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,(R Z6769 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4246,(R (R Z7674 u24 24) u88 88),(R (R Z193 u76 76) u84 84)⟩,⟨Z1322,(R Z5203 u84 84),Z1322,Z1322⟩,⟨Z2197,(R (R Z5814 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2979,Z6882,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4611 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5353 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2339 45),(R (R Z6124 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3264,Z7153,Z3264,Z3264⟩⟩,⟨⟨Z767,(R Z4818 u103 103),Z767,Z767⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5524 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7290,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4040 u60 60) u124 124),(R (R Z7571 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R Z5133 u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1983 40),(R Z5731 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2795,Z6807,Z2795,Z2795⟩⟩,⟨⟨Z276,Z4336,(R Z7694 u98 98),Z276⟩,⟨Z1354,Z5246,Z1354,Z1354⟩,⟨Z2235,(R (R Z5850 u60 60) u124 124),Z2235,Z2235⟩,⟨Z3038,(R (R Z6980 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4663 u60 60) u124 124),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6231,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3300,Z7185,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4862,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1765,(R Z5560 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z6564 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,(R (R Z7337 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),Z7621,(R u1 Z91 1)⟩,⟨Z1167,(R Z5161 u78 78),Z1167,Z1167⟩,⟨(R u40 Z2049 40),(R Z5753 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2838 u103 103),Z6830,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z322,(R (R Z4460 u60 60) u124 124),(R Z7738 u98 98),Z322⟩,⟨Z1388,Z5281,Z1388,Z1388⟩,⟨Z2270,(R (R Z5872 u60 60) u124 124),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7059,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4711 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6356 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3357,(R (R Z7231 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z896,(R (R Z4891 u60 60) u124 124),Z896,Z896⟩,⟨(R u40 Z1819 40),(R (R Z5595 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3718,Z7365,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4188 u78 78),(R (R (R Z7648 u24 24) u88 88) u98 98),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R Z5181 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z5788,Z2151,Z2151⟩,⟨(R (R Z2889 u88 88) u104 104),Z6854,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4543 u60 60) u124 124),Z7781,(R u16 Z355 16)⟩,⟨Z1410,(R (R Z5310 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6038,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R Z7107 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z579 12),(R Z4758 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1581 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7254 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z959,(R Z5071 u78 78),Z959,Z959⟩,⟨(R u40 Z1835 40),Z5646,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2720 113),Z6743,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3829,(R (R Z7489 u24 24) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7532,(R u65 Z25 65)⟩,⟨(R Z1014 u24 24),(R Z5106 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z5699 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2776,Z6774,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4284 u84 84) u103 103),(R (R Z7678 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1333,Z5213,Z1333,Z1333⟩,⟨Z2209,(R Z5824 u103 103),Z2209,Z2209⟩,⟨Z2992,Z6916,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4616,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z5364 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6154,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z7159,Z3272,Z3272⟩⟩,⟨⟨(R Z774 u80 80),Z4825,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5537,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6490 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3594,Z7309,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u78 78),(R (R Z7575 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1131,(R Z5139 u78 78),Z1131,Z1131⟩,⟨Z2003,(R (R Z5740 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2807,Z6814,Z2807,Z2807⟩⟩,⟨⟨Z289,(R (R Z4358 u60 60) u124 124),Z7701,Z289⟩,⟨Z1358,(R (R Z5255 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨Z3045,Z6987,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z518 12),Z4671,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3310,Z7204,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z793 16),Z4869,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1789,(R Z5564 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6578,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R (R Z7341 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4168 u78 78),(R (R Z7634 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),(R (R Z5166 u78 78) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2055 40),(R Z5762 u103 103),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2843 40),Z6835,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z331,(R (R Z4503 u60 60) u124 124),(R Z7749 u98 98),Z331⟩,⟨Z1392,(R Z5288 u103 103),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u124 124),Z5978,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3180,Z7082,Z3180,Z3180⟩⟩,⟨⟨(R Z563 u76 76),Z4716,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z5442,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z6388,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,(R (R Z7235 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z908,Z4899,Z908,Z908⟩,⟨(R u40 Z1823 40),(R (R Z5614 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2660,Z6700,Z2660,Z2660⟩,⟨Z3737,Z7377,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4210,(R (R Z7653 u24 24) u88 88),(R u12 Z149 12)⟩,⟨Z1254,(R Z5188 u78 78),Z1254,Z1254⟩,⟨Z2159,Z5796,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6865,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z4559 u103 103),Z7785,(R u40 (R u16 Z362 16) 40)⟩,⟨Z1415,(R Z5318 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3234,(R (R Z7114 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4768 u84 84),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1591 93),Z5495,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7262,Z3506,Z3506⟩⟩,⟨⟨Z980,(R (R Z5078 u78 78) u84 84),Z980,Z980⟩,⟨Z1852,(R (R Z5651 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2743,Z6750,Z2743,Z2743⟩,⟨Z3852,Z7496,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,Z7538,(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5712,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2780,Z6793,Z2780,Z2780⟩⟩,⟨⟨Z244,(R Z4296 u84 84),(R (R Z7682 u24 24) u88 88),Z244⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨Z2213,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2213,Z2213⟩,⟨(R Z2996 u124 124),(R (R Z6971 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6184,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3279,Z7172,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4846 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,Z7316,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4140 u78 78),Z7582,(R u65 Z63 65)⟩,⟨Z1141,(R Z5144 u78 78),Z1141,Z1141⟩,⟨(R u40 Z2035 40),Z5745,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2820,(R (R Z6822 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z297 u78 78),Z4386,Z7716,(R Z297 u78 78)⟩,⟨Z1369,Z5264,Z1369,Z1369⟩,⟨Z2244,Z5864,Z2244,Z2244⟩,⟨(R Z3049 u124 124),(R Z6999 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z538,Z4687,Z538,Z538⟩,⟨(R u29 Z1504 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u40 Z2452 40),Z6268,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3314,Z7212,Z3314,Z3314⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4877 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1801,Z5576,Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3684,Z7351,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4175 u78 78),(R (R Z7639 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1187,(R (R Z5170 u78 78) u103 103),Z1187,Z1187⟩,⟨(R u109 Z2115 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2854 40),(R Z6842 u98 98),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z343,(R Z4522 u103 103),(R Z7756 u98 98),Z343⟩,⟨Z1396,(R (R Z5295 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R Z5992 u98 98),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,Z7088,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4726 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z7241,Z3454,Z3454⟩⟩,⟨⟨(R Z930 u84 84),(R Z5058 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,Z5623,Z1827,Z1827⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6719 u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3767,Z7385,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z164,(R Z4224 u103 103),(R (R Z7658 u24 24) u88 88),Z164⟩,⟨(R u93 Z1287 93),(R Z5192 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,Z5801,Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z6870,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z4591 u103 103),Z7821,(R u40 (R u16 Z371 16) 40)⟩,⟨(R u12 Z1421 12),(R Z5325 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2328 109),Z6076,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3245,Z7127,Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4781 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z5501,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R (R Z6466 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,Z7275,Z3536,Z3536⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5082 u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5664 u103 103),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2754,Z6755,Z2754,Z2754⟩,⟨Z3861,(R (R Z7505 u24 24) u88 88),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R (R Z7510 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z997,(R Z5090 u78 78),Z997,Z997⟩,⟨(R u45 Z1873 45),Z5675,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,Z6762,Z2769,Z2769⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4242 u60 60) u124 124),(R (R Z7671 u24 24) u88 88),(R Z190 u84 84)⟩,⟨Z1307,(R Z5199 u84 84),Z1307,Z1307⟩,⟨(R Z2187 u98 98),Z5810,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2963,Z6877,Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4608,Z7847,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R Z5347 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6094,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,Z7139,Z3260,Z3260⟩⟩,⟨⟨Z724,Z4809,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5507 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,Z7286,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z4016,(R (R Z7567 u24 24) u88 88),Z35⟩,⟨Z1095,(R Z5122 u78 78),Z1095,Z1095⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5727 u103 103),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2785,Z6800,Z2785,Z2785⟩⟩,⟨⟨Z267,(R Z4308 u84 84),(R Z7690 u98 98),Z267⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨Z2223,(R (R Z5840 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3021 u60 60),(R (R Z6977 u24 24) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z505,Z4656,Z505,Z505⟩,⟨(R u93 Z1491 93),(R Z5389 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6222,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3294,Z7181,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4856 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1734,(R (R Z5556 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2588 49),(R Z6546 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,(R (R (R Z7333 u24 24) u88 88) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,(R Z4151 u78 78),Z7612,Z88⟩,⟨Z1146,(R (R Z5157 u78 78) u103 103),Z1146,Z1146⟩,⟨(R u40 Z2042 40),(R (R Z5750 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2835,(R (R Z6827 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨Z309,Z4454,(R Z7734 u98 98),Z309⟩,⟨Z1383,(R Z5277 u103 103),Z1383,Z1383⟩,⟨(R u12 Z2257 12),(R (R Z5869 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7030,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,Z4702,Z556,Z556⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u104 104),Z6292,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3339,(R (R Z7227 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4882 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R (R Z5584 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2647,Z6652,Z2647,Z2647⟩,⟨Z3708,(R Z7360 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4182 u78 78),(R (R (R Z7645 u24 24) u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z1194,(R Z5178 u78 78),Z1194,Z1194⟩,⟨Z2136,(R (R Z5783 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2871,Z6849,Z2871,Z2871⟩⟩,⟨⟨(R Z351 u103 103),Z4536,Z7776,(R Z351 u103 103)⟩,⟨Z1407,(R (R Z5307 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R (R Z7095 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z4752 u78 78) u84 84),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1568 29),Z5476,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7248 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z936,(R Z5068 u78 78),Z936,Z936⟩,⟨Z1832,(R (R Z5635 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3799,Z7393,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7517,(R u65 Z22 65)⟩,⟨Z1004,(R Z5098 u78 78),Z1004,Z1004⟩,⟨(R Z1920 u103 103),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,Z6770,Z2773,Z2773⟩⟩,⟨⟨Z194,Z4247,(R (R Z7675 u24 24) u88 88),Z194⟩,⟨Z1323,(R Z5204 u84 84),Z1323,Z1323⟩,⟨Z2198,(R (R Z5815 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2982,(R (R Z6889 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4612 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5357 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z6134,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3266,Z7154,Z3266,Z3266⟩⟩,⟨⟨(R Z771 u80 80),Z4821,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5527,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3579,Z7292,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u78 78),(R (R Z7572 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z1984 40),Z5733,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2796,Z6811,Z2796,Z2796⟩⟩,⟨⟨Z277,Z4344,(R Z7695 u98 98),Z277⟩,⟨Z1355,Z5249,Z1355,Z1355⟩,⟨Z2236,(R (R Z5851 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3042,(R (R Z6981 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4664 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5396 u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6232,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3304,Z7186,Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4863,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1770,(R Z5561 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R Z6568 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,(R (R Z7338 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4159 u78 78) u103 103),Z7631,(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2051 40),Z5754,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R Z2839 u103 103),Z6832,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z325,Z4462,(R Z7739 u98 98),Z325⟩,⟨Z1389,(R (R Z5282 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2273,Z5962,Z2273,Z2273⟩,⟨Z3158,Z7061,Z3158,Z3158⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4712 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5439,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6360,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3359,(R (R Z7232 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z905,(R (R Z4895 u60 60) u124 124),Z905,Z905⟩,⟨Z1820,Z5601,Z1820,Z1820⟩,⟨(R Z2652 u60 60),Z6666,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3722,Z7366,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4190 u84 84),(R (R (R Z7649 u24 24) u88 88) u98 98),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,(R Z5792 u103 103),Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u104 104),Z6855,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4544 u60 60) u124 124),Z7782,(R u40 Z357 40)⟩,⟨Z1411,(R (R Z5311 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6046,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,(R (R Z7109 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u12 Z580 12),(R Z4761 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1582 93),Z5490,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6448,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R Z7255 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z960,(R (R Z5073 u78 78) u84 84),Z960,Z960⟩,⟨(R u40 Z1836 40),(R (R Z5647 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2726 113),Z6746,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3830,Z7490,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,Z7534,(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5107 u78 78) u103 103),Z1042,Z1042⟩,⟨(R u40 Z1940 40),Z5701,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2777,Z6775,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R Z4288 u84 84),(R (R Z7679 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨Z2210,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2210,Z2210⟩,⟨(R Z2993 u124 124),(R (R Z6920 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4618,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R Z5368 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z6156,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3273,Z7160,Z3273,Z3273⟩⟩,⟨⟨Z776,Z4831,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5538,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6492 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,Z7311,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u78 78),(R (R Z7576 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1138,(R (R Z5140 u78 78) u103 103),Z1138,Z1138⟩,⟨(R u40 Z2031 40),Z5742,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2815,(R (R Z6818 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z292,(R (R Z4360 u60 60) u124 124),Z7712,Z292⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨Z2240,(R (R Z5860 u60 60) u124 124),Z2240,Z2240⟩,⟨(R Z3046 u124 124),Z6990,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4682 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1500,(R Z5408 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3311 u124 124),Z7206,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4872,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1791,(R (R Z5569 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R (R Z7342 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4170 u78 78),(R (R Z7636 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),(R (R Z5167 u78 78) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2056 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2846 40),Z6837,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z332,(R (R Z4504 u60 60) u124 124),(R Z7753 u98 98),Z332⟩,⟨Z1393,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5982 u24 24) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3181,(R (R Z7083 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨Z564,(R (R Z4722 u60 60) u124 124),Z564,Z564⟩,⟨(R Z1552 u78 78),Z5449,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3434,(R (R Z7236 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z926,(R (R Z4901 u60 60) u124 124),Z926,Z926⟩,⟨(R u40 Z1824 40),Z5618,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2666,Z6706,Z2666,Z2666⟩,⟨Z3739,Z7379,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4212,(R (R Z7654 u24 24) u88 88),(R u12 Z158 12)⟩,⟨(R u29 Z1255 29),(R Z5189 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z5797,Z2165,Z2165⟩,⟨(R u113 Z2921 113),Z6867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4579 u60 60) u124 124),Z7786,(R u16 Z364 16)⟩,⟨(R u12 Z1416 12),(R Z5322 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),(R Z6062 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3235,(R (R Z7117 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u12 Z589 12),Z4773,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1592 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3510,Z7264,Z3510,Z3510⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5079 u78 78) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1853,Z5652,Z1853,Z1853⟩,⟨Z2748,(R (R Z6752 u24 24) u88 88),Z2748,Z2748⟩,⟨Z3854,(R (R Z7501 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3980 u78 78),Z7546,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5113 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5714 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2781,(R (R Z6794 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z247,(R Z4298 u84 84),(R (R Z7683 u24 24) u88 88),Z247⟩,⟨Z1344,(R Z5227 u103 103),Z1344,Z1344⟩,⟨Z2217,(R Z5831 u103 103),Z2217,Z2217⟩,⟨(R Z2998 u124 124),(R (R (R Z6972 u24 24) u88 88) u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1487 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3280,Z7174,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z781 16),Z4849,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6532,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3619,(R (R Z7320 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4144 u78 78),Z7583,(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5145 u60 60) u78 78) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2036 40),Z5746,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2822,(R (R Z6823 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z298 u78 78),(R Z4390 u103 103),Z7718,(R Z298 u78 78)⟩,⟨Z1375,(R (R Z5265 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z5865,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3050 u124 124),(R Z7000 u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z550,Z4692,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z5413 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6270,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨(R Z3316 u124 124),(R (R Z7215 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4878 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,Z5577,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6600,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3689,(R Z7353 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4176 u78 78),(R (R Z7640 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z5171 u78 78) u103 103),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z5779,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2857 40),(R Z6843 u98 98),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z347,(R Z4524 u103 103),(R Z7757 u98 98),Z347⟩,⟨Z1400,Z5299,Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z5994,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3198,Z7089,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4727 u60 60) u124 124),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6412 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z7242,Z3455,Z3455⟩⟩,⟨⟨(R Z931 u84 84),(R Z5060 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,(R Z5627 u103 103),Z1828,Z1828⟩,⟨(R (R Z2679 u84 84) u124 124),Z6720,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3773,Z7386,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z174,Z4228,(R (R Z7659 u24 24) u88 88),Z174⟩,⟨(R u93 Z1292 93),(R Z5194 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R (R Z5804 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z6871,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z380,Z4595,Z7828,Z380⟩,⟨Z1424,(R (R Z5332 u84 84) u103 103),Z1424,Z1424⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3254,(R Z7128 u98 98),Z3254,Z3254⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4788 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3538,Z7278,Z3538,Z3538⟩⟩,⟨⟨Z988,(R (R Z5083 u78 78) u84 84),Z988,Z988⟩,⟨(R (R Z1866 u98 98) u104 104),Z5667,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2762,Z6757,Z2762,Z2762⟩,⟨Z3866,(R (R Z7506 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31416 ok31416)
