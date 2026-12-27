import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998270368809024) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 140754333843470) (lf 1417261) (lf 1417261)) (node (lf 2056403) (lf 1153052359779008582) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 1188989884648439812) (lf 774711505488019486) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653868811560468630) (lf 140748629696550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443613413) (lf 3375457)) (node (node (lf 114908697059465) (lf 7896026214343152943150) (lf 114908697059465) (lf 114908697059465)) (node (lf 1728707) (lf 15838961772) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 13087522846)) (node (node (lf 1286289) (lf 698139315229851656) (lf 1286289) (lf 1286289)) (node (lf 112713566560397) (lf 7305649324896429572116) (lf 112713566560397) (lf 112713566560397)) (lf 140204310421719) (lf 1117004870861127756))) (node (node (node (lf 7158066364012550996100) (lf 1144030863249358932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 137998776074262) (lf 7449468967) (lf 7449468967)) (lf 17114587351) (lf 3359007)) (node (node (lf 7379454313395251101828) (lf 810743601713020974) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564827) (lf 138005219033144) (lf 1564827) (lf 1564827)) (lf 6912794663) (lf 3244399)) (node (node (lf 12147925139) (lf 116560312827956) (lf 12147925139) (lf 12147925139)) (node (lf 8412670172895966150788) (lf 1071986464089030764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139654017630382) (lf 900827139401121836)) (node (node (lf 10773132750418740527108) (lf 1071941932593037320) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712209) (lf 1153012775078117412) (lf 1712209) (lf 1712209)) (lf 1693419988264583224) (lf 918821195066474526))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 882795697320525860) (lf 12282405043) (lf 12282405043)) (lf 106994141370981130044981282) (lf 3326247)) (node (node (lf 112709673787525) (lf 13423149128) (lf 112709673787525) (lf 112709673787525)) (node (lf 16980123837) (lf 1130537660042870852) (lf 16980123837) (lf 16980123837)) (lf 1621353597059760200) (lf 3539327)) (node (node (lf 30238650327047) (lf 116561118134336) (lf 30238650327047) (lf 30238650327047)) (node (lf 40136939708425) (lf 1153012773199069192) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576181) (lf 11677319203)) (node (node (lf 1368103) (lf 936833944040112140) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 17181212708) (lf 14295916691) (lf 14295916691)) (lf 9445872513900345131196) (lf 819749699845537836))) (node (node (node (lf 4765048839) (lf 9371810766343270563868) (lf 4765048839) (lf 4765048839)) (node (lf 1098977826827436180) (lf 891803996086911014) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8929278100447367282850) (lf 3506497)) (node (node (lf 9961448981879698046982) (lf 7822239236948668891180) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8523341871) (lf 1107994370387132486) (lf 8523341871) (lf 8523341871)) (lf 1117020815994978472) (lf 1179715)) (node (node (lf 1302683) (lf 15033172046) (lf 1302683) (lf 1302683)) (node (lf 128107132035209) (lf 107761535320076) (lf 128107132035209) (lf 128107132035209)) (lf 69827109511223) (lf 12886237248)) (node (node (lf 92919941079177) (lf 747682759824424974) (lf 92919941079177) (lf 92919941079177)) (node (lf 65426780905495) (lf 15972810808) (lf 65426780905495) (lf 65426780905495)) (lf 141304359002337) (lf 98965710815284)))) (node (node (node (node (lf 1106053) (lf 13422952520) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 85222083723284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1126021966727823514) (lf 134154378182736) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3547567)) (node (node (lf 11342520455) (lf 8264925058224903012382) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023605) (lf 108862053597240) (lf 66524816023605) (lf 66524816023605)) (lf 16443547813) (lf 3162467)) (node (node (lf 14026940557) (lf 9371765740242601426990) (lf 14026940557) (lf 14026940557)) (node (lf 97926090784102505085681668) (lf 16375832692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1135037413930401964) (lf 95668787241006)) (node (node (lf 1843345) (lf 85221278416904) (lf 1843345) (lf 1843345)) (node (lf 130306155323533) (lf 17181081620) (lf 130306155323533) (lf 130306155323533)) (lf 140204310192311) (lf 14362894422))) (node (node (node (lf 2483101701) (lf 16912613500) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 936833944711200790) (lf 131403384938639) (lf 131403384938639)) (lf 23623114832) (lf 3490079)) (node (node (lf 11476770955) (lf 95668786544686) (lf 11476770955) (lf 11476770955)) (node (lf 2056371) (lf 1130512371275055172) (lf 2056371) (lf 2056371)) (lf 15638257831) (lf 3277173)) (node (node (lf 10537312389) (lf 900819986267308086) (lf 10537312389) (lf 10537312389)) (node (lf 98531217785703672605851654) (lf 140753327317100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880275) (lf 107213927071788)) (node (node (lf 99517413531813) (lf 140754333794312) (lf 99517413531813) (lf 99517413531813)) (node (lf 53331750395977) (lf 1153029267752779812) (lf 53331750395977) (lf 53331750395977)) (lf 141303956300009) (lf 1144001176435408926))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 16845668388) (lf 16308953267) (lf 16308953267)) (lf 1876163) (lf 3309873)) (node (node (lf 112710479093893) (lf 14228455508) (lf 112710479093893) (lf 112710479093893)) (node (lf 12684992669) (lf 936857584546742342) (lf 12684992669) (lf 12684992669)) (lf 136904835915977) (lf 107213927612460)) (node (node (lf 12282159251) (lf 112163608428616) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 108860778528776) (lf 57729796874309) (lf 57729796874309)) (lf 136905641205941) (lf 1144021519413788718)) (node (node (lf 10847144912192639614982) (lf 1130531059214909452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 108862791794726) (lf 1744981) (lf 1744981)) (lf 2089087) (lf 954857688666898476))) (node (node (node (lf 13355786375) (lf 112160655638556) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 11141341222) (lf 65424767508519) (lf 65424767508519)) (lf 7047258181) (lf 3293509)) (node (node (lf 96217938911371) (lf 109962706092076) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819226783) (lf 13959913552) (lf 12819226783) (lf 12819226783)) (lf 16040943819) (lf 878297595318222876)) (node (node (lf 103914386137229) (lf 136353669906516) (lf 103914386137229) (lf 103914386137229)) (node (lf 1044945627757707400) (lf 1153051256375050252) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826975031351) (lf 109956397858851)) (node (node (lf 92919873962120) (lf 891797947900542990) (lf 92919873962120) (lf 92919873962120)) (node (lf 135804116066455) (lf 114362363281476) (lf 135804116066455) (lf 135804116066455)) (lf 141304224751841) (lf 864791193677463606)))) (node (node (node (node (lf 1138823) (lf 1117004867438575692) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 10403086356) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794653) (lf 130857453863016) (lf 794653) (lf 794653)) (lf 3260681)) (node (node (lf 110510650499205) (lf 783720904437121068) (lf 110510650499205) (lf 110510650499205)) (node (lf 1414164371881738282) (lf 1269816) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7986815079) (lf 3211625)) (node (node (lf 12013707411) (lf 11677581358) (lf 12013707411) (lf 12013707411)) (node (lf 117111747322053) (lf 2097307) (lf 117111747322053) (lf 117111747322053)) (lf 69826438094895) (lf 109964250382408)) (node (node (lf 319523) (lf 891797947497889800) (lf 319523) (lf 319523)) (node (lf 1062963875027697804) (lf 90170020102166) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9150697582724241866934) (lf 15033983072))) (node (node (node (lf 4630618117) (lf 774711505353801756) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1130531059885998102) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 17248821457) (lf 3260709)) (node (node (lf 42334217805837) (lf 918833291304992820) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150015983770) (lf 16845930564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577781959) (lf 3449251)) (node (node (lf 14295670933) (lf 9371864823832450269238) (lf 14295670933) (lf 14295670933)) (node (lf 1035945575462789314) (lf 1130538762373087342) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727329169461) (lf 900815587817930787)) (node (node (lf 125906229469349) (lf 738675560435449868) (lf 125906229469349) (lf 125906229469349)) (node (lf 123709085556881) (lf 9076689887159191650340) (lf 123709085556881) (lf 123709085556881)) (lf 140754200461544) (lf 100066833596470))) (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 1098968479434702884) (lf 64325255864357) (lf 64325255864357)) (lf 1892547) (lf 3211577)) (node (node (lf 7526974222789667537028) (lf 16912810108) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362592311) (lf 1044943975603830854) (lf 4362592311) (lf 4362592311)) (lf 136904835899561) (lf 109962102702152)) (node (node (lf 14429642887) (lf 9150548940839411433544) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614661) (lf 17180983304) (lf 114912455614661) (lf 114912455614661)) (lf 139104664330421) (lf 900827140072210486)) (node (node (lf 127005875314855) (lf 1098963530625744908) (lf 127005875314855) (lf 127005875314855)) (node (lf 117112149942421) (lf 134151559610406) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388959) (lf 819750799357165614))) (node (node (node (lf 11208417415) (lf 9298113862040845713436) (lf 11208417415) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 1062940781927301158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315693605) (lf 3293511)) (node (node (lf 783705509597364358) (lf 9298077842039919706156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1441187619047702584) (lf 1071971070926241872) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13429788191944845590572) (lf 10469531676)) (node (node (lf 157234323775502) (lf 136354475212896) (lf 157234323775502) (lf 157234323775502)) (node (lf 13758980235) (lf 8781388847497343172622) (lf 13758980235) (lf 13758980235)) (lf 136905775538391) (lf 963880284506996808)) (node (node (lf 127554691563656) (lf 10403037198) (lf 127554691563656) (lf 127554691563656)) (node (lf 1108003719927611542) (lf 135253084520516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1157564759124410560) (lf 954863186225037366)))) (node (node (node (node (lf 1335435) (lf 136349106503758) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 1107970730417373204) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 630813) (lf 135255903092846) (lf 630813) (lf 630813)) (lf 3244301)) (node (node (lf 11342585993) (lf 94569274916908) (lf 11342585993) (lf 11342585993)) (node (lf 1548443) (lf 138004547862584) (lf 1548443) (lf 1548443)) (lf 7449927751) (lf 3195245)) (node (node (lf 29139004465171) (lf 123156980039726) (lf 29139004465171) (lf 29139004465171)) (node (lf 117111747289221) (lf 1071984265065775208) (lf 117111747289221) (lf 117111747289221)) (lf 139654017663206) (lf 1376419)) (node (node (lf 1466531) (lf 16845438984) (lf 1466531) (lf 1466531)) (node (lf 44535523106831) (lf 114359276273686) (lf 44535523106831) (lf 44535523106831)) (lf 66528440393833) (lf 17047249022))) (node (node (node (lf 9463472261) (lf 6715389547731715719196) (lf 9463472261) (lf 9463472261)) (node (lf 167130062766124) (lf 1130538756467507222) (lf 167130062766124) (lf 167130062766124)) (lf 942181) (lf 3211559)) (node (node (lf 95117487743115) (lf 12215189558) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389140541) (lf 1130533261996294212) (lf 8389140541) (lf 8389140541)) (lf 1908841) (lf 3359103)) (node (node (lf 7822230220957683957892) (lf 138550679928886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1035945575395639430) (lf 140753864188020) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 112434676557187076642734132) (lf 918829992434565166)) (node (node (lf 8412526040113757855906) (lf 137998104985612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 123159329702032) (lf 129753378816036) (lf 123159329702032) (lf 123159329702032)) (lf 2056427) (lf 116559508013140))) (node (node (node (lf 1543626759) (lf 7896071240443822080028) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 91269867438118) (lf 134702322458773) (lf 134702322458773)) (lf 1925283) (lf 3350935)) (node (node (lf 7527046286980976582788) (lf 783720898397323308) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4228309039) (lf 1071965573368102982) (lf 4228309039) (lf 4228309039)) (lf 1117020816129425576) (lf 10939924558)) (node (node (lf 1237129) (lf 123158993305676) (lf 1237129) (lf 1237129)) (node (lf 114912455614601) (lf 90169349013516) (lf 114912455614601) (lf 114912455614601)) (lf 9150688575524852891828) (lf 13087719478)) (node (node (lf 8486322024707362447522) (lf 140754333827084) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134154714497172) (lf 13153894456) (lf 134154714497172) (lf 134154714497172)) (lf 9445881521099733975230) (lf 963865987433283630))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161190) (lf 1098969578946330662) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906709733) (lf 3211601)) (node (node (lf 79724190736521) (lf 123156845821996) (lf 79724190736521) (lf 79724190736521)) (node (lf 581699) (lf 1107999867945271376) (lf 581699) (lf 581699)) (lf 130307900154029) (lf 878296495940796446)) (node (node (lf 8191210140077751713934) (lf 698134917183275016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 108861181181966) (lf 44535388872717) (lf 44535388872717)) (lf 140204444672183) (lf 112161125417036)) (node (node (lf 11611234443) (lf 1071941932995690510) (lf 11611234443) (lf 11611234443)) (node (lf 1827019) (lf 127556637229126) (lf 1827019) (lf 1827019)) (lf 3162371) (lf 918839886764146752))))) (node (node (node (node (node (lf 90117) (lf 1135012668878323776) (lf 90117) (lf 90117)) (node (lf 3020201997) (lf 698140415546802196) (lf 3020201997) (lf 3020201997)) (node (lf 1728667) (lf 1153055658313941062) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 145140366778374) (lf 11275583518) (lf 145140366778374) (lf 145140366778374)) (node (lf 35737953558581) (lf 140754334040102) (lf 35737953558581) (lf 35737953558581)) (lf 15906676933) (lf 3490145)) (node (node (lf 14026940559) (lf 8264961095818015064110) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 16846258284) (lf 1613893) (lf 1613893)) (lf 1135037413930598604) (lf 1135014319085289502)) (node (node (lf 1581213) (lf 1130485978969063432) (lf 1581213) (lf 1581213)) (node (lf 130305886871693) (lf 90169885884436) (lf 130305886871693) (lf 130305886871693)) (lf 140204310421687) (lf 1597518))) (node (node (node (lf 1089541) (lf 14362476630) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 882790749182656534) (lf 7449468943) (lf 7449468943)) (lf 17114587295) (lf 3408159)) (node (node (lf 1138699) (lf 819750800967778350) (lf 1138699) (lf 1138699)) (node (lf 2056383) (lf 17181139000) (lf 2056383) (lf 2056383)) (lf 16040927463) (lf 3285391)) (node (node (lf 14295408787) (lf 123157382692916) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 1130534364192292972) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 918828892922937388)) (node (node (lf 10773348927599370608674) (lf 1130534357481406472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535523156041) (lf 11006312484) (lf 44535523156041) (lf 44535523156041)) (lf 1693419988130267192) (lf 954849992085504030))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 891802896575283236) (lf 12148170899) (lf 12148170899)) (lf 1892581) (lf 3178801)) (node (node (lf 95118293082253) (lf 13691584588) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058221) (lf 1107993270875504708) (lf 12685058221) (lf 12685058221)) (lf 13282196222757368004680) (lf 11275624592)) (node (node (lf 47832447049751) (lf 9150548936441364922432) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874311) (lf 9127264264) (lf 57729796874311) (lf 57729796874311)) (lf 139104933028069) (lf 11678277678)) (node (node (lf 10846928735012479320070) (lf 10403020812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16309215443) (lf 11140530214) (lf 16309215443) (lf 16309215443)) (lf 1153060609606975676) (lf 900814493138354220))) (node (node (node (lf 9597689991) (lf 7527172387765978988572) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319459988) (lf 1130512369261789222) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876069) (lf 3522881)) (node (node (lf 9961593105863866925062) (lf 7822284272944942678060) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8523341855) (lf 1130538759688732742) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 1597584)) (node (node (lf 1269907) (lf 1117015860944044110) (lf 1269907) (lf 1269907)) (node (lf 1044949476249747652) (lf 108861046964236) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66528440148023) (lf 1135014321366990912)) (node (node (lf 128104447402149) (lf 1130494775464869902) (lf 128104447402149) (lf 128104447402149)) (node (lf 188024407908374) (lf 2097208) (lf 188024407908374) (lf 188024407908374)) (lf 141304359002305) (lf 1008905282241953844)))) (node (node (node (node (lf 1138821) (lf 112159850348620) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 882790749048438804) (lf 95119232770189) (lf 95119232770189)) (node (lf 794709) (lf 135253889826896) (lf 794709) (lf 794709)) (lf 3178761)) (node (node (lf 13490004103) (lf 105563719991326) (lf 13490004103) (lf 13490004103)) (node (lf 1405158271937331252) (lf 138001997414456) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15369543845) (lf 3309923)) (node (node (lf 14026940553) (lf 7527172397661583638574) (lf 14026940553) (lf 14026940553)) (node (lf 97926681079912863791333380) (lf 16846323828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298226494919463764140) (lf 107214062026798)) (node (node (lf 1843393) (lf 137997836550152) (lf 1843393) (lf 1843393)) (node (lf 130305886822541) (lf 6125057705276382412822) (lf 130305886822541) (lf 130305886822541)) (lf 9372063017957968363734) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 17046831230) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 10403102742) (lf 855780147877691534) (lf 855780147877691534)) (lf 141302345490641) (lf 3178789)) (node (node (lf 13624254603) (lf 954858789789138990) (lf 13624254603) (lf 13624254603)) (node (lf 1400987) (lf 936856485035114564) (lf 1400987) (lf 1400987)) (lf 16577847527) (lf 3252619)) (node (node (lf 12147990677) (lf 7896107283534492270646) (lf 12147990677) (lf 12147990677)) (node (lf 98531217821732469624815622) (lf 140754334613612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056519836713138) (lf 11544059948)) (node (node (lf 95119098552453) (lf 698136016963354636) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513254010252525640) (lf 108862657576996) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 141303956283625) (lf 94569275457580))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 1044925283906158628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1876131) (lf 3391797)) (node (node (lf 112711552835717) (lf 15033761888) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091053) (lf 1130517868967493702) (lf 16980091053) (lf 16980091053)) (lf 136904835915945) (lf 95668451541038)) (node (node (lf 14429642899) (lf 963880277192065096) (lf 14429642899) (lf 14429642899)) (node (lf 44535120437257) (lf 114358336749576) (lf 44535120437257) (lf 44535120437257)) (lf 136905641074869) (lf 900827139937992756)) (node (node (lf 100617059377319) (lf 1062934733606715404) (lf 100617059377319) (lf 100617059377319)) (node (lf 7852433477) (lf 1153030367398641702) (lf 7852433477) (lf 7852433477)) (lf 210015244697662) (lf 11543904300))) (node (node (node (lf 10134610055) (lf 9298077833243826683932) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 16845684774) (lf 65424767508503) (lf 65424767508503)) (lf 7047258149) (lf 3342661)) (node (node (lf 96217938911367) (lf 918828887218683948) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325167) (lf 16846028880) (lf 17114325167) (lf 17114325167)) (lf 9224444023324234301610) (lf 900827138327379996)) (node (node (lf 846763051944411276) (lf 138552693194836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1044949476249747592) (lf 1153055654421626892) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 113039213253971786519593014) (lf 109964249645128)) (node (node (lf 127554691580068) (lf 1130512367651176462) (lf 127554691580068) (lf 127554691580068)) (node (lf 1108007568553951430) (lf 127556503011396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224751809) (lf 900819990696493110)))) (node (node (node (node (lf 1335431) (lf 1135019265948090444) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1044920335634071572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696397) (lf 134156257230956) (lf 696397) (lf 696397)) (lf 3293449)) (node (node (lf 11342520453) (lf 810742502201393196) (lf 11342520453) (lf 11342520453)) (node (lf 1564861) (lf 2056248) (lf 1564861) (lf 1564861)) (lf 7047274567) (lf 3228009)) (node (node (lf 14161207443) (lf 8265096203806836424750) (lf 14161207443) (lf 14161207443)) (node (lf 112713432342661) (lf 2097403) (lf 112713432342661) (lf 112713432342661)) (lf 13503516619794991923246) (lf 112161461657676)) (node (node (lf 1351843) (lf 1130512367248523272) (lf 1351843) (lf 1351843)) (node (lf 1062962225558880396) (lf 8560027923010472411158) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9372063017957162926262) (lf 1135030262339436640))) (node (node (node (lf 2483200005) (lf 783718704608559132) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 1071941933532561430) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140752589668560) (lf 3309861)) (node (node (lf 9887797121270128132100) (lf 12080971828) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575925) (lf 1044942876092203076) (lf 4362575925) (lf 4362575925)) (lf 16577781927) (lf 3187075)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (node (lf 963880284776317062) (lf 140753461534830) (lf 963880284776317062) (lf 963880284776317062)) (lf 112434676557187077582389300) (lf 900815593925050414)) (node (node (lf 125905424130181) (lf 747682759690207244) (lf 125905424130181) (lf 125905424130181)) (node (lf 123159329734856) (lf 1153030367264423972) (lf 123159329734856) (lf 123159329734856)) (lf 2072827) (lf 109962438246472))) (node (node (node (lf 1543577607) (lf 9297978754052024352796) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 1107975678689460260) (lf 64325255864341) (lf 64325255864341)) (lf 1892515) (lf 3277113)) (node (node (lf 7527046280383705464964) (lf 17047027838) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592303) (lf 1130531063107223622) (lf 4362592303) (lf 4362592303)) (lf 128108474212521) (lf 109964250185800)) (node (node (lf 14429905047) (lf 9372062992111659581512) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147973) (lf 1153051256106614792) (lf 128106595147973) (lf 128106595147973)) (lf 9298276040563618513108) (lf 954870335600754742)) (node (node (lf 127004935774343) (lf 1107970729880502284) (lf 127004935774343) (lf 127004935774343)) (node (lf 134704470204565) (lf 17181229094) (lf 134704470204565) (lf 134704470204565)) (lf 140204310257855) (lf 900815592649981998))) (node (node (node (lf 13355901063) (lf 9371900838335818137628) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 1130533259983028262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564549) (lf 3342663)) (node (node (lf 783713206245908618) (lf 11543363628) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 140750441922748) (lf 1130534362313244752) (lf 140750441922748) (lf 140750441922748)) (lf 13429720636300764741676) (lf 13087506460)) (node (node (lf 10671546511) (lf 138553498501216) (lf 10671546511) (lf 10671546511)) (node (lf 1053954476615417994) (lf 9529917454) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 136905775538359) (lf 13423370312)) (node (node (lf 3020251147) (lf 16845488142) (lf 3020251147) (lf 3020251147)) (node (lf 1108007568553853078) (lf 17181474884) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1157564759124213952) (lf 12214992950)))) (node (node (node (node (lf 1597579) (lf 14228258900) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 738675561106538518) (lf 1433647) (lf 1433647)) (node (lf 1024029) (lf 17181818990) (lf 1024029) (lf 1024029)) (lf 3162383)) (node (node (lf 13490069641) (lf 954857690277511212) (lf 13490069641) (lf 13490069641)) (node (lf 2056381) (lf 130852286480440) (lf 2056381) (lf 2056381)) (lf 7449927719) (lf 3244397)) (node (node (lf 46731190509587) (lf 9150593962542034059310) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670172896167502018) (lf 1130534363923857512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144045712696983726) (lf 1597608)) (node (node (lf 1351717) (lf 1044920334828765192) (lf 1351717) (lf 1351717)) (node (lf 61028331806735) (lf 17181098006) (lf 61028331806735) (lf 61028331806735)) (lf 66528440393785) (lf 92369446895644))) (node (node (node (lf 10000343173) (lf 7379472334386467536924) (lf 10000343173) (lf 10000343173)) (node (lf 20401471532) (lf 140747891458070) (lf 20401471532) (lf 20401471532)) (lf 827427) (lf 3227943)) (node (node (lf 95118293049483) (lf 1116992774421282870) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074925) (lf 1071964473856475204) (lf 4094074925) (lf 4094074925)) (lf 66527500738633) (lf 3383707)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 140753998405750) (lf 1646665) (lf 1646665)) (lf 139104933028083) (lf 918841538044854318)) (node (node (lf 8412490009117514285188) (lf 882790748511567884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1008921229187940496) (lf 130852890460196) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2072701) (lf 1376400))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (node (lf 846776247694688404) (lf 137999849816102) (lf 846776247694688404) (lf 846776247694688404)) (lf 1990851) (lf 3375425)) (node (node (lf 1171471) (lf 95669054717996) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 1130534361642156102) (lf 4228309023) (lf 4228309023)) (lf 1049465172316979368) (lf 13087408206)) (node (node (lf 1220745) (lf 136353133035596) (lf 1220745) (lf 1220745)) (node (lf 128107132035269) (lf 1153011673955860492) (lf 128107132035269) (lf 128107132035269)) (lf 9298276040562678857908) (lf 1116999922186387510)) (node (node (lf 8486285992611741450374) (lf 698139315632504846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098995421161226388) (lf 13288128568) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099197104318) (lf 11678122030))) (node (node (node (lf 145136138895364) (lf 138548935098396) (lf 145136138895364) (lf 145136138895364)) (node (lf 1107989974220161174) (lf 1130537658029604902) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443580645) (lf 3244369)) (node (node (lf 9731956877) (lf 139649520484396) (lf 9731956877) (lf 9731956877)) (node (lf 1614019) (lf 140751448268880) (lf 1614019) (lf 1614019)) (lf 139104127590605) (lf 900827138461597726)) (node (node (lf 1302685) (lf 1130480481410842632) (lf 1302685) (lf 1302685)) (node (lf 59928820162573) (lf 1153035863346249742) (lf 59928820162573) (lf 59928820162573)) (lf 136905775440087) (lf 1008918477656555596)) (node (node (lf 15772000427) (lf 1130534357884059662) (lf 15772000427) (lf 15772000427)) (node (lf 2056415) (lf 134153707094086) (lf 2056415) (lf 2056415)) (lf 3187075) (lf 105562780581952))))) (node (node (node (node (node (lf 90119) (lf 1144019868133081152) (lf 90119) (lf 90119)) (node (lf 7315234853) (lf 738675560972320788) (lf 7315234853) (lf 7315234853)) (node (lf 2056395) (lf 127557308317776) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 145140366778372) (lf 7527046288075924013086) (lf 145140366778372) (lf 145140366778372)) (node (lf 66524279136309) (lf 107762541953080) (lf 66524279136309) (lf 66524279136309)) (lf 15906676901) (lf 3514795)) (node (node (lf 9731940489) (lf 100067235512366) (lf 9731940489) (lf 9731940489)) (node (lf 46734412161093) (lf 15973179502) (lf 46734412161093) (lf 46734412161093)) (lf 1135037413930598572) (lf 94569275613228)) (node (node (lf 1843357) (lf 738675560167014408) (lf 1843357) (lf 1843357)) (node (lf 130306155323589) (lf 107762072190996) (lf 130306155323589) (lf 130306155323589)) (lf 140204310323415) (lf 14228676692))) (node (node (node (lf 872488965) (lf 15033565280) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 891797948437413910) (lf 61026049777679) (lf 61026049777679)) (lf 1144037465621446814) (lf 3440927)) (node (node (lf 1006739467) (lf 900815594260594734) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 17181925432) (lf 1466539) (lf 1466539)) (lf 16577798375) (lf 3309935)) (node (node (lf 117108525670547) (lf 9150593965840568942644) (lf 117108525670547) (lf 117108525670547)) (node (lf 47834058006599) (lf 1130537662727225452) (lf 47834058006599) (lf 47834058006599)) (lf 7986913395) (lf 918841537910636588)) (node (node (lf 10773348923200854310916) (lf 1130538755527983112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750412365) (lf 1107975676205924388) (lf 53331750412365) (lf 53331750412365)) (lf 141303956300021) (lf 10604380190))) (node (node (node (lf 13221601413) (lf 9297933718055750565916) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 1130512369127571492) (lf 16308936883) (lf 16308936883)) (lf 1925349) (lf 3211569)) (node (node (lf 112711552868493) (lf 1144026466813460556) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058205) (lf 1130538759554515012) (lf 12685058205) (lf 12685058205)) (lf 1621361843598311496) (lf 13087604880)) (node (node (lf 10256777044238822162438) (lf 123158187999296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 44535120453641) (lf 107761266884616) (lf 44535120453641) (lf 44535120453641)) (lf 139104933028053) (lf 11677491246)) (node (node (lf 10847144912193109418018) (lf 16845471756) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430134419) (lf 107763280150566) (lf 14430134419) (lf 14430134419)) (lf 1153060609606910140) (lf 918828891647868972))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 936839992360697894) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 3195205)) (node (node (lf 96216999387275) (lf 7527172396562072010796) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292335) (lf 140750777180230) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 92369916755996)) (node (node (lf 1269899) (lf 123159530176596) (lf 1269899) (lf 1269899)) (node (lf 936859236700815496) (lf 1153030365653811212) (lf 936859236700815496) (lf 936859236700815496)) (lf 69826975260727) (lf 918844280247222307)) (node (node (lf 128104447402121) (lf 85221681070094) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804653068487) (lf 108864805060676) (lf 135804653068487) (lf 135804653068487)) (lf 141304358969569) (lf 12080775220)))) (node (node (node (node (lf 1335429) (lf 954875280852942924) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 891797948303196180) (lf 130303739076749) (lf 130303739076749)) (node (lf 794701) (lf 17181573200) (lf 794701) (lf 794701)) (lf 3211529)) (node (node (lf 9731907717) (lf 900806792127774750) (lf 9731907717) (lf 9731907717)) (node (lf 1405189058262908980) (lf 114359611818040) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1892455) (lf 3342691)) (node (node (lf 936828446616682632) (lf 109962840309806) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97926681115941660810297348) (lf 16510050422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135037413527748780) (lf 100066832859171)) (node (node (lf 1008911880251736208) (lf 882790748243132424) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1062963875027697860) (lf 738672806019235862) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9372063017957968363702) (lf 15033720928))) (node (node (node (lf 1409392645) (lf 1144052853481914492) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 16845553686) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101321425) (lf 3195173)) (node (node (lf 7453250302387237781643) (lf 11678318638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 1130517868833275972) (lf 2056363) (lf 2056363)) (lf 16040911047) (lf 3277175)) (node (node (lf 14295474325) (lf 9150485880549023481910) (lf 14295474325) (lf 14295474325)) (node (lf 118210990497927) (lf 1099009161364930670) (lf 118210990497927) (lf 118210990497927)) (lf 2007157) (lf 13087637548)) (node (node (lf 125905692598437) (lf 698139315498287116) (lf 125905692598437) (lf 125905692598437)) (node (lf 123709085556937) (lf 8781541981979301953572) (lf 123709085556937) (lf 123709085556937)) (lf 140754200477940) (lf 95668787085358))) (node (node (node (lf 7231862348606289805445) (lf 7084369465202851627036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 1062939682415673380) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 3424567)) (node (node (lf 112711552966797) (lf 1117015864165466208) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091037) (lf 13288824902) (lf 16980091037) (lf 16980091037)) (lf 128108608430249) (lf 107214061830190)) (node (node (lf 10671546503) (lf 13422411848) (lf 10671546503) (lf 10671546503)) (node (lf 57729259970569) (lf 127552476479496) (lf 57729259970569) (lf 57729259970569)) (lf 139104664461525) (lf 918841538447507508)) (node (node (lf 96218610196615) (lf 1071941932861472780) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135043605) (lf 114360350015526) (lf 64327135043605) (lf 64327135043605)) (lf 210015244632126) (lf 1116987275252531244))) (node (node (node (lf 11208351879) (lf 10469621788) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258007) (lf 1044926383417786406) (lf 65424633258007) (lf 65424633258007)) (lf 7852630117) (lf 3162439)) (node (node (lf 6420178585566483398790) (lf 7822338316140471222316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325151) (lf 1044949473161969744) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 954870333855924252)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 1044949476249731208) (lf 6125057700878335901710) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 113038991888536552793096246) (lf 954873085252239432)) (node (node (lf 1044928033423917192) (lf 936833944174329870) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 999917328870719638) (lf 129755526299716) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956119745) (lf 918834389206007862)))) (node (node (node (node (lf 1597575) (lf 1144026465202847820) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 1071941933398343700) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1024085) (lf 135255768875116) (lf 1024085) (lf 1024085)) (lf 3326217)) (node (node (lf 13490004101) (lf 900814494748966956) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 138004279394360) (lf 1548467) (lf 1548467)) (lf 7047274535) (lf 3309929)) (node (node (lf 7748434236364146507923) (lf 116559910174766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111478853765) (lf 1062977065811017832) (lf 117111478853765) (lf 117111478853765)) (lf 140203773485231) (lf 112163273637964)) (node (node (lf 1368227) (lf 936833943771676680) (lf 1368227) (lf 1368227)) (node (lf 1062963875027648652) (lf 9076536757075279380502) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9372058511608756486326) (lf 16644595832))) (node (node (node (lf 4630683653) (lf 918826693429919772) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1130534358420930582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 843877) (lf 3326245)) (node (node (lf 9887797121271134789642) (lf 100066833055798) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4362575917) (lf 1130531062973005892) (lf 4362575917) (lf 4362575917)) (lf 15503777959) (lf 3219847)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (node (lf 1035937878814244998) (lf 140754334629998) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 112434676557187077582258228) (lf 900815587818102830)) (node (node (lf 99517413499013) (lf 1130494775330652172) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912656949392) (lf 114360215797796) (lf 114912656949392) (lf 114912656949392)) (lf 2089211) (lf 112161461502028))) (node (node (node (lf 2617319431) (lf 9371765730346996776988) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 140748495478820) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3359035)) (node (node (lf 7527046286980976582794) (lf 1144052855092527228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362592287) (lf 1062958374113345606) (lf 4362592287) (lf 4362592287)) (lf 136904835670185) (lf 112159850332195)) (node (node (lf 7896026205551422750854) (lf 13690847308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 110514274869385) (lf 1153003977374351372) (lf 110514274869385) (lf 110514274869385)) (lf 9298276040563618513076) (lf 963877534855512118)) (node (node (lf 100617059360903) (lf 1130538755796418572) (lf 100617059360903) (lf 100617059360903)) (node (lf 134154714497220) (lf 1153051258119880742) (lf 134154714497220) (lf 134154714497220)) (lf 9445881521099734106334) (lf 918829991159496750))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 1071947981182058534) (lf 135801968320663) (lf 135801968320663)) (lf 7852564517) (lf 3457359)) (node (node (lf 783713206245908614) (lf 9150539918246993887276) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1597507) (lf 1098992668690514000) (lf 1597507) (lf 1597507)) (lf 139104127639757) (lf 1135014318951071772)) (node (node (lf 12819095695) (lf 139653010145376) (lf 12819095695) (lf 12819095695)) (node (lf 1679437) (lf 107761669537806) (lf 1679437) (lf 1679437)) (lf 140204444672231) (lf 1135017070347386952)) (node (node (lf 7181017131) (lf 1044920335231418382) (lf 7181017131) (lf 7181017131)) (node (lf 9076798001593970114710) (lf 1153055658179723332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1157564758855778496) (lf 1116992772810670134)))) (node (node (node (node (lf 1335443) (lf 1117009265485086804) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 747682760361295894) (lf 3154468903) (lf 3154468903)) (node (lf 15101321431) (lf 17181868148) (lf 15101321431) (lf 15101321431)) (lf 3244303)) (node (node (lf 110512261177481) (lf 11544100908) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564851) (lf 138004682096696) (lf 1564851) (lf 1564851)) (lf 7986798663) (lf 3309933)) (node (node (lf 46732801187861) (lf 7527172400960118521908) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 1099005862830047336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407344877742) (lf 783720904101576748)) (node (node (lf 29140078338053) (lf 1130531058946473992) (lf 29140078338053) (lf 29140078338053)) (node (lf 61028197523471) (lf 7305658340891777351716) (lf 61028197523471) (lf 61028197523471)) (lf 66528440295481) (lf 864776900026302492))) (node (node (node (lf 11074084997) (lf 7527046286976412385308) (lf 11074084997) (lf 11074084997)) (node (lf 20401618988) (lf 747687708499165220) (lf 20401618988) (lf 20401618988)) (lf 942183) (lf 3260711)) (node (node (lf 112710479093899) (lf 918844286421270600) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107765) (lf 1130534361507938372) (lf 8389107765) (lf 8389107765)) (lf 13282196222757368004680) (lf 3441023)) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (node (lf 44535120453701) (lf 140754334695542) (lf 44535120453701) (lf 44535120453701)) (lf 136905641320629) (lf 95668451000366)) (node (node (lf 8412526037914533249156) (lf 891797947766325260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 134151425392676) (lf 14430150867) (lf 14430150867)) (lf 141304224719085) (lf 136350717313144))) (node (node (node (lf 4764852231) (lf 9150449837458353291292) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574692) (lf 882796796832153638) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1990819) (lf 3408193)) (node (node (lf 25840603750411) (lf 7527082324569524437036) (lf 25840603750411) (lf 25840603750411)) (node (lf 8523341879) (lf 1098987171132375110) (lf 8523341879) (lf 8523341879)) (lf 9150634525732254580904) (lf 123156242235488)) (node (node (lf 10067542152) (lf 138552156323916) (lf 10067542152) (lf 10067542152)) (node (lf 114912455598217) (lf 1153012773467504652) (lf 114912455598217) (lf 114912455598217)) (lf 2023543) (lf 1144021519950659638)) (node (node (lf 8486322021408760414342) (lf 698140415144149006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134154714382484) (lf 13959299128) (lf 134154714382484) (lf 134154714382484)) (lf 9408965512754617893054) (lf 1116988374764159022))) (node (node (node (lf 1188989884648439812) (lf 139648446742556) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107986125593821334) (lf 1107976778201088038) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638241477) (lf 3424599)) (node (node (lf 114908697059469) (lf 98967723868206) (lf 114908697059469) (lf 114908697059469)) (node (lf 1630403) (lf 15570526312) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 89620801503262)) (node (node (lf 1302673) (lf 698136016694919176) (lf 1302673) (lf 1302673)) (node (lf 59928551661581) (lf 127552879132686) (lf 59928551661581) (lf 59928551661581)) (lf 136905775440055) (lf 1008918479804039244)) (node (node (lf 11745452171) (lf 1098963530759962638) (lf 11745452171) (lf 11745452171)) (node (lf 1826971) (lf 135253218738246) (lf 1826971) (lf 1826971)) (lf 3195139) (lf 954868683783176256))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109960827093064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 747682760227078164) (lf 7315234829) (lf 7315234829)) (node (lf 1663131) (lf 129756331606096) (lf 1663131) (lf 1663131)) (lf 3482023)) (node (node (lf 9731907719) (lf 94568603549726) (lf 9731907719) (lf 9731907719)) (node (lf 66524816023607) (lf 138001863180344) (lf 66524816023607) (lf 66524816023607)) (lf 16443547845) (lf 3539297)) (node (node (lf 114908697043081) (lf 9150404811357684154414) (lf 114908697043081) (lf 114908697043081)) (node (lf 46734143692805) (lf 16846274670) (lf 46734143692805) (lf 46734143692805)) (lf 1067481769849749676) (lf 107213927809068)) (node (node (lf 1581201) (lf 1130494775062216712) (lf 1581201) (lf 1581201)) (node (lf 114912724033677) (lf 108861583835156) (lf 114912724033677) (lf 114912724033677)) (lf 140204310323383) (lf 1135023667417153620))) (node (node (node (lf 1409359877) (lf 16644178040) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 1130512368188047382) (lf 131403384971407) (lf 131403384971407)) (lf 1843297) (lf 3473695)) (node (node (lf 9597722763) (lf 918829992770109486) (lf 9597722763) (lf 9597722763)) (node (lf 1466523) (lf 891820488761327684) (lf 1466523) (lf 1466523)) (lf 15638257863) (lf 3195253)) (node (node (lf 117110136283283) (lf 105565330604086) (lf 117110136283283) (lf 117110136283283)) (node (lf 98530627489893313900199942) (lf 1108015261108060268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577896691) (lf 94568939372588)) (node (node (lf 10773348927598900822020) (lf 140747891343368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53331750412361) (lf 107763145932836) (lf 53331750412361) (lf 53331750412361)) (lf 136905775554793) (lf 1134993977180651550))) (node (node (node (lf 11074183301) (lf 9371720694350722990108) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 11007123492) (lf 12282388627) (lf 12282388627)) (lf 1990885) (lf 3244337)) (node (node (lf 95118293049477) (lf 1376334) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091061) (lf 140750642962500) (lf 16980091061) (lf 16980091061)) (lf 1621361843598295112) (lf 94568939913260)) (node (node (lf 10671546515) (lf 9371954901322555981888) (lf 10671546515) (lf 10671546515)) (node (lf 57729259986953) (lf 1153029265873731592) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028021) (lf 13087653934)) (node (node (lf 10847144907794593103878) (lf 1044920335097200652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929188018558074372242) (lf 1153029267886997542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1139548161054703804) (lf 94567664304172))) (node (node (node (lf 11208302727) (lf 9298059818845317169180) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 1130517866820010022) (lf 31339772698647) (lf 31339772698647)) (lf 7852597349) (lf 3227973)) (node (node (lf 96216999387271) (lf 7822320301741961707564) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114325175) (lf 140754334302278) (lf 17114325175) (lf 17114325175)) (lf 15906726091) (lf 783715955829489692)) (node (node (lf 1286173) (lf 9371954912317672259668) (lf 1286173) (lf 1286173)) (node (lf 8560226109437932765320) (lf 17181016076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 65428660084791) (lf 918844288233209928)) (node (node (lf 128104447385737) (lf 882790748645785614) (lf 128104447385737) (lf 128104447385737)) (node (lf 135804653068439) (lf 1153030369411907652) (lf 135804653068439) (lf 135804653068439)) (lf 141304358969537) (lf 1116991673299042356)))) (node (node (node (node (lf 1597573) (lf 13691387980) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 936833944576983060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1024097) (lf 129757942218856) (lf 1024097) (lf 1024097)) (lf 3227913)) (node (node (lf 92918464454789) (lf 123155906297886) (lf 92918464454789) (lf 92918464454789)) (node (lf 1405189058732695604) (lf 138002668585016) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 7449944167) (lf 3178857)) (node (node (lf 1543675923) (lf 112161863598126) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943859833552900) (lf 16846340214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1957999) (lf 109962438402120)) (node (node (lf 303139) (lf 1130511267736879112) (lf 303139) (lf 303139)) (node (lf 936861435992506508) (lf 7231862349700968775702) (lf 936861435992506508) (lf 936861435992506508)) (lf 9372063017957968232630) (lf 15033172035))) (node (node (node (lf 2483134469) (lf 86871887822876) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 1044920335768289302) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 17248821471) (lf 3227941)) (node (node (lf 24740957888523) (lf 900818892795478068) (lf 24740957888523) (lf 24740957888523)) (node (lf 2056347) (lf 13154607172) (lf 2056347) (lf 2056347)) (lf 16040911015) (lf 3424633)) (node (node (lf 12147925125) (lf 9371846809433940754486) (lf 12147925125) (lf 12147925125)) (node (lf 127008023044231) (lf 1108016360619688046) (lf 127008023044231) (lf 127008023044231)) (lf 66528305913909) (lf 878301994572759086)) (node (node (lf 99517145063557) (lf 698140415009931276) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724066449) (lf 9002902910864219226148) (lf 114912724066449) (lf 114912724066449)) (lf 136905708437736) (lf 98967321968692))) (node (node (node (lf 1105927) (lf 7822239228152575868956) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 1071946881670430756) (lf 31339638464533) (lf 31339638464533)) (lf 1990887) (lf 3178809)) (node (node (lf 6346382602072256233604) (lf 16644374648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564735) (lf 16845946950) (lf 1564735) (lf 1564735)) (lf 136904835899593) (lf 100065222352950)) (node (node (lf 12282159239) (lf 1144024264971239496) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 134149546344456) (lf 57729796874249) (lf 57729796874249)) (lf 139104664461493) (lf 13087703092)) (node (node (lf 127005338443943) (lf 1130534357749841932) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704470319301) (lf 129753513033766) (lf 134704470319301) (lf 134704470319301)) (lf 141304358953199) (lf 1135001673762045996))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 1130531060959739942) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3227975)) (node (node (lf 711647915559436422) (lf 112161729380396) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1581121) (lf 1062963871671484496) (lf 1581121) (lf 1581121)) (lf 68726792478797) (lf 10940022812)) (node (node (lf 157234323775510) (lf 123159664394326) (lf 157234323775510) (lf 157234323775510)) (node (lf 15772262603) (lf 90169483231246) (lf 15772262603) (lf 15772262603)) (lf 140204444672243) (lf 963880282359513160)) (node (node (lf 127554691580040) (lf 1130517865209397262) (lf 127554691580040) (lf 127554691580040)) (node (lf 1108007568553951382) (lf 134153572876356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1157564759124410592) (lf 100065222443062)))) (node (node (node (node (lf 1204363) (lf 1179726) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1098963531162615828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696349) (lf 17181802604) (lf 696349) (lf 696349)) (lf 3195149)) (node (node (lf 110512261111941) (lf 918828893258481708) (lf 110512261111941) (lf 110512261111941)) (node (lf 1548459) (lf 129752774836280) (lf 1548459) (lf 1548459)) (lf 7986864231) (lf 3342697)) (node (node (lf 1220629) (lf 8265105211006091182126) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 1130533264412213352) (lf 125908377247941) (lf 125908377247941)) (lf 140203773452463) (lf 13087604814)) (node (node (lf 1400995) (lf 10402988040) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 1153030366324899862) (lf 61028331806791) (lf 61028331806791)) (lf 2039929) (lf 16913031292))) (node (node (node (lf 4630814725) (lf 11275567132) (lf 4630814725) (lf 4630814725)) (node (lf 4362461229) (lf 1107970730551590934) (lf 4362461229) (lf 4362461229)) (lf 876645) (lf 3162407)) (node (node (lf 9887797121271134789636) (lf 1008906383364194358) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4362575901) (lf 1062957274601717828) (lf 4362575901) (lf 4362575901)) (lf 9076870068535266164902) (lf 3416479)) (node (node (lf 117110136283269) (lf 9150593966940080570422) (lf 117110136283269) (lf 117110136283269)) (node (lf 8486466154191170060422) (lf 1108019659154571380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 112434528969722038816768052) (lf 900827139535339566)) (node (node (lf 6641602578041397330052) (lf 85221546852364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 123159329734800) (lf 127554355527716) (lf 123159329734800) (lf 123159329734800)) (lf 2056435) (lf 11275468878))) (node (node (node (lf 4764803079) (lf 7822284264148849655836) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 140754334023716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1925315) (lf 3391803)) (node (node (lf 7527046286980775231620) (lf 7527055302971760164908) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523358271) (lf 1130533262130511942) (lf 8523358271) (lf 8523358271)) (lf 1117020816129425608) (lf 112163273441356)) (node (node (lf 1237141) (lf 116561923440716) (lf 1237141) (lf 1237141)) (node (lf 128107132035271) (lf 7305649320498383061004) (lf 128107132035271) (lf 128107132035271)) (lf 9298276040563618382004) (lf 12215148598)) (node (node (lf 127005875364007) (lf 140747891376140) (lf 127005875364007) (lf 127005875364007)) (node (lf 117112082825364) (lf 1153055656166457382) (lf 117112082825364) (lf 117112082825364)) (lf 9445881521099734106302) (lf 95667175931950))) (node (node (node (lf 7305658333200028598407) (lf 9371954881531346681884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855784546461073558) (lf 1130534359494672422) (lf 855784546461073558) (lf 855784546461073558)) (lf 6778560549) (lf 3178833)) (node (node (lf 783713206178758790) (lf 9298113870836938735660) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 565315) (lf 1130537660848177232) (lf 565315) (lf 565315)) (lf 139104127639725) (lf 774708756708950046)) (node (node (lf 122606218043535) (lf 138555109113976) (lf 122606218043535) (lf 122606218043535)) (node (lf 59928820162629) (lf 1153029266276384782) (lf 59928820162629) (lf 59928820162629)) (lf 140204444672215) (lf 1144024269602144328)) (node (node (lf 11745468587) (lf 1062934733740933134) (lf 11745468587) (lf 11745468587)) (node (lf 1827027) (lf 114362497499206) (lf 1827027) (lf 1827027)) (lf 1157563659344150720) (lf 1144014370574942262)))) (node (node (node (node (lf 1597587) (lf 1135023663994601556) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 1130494776001740822) (lf 3154436111) (lf 3154436111)) (lf 17114603743) (lf 3277079)) (node (node (lf 13490266249) (lf 1116987276863143980) (lf 13490266249) (lf 13490266249)) (node (lf 1564843) (lf 135250333057080) (lf 1564843) (lf 1564843)) (lf 7986798631) (lf 3162479)) (node (node (lf 10537312403) (lf 112162266251316) (lf 10537312403) (lf 10537312403)) (node (lf 8412670170696942895236) (lf 1108013062084804712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017663150) (lf 878297596391964716)) (node (node (lf 55528894341157) (lf 1062934733338279944) (lf 55528894341157) (lf 55528894341157)) (node (lf 1504262754050629646) (lf 91270471270436) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 66528306077753) (lf 10470162460))) (node (node (node (lf 13221568645) (lf 7822194192156302082076) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 90170355810340) (lf 3691421747) (lf 3691421747)) (lf 942187) (lf 3309863)) (node (node (lf 95117487743109) (lf 109962437705800) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953559221) (lf 1098986071620747332) (lf 12953559221) (lf 12953559221)) (lf 1621361843598311524) (lf 3506559)) (node (node (lf 47830836371475) (lf 9371846814931498893376) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259987013) (lf 1152998479547695112) (lf 57729259987013) (lf 57729259987013)) (lf 139104664576213) (lf 107214061289518)) (node (node (lf 8412526040113556504708) (lf 1130512367516958732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309199059) (lf 135250937036836) (lf 16309199059) (lf 16309199059)) (lf 1153060609606975724) (lf 783720902826508332))) (node (node (node (lf 2617434119) (lf 9298023790048298139676) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574676) (lf 1130511269750145062) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1597603) (lf 3440961)) (node (node (lf 43433863667727) (lf 98967589650476) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228243487) (lf 1130537660177088582) (lf 4228243487) (lf 4228243487)) (lf 1117020816129196200) (lf 1335440)) (node (node (lf 1286299) (lf 1008923970718318670) (lf 1286299) (lf 1286299)) (node (lf 128106595131529) (lf 9395699724) (lf 128106595131529) (lf 128106595131529)) (lf 69827109511255) (lf 954870336271843392)) (node (node (lf 8486322024707295297670) (lf 738675560569667598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 15838576696) (lf 1761367) (lf 1761367)) (lf 141304359002361) (lf 918833289694380084))) (node (node (node (lf 1188989884648439812) (lf 9372080982320913285148) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107989974220062870) (lf 1130538757541249062) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638241445) (lf 3318163)) (node (node (lf 9731956873) (lf 7379517380278345973806) (lf 9731956873) (lf 9731956873)) (node (lf 1663171) (lf 16846225512) (lf 1663171) (lf 1663171)) (lf 130307497500845) (lf 954870333990141982)) (node (node (lf 1843359) (lf 1130481580922486792) (lf 1843359) (lf 1843359)) (node (lf 114912724082885) (lf 17181032462) (lf 114912724082885) (lf 114912724082885)) (lf 136905775308983) (lf 13691805772)) (node (node (lf 15772016811) (lf 140747891392526) (lf 15772016811) (lf 15772016811)) (node (lf 1728715) (lf 17181491270) (lf 1728715) (lf 1728715)) (lf 3219847) (lf 12886081600))))))
set_option maxRecDepth 524288 in
private def p22209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e22e3c5b30b8d0c7617d831c86370bec18d43e989620fa263ec2e718f903562da80d498b30bec62c4b6d80ba01845b64387870e0c726a1c2a5053e09e26a0c3bd07d5051e0a380209a7f10dc28942198bea15142f9421384260a5c10c4d3d86aa314269dc06918a134e62568c509a13120c6844c2985ca30a20b9c17301d9190632c8640992b06446388221192934ce2558d32992f06441108c96992332442604d378b3a32b464884c299c333842604d3586da3142186c2f7061907260c881c899cf064468a822519cd34ce2e7858a99e712046794d318092008266fc19119bd34be24a8cea9a5b11a424784c09a571394694c5cf0a31349e27285bd0a0532ee30a8cbb0981349664f807a9a4701ec10386138c2608ec33f86488d1b190422086590d190cd625382fd06690fa617e807307d20cda19ac33b0669166e129859b1a3d1a6635a86989a4311f40f284da9a3f09a463f8cac8c371acc30d46a18d561a8268ec20708de0df46884d1b8c6e08ea35dc0f7043608ea0a2c26f07c2051467646558d7619541484cf9894e33e2675c19119d53466293858a9a2f11e40424d1589320e74194467584ce33b2337c1950ce915fe2bf827c863f0bec18f464386521876071861d0cdd18de321863689bb0d7c26e4d13887610d413381c89a130bec0228d08995b06446564d1189c613ca687c45108a60082686c2f904de33546768ce599ca19c2332c6650d6a33fa685c2fd08f201141a98d0987160c7267cc47d19f1341e25484d89a0b18dc359860b0105340e28c8d018ade11820eec19503b933fe306807c89bb11f426e46a58ce2144c33f86a499fb005c06b4cfb83220154656c49f1959021627285068107020c000808499f30d4c26b4cf789ca147267ac4a30a3933ce29385bd0aa5326e64d866499e305a409c4cef8322127c13781c899db064425081c899b7064413381c919b618da675c21f038d33a610d80f699cf19c467281c68adb14942b646978d2e1902672c67f0c7d338e1948ce199161a3a66fc221038d337628284550aa5336e359860b0105323e2c6851508c10fce17e8355191d0fc61f883f707e5313603a8c4c99b30ef41f74cd78a4e121c230466385f6198a30fc26f0c3d1a5e32c8697097d335624e83e10655334e34a808119a319fc309427f896201a419b427d84fa0a7413f4c81831e320230fc1910c3d333e10d80f4999b064413481c919221312665c63b0c3b1aac30e4cc98322071c663cc9f0101187e24a805f03910cc617e8330828b051431e86a30c3d098e0378334826f06bc09b826184c60a541304cc58b96330e611816e8ceb01d433a455b825a0f622abc35b08fa135a286c55b088e155a284c50d088a1422660c49309850f461e88408997f0b9413b4cbd88ba008265dc6590d2d06960c7802f0412069265cc13504bd164e05380d28b1f149c2ac444f8b1e113c2c946b184e61af4326c6b10c9909d62c6858b04ea0fb265bc0a701a132d60b2815f01a132ce1df852a8d4f1ad43534cb1814e03ba0fcc19703f20082657c057192532b613481c89957004c2304ca989420ca617c8328994f0be4030832a8d531a8c3544ca584820ac2651c2990556083a650c195095e118264fc51f0c1532361a28c8c993b01fc316c62d19371ad43064c998d26191e3558646992f130464ac1c71923147c34746438d66190a646cc8d192201fa649c2f9065219b603f866d19231acc3054c8f807e0c7a294c4610b6e14a42044c8d85f2064431b866d0392158c19546af856e0bc2302c6050d5d0c2e17b830a99171acc3364c89880e0e3a643c18f03493216115851c99070bdc234834906153206127846b0066069a63fc28d0c6e1acc32740d98aa2170a06ac42305da176a005c0d50016036263ec5b5084216242ec4c7b85be037c0b84c798a9a14fc230467d8d061a1433045ff8b6615142e343e387c619f431245c58b66170c2e28527090211822fec0070bfe17f263bc5b50ade17641fb852a98eb0bac2ee4c7388fe078c26d4c71891e1312637c46b034931b617385d698d7109c0c64c69885a0ee2633c249056131962a585ae98c7090413c4c6198ae19422eec5b50bb9194e351865298bf0bec0c9804b004131761a986348d3f1acc34f4c5b93f627e42044c598916012c18e46698cfe19a262bc6b50c5931560b980f298a70d5c31ac4a718a1180e3018634815b0594056433385fa0cca628c2fd0669313e25a822c989b0bf462646278a1e08c2303c6070c4d077e2da81df095e12cc2ee4c4d896a0cd2625c19503bd155622a8554989307dc118433985fa0ce2623c2fd096a0ce2622c3ad071d310e33386198d56186234dc6ab0d3531062d985c4987f1ad43324675896a0772303c6070ce919f6302867c987b19a433f86328baf16d42eb4c3b8cca1ad43484c3982c2059407744e183ee08b226fc4df0886138261bc44f08aa146261ac281054a08d2619c1f7042930c62d982cb0a02171a617c1a90586083a325c6b70c9530b617f830108111b4636986d1004130ae06581b5042d30a6120868983ee0b0c1584663890e0c7a290c62b0a3f1acc31b40f58a3e113429040f381e6004407a46098c12198a2fdc5fb0d121102613c3bd07b1309632d86218d761882611c6bf0c531a1431446b98d761ae2610c6b90d76196a60fc2d502dd) (ReplayFast.packedGroup 6 0x2e460f18b9099bf126c66f4d5580ea31726a9c49b0d5534661288d189aa311ec2d584d69a9f334403d4d4786ea348623b830a99c3129c6704d1988ea069a689c4771a9d3436098825e99cb0dbc2754c6198c20a320b9c06b02e533861ab826299bb0d4c18e4cd7896a076a666c0251995324e24c8057004a0e5c6494ccb80a219b46764c9986861302621c33d0ce530ee6708328985300bc1018c86806b00d412781a69767017c13381c8976312240de4baf847632642624bad888631425d2c131184d2e760a58114972b11fc0dd4b9398ae1a442604b91895211fc0ee81db037a30a40dd4b8f891606f25c6c48b03751906250806104420e5c3204b8b845212bc6254b83845234321c0c38117212e0661d842e805b00b45b746d98a761182016c02d01362ed436c8399102d187602e8ced044618725acc24104b51b665da86d9005a026c016809f0f6d0f4e1e983209033088c3eb48078956332a3fdcb8b085d1fbe23780a50062081c0598c4306151f8e251847909b11b665d580690db11da61bb8c828dfb16ac66e46dd85ce0ac236cc39b067212b45dd46cf89ca1a2a2e9c1270229131e233859f098510be0188d4687ef11cc18643cf83923394195410f807e11f418e40e3843e038a016c10f005a0414404438187c22efa13fc399117d043e5da880716de00b4684803902b22ed408283331a2611f418f831d0702043c0a2c1e500ce0282087cbb51a262e8c0ad81450fde09fc13083d9085e0fdc1df818b0866043c2d48d3284ff344c1e78d570d9e13745ce84230dfa131a0a2cbb51a2611f45d18b9102b6051413083d907ee10bc0c58433021e128c26b85a904fa09fa087cba31a261fbc5ce85a9021d10be5d283a707321f8c5c08253175d05166898ba3079e355c0a2841f085e137413e86dd1765137625285a71a31051636c816d1a262e4421284c70d9e0512263cd130fde129434585a70a4e174c2758591054a09da0a2cb83177e05145d5427f8fe6050c411410f8fc2206414487fa80b310d4185402d96de2ed4016880702b209fc26e815b172201645d58ba716b22e0c17c8399006202941bc810f0ed109fe5da802d100e09fc2634b8b8c2e199a13fcbb5005a201c0ac806904fe339c5c58059174e2edc5df8b9f175a2e8a5c5cb93171a2e3c5ca8b8b08d2016c35b4bad88d21ada403ccf300d2335c5d38349176d00b60168b6e8ed31da42fe8679075500b6199802d176a131e40383991755131626384350989201e4038099117d2e761cd83991759198e1e98662866701a419948b58b3a3332016c02d16dd13760348cd6805b00b403380690112021c6aa847d02b22e745da815b1ab21fbc25285a709b91fbe5d1827d17561b761cc8b9f1aa21fba016cd55005a12a469046d98db20e9c36e402d9aaa335c0ac802d11692e7625184da916b2ed423e88b516af129426d48b5972209f45d58399177e2e7c13788b4805b355466b803f08fa0c7418f81590132056c5ab802d08fa0bec25186cf07b20ffc1df839109ca33dc28c846105d6065c11546cf894611f43674b5797222d5c5df8b83028b2e7c087814496af09f45ab8b81173a2ec4087849f1aa500b623e8bb5005a12943678d59974609846ac8399174b2e0c5d28bbc9ab32e045d68baf07362e9612987e0805b2e4413e802d16b22efc5c18b9f014a12740878ba48d9f169c26b402d84fa2d5c5c08bad173a0294087802d09361b3a6abca47149210226aacbb51aaa01a4689437186e202b2522ca43148a102261ac2e5186935565da83331a25354e0528ba5805a1b3e02d8d530d9e2e341378ba49aa7016c3678d5184ce09a45ca46cf83221b3c0e486010c7d353e1bc830a987730ec6a54d2f80b634ba6a6c495038d352e23484c09a9333946594d4786f2320a320c64118e53516233859f098d34de241831c999730dc2c54b7187320e5c5b840e381c6332c0e34d1f87362442689cbab06862eda339c05d1a2a128410f86418ce619040e34d0d895e076a679cbab067a2e9a673c4b50495335e253824a991b127c6464c8f8956323a13ac4b304e9333624a8ccc99ab01546644c97892a325a64ac465098131be24a8c948d6f125469b46b58932339a359c0551a3d0516030814483bf06540ef438785f60e1a356c0511a5d166e02a859a8d57015467546a380be344a345c2fb19ad1a160308d0c8d070be466a467580c219d233fc18f18dd03662d980d88347063c0d141a1831e06820d3c18f034d0c2617b8308861f0bdc18741c38322070a195c2f90655071e0c881c6838b06440e2432785f20c9a33dc5a519e5196634286828c2b196430a46018cfe1802338c67f0ce10a4635b82908caf1a8c35646178d5619ea2fcc6b50c2d001e359800688831a2c22042918cae0a42003c5f9000d1806300800699bb16f42408cdc9a2b12840308399065133b602e8d1499670184676427f85fa09fa131c2fd04c532a62db8cb2834b11c40d24c7380c232a22edc4a918e504560b181148a5716dc29545d58b6a17522ecc5b50bb1170e2da85da83b706540ed41d9832a07621b9c2ff06e505ae0af816a837f064c0df41bd832606f20dcc193037106ee0c981ba86430bec19044eb8b7213aa2e0c5b30b8516fe2d985c0866f16cc2df424b85fa0cda0ccc19904950f1e18083c6836f064c0db417982c2)) (q (ReplayFast.packedGroup 6 0xf401181af0df20c3c39049cb8442126c02a823b0c6e071a390c16502c6317c557430f840e057c1be846f1a3a235c41e88dd0d3a0884334830b061e0474503898103c60d3450946f9807a05940b18c5f004626ec4bc846f0dee26cc0f189c7091e37fa37bc16502c2088424d8055038e18fc66880f71b3226aa374c299055608540b182a102ca1bdc39081930336317c54b80210df21ba41038e05139a26cc116899f84421d1a374c2fd080e0e4c155815f0542272c5908ab715aa267c1168a7104421cec05886e8933f126401881e103c6267c58a834100ae357a37cc29905560854390816502c6064c010840718be0e4c37b82a10e461be44e58b21156e0de43648aef13ee1c7c081823093ef088c08189f68df30a641558215080e05940b1872118be0e4c0c9802103361bdc1508e05045a1be2390c6f705320aac10a8163054205947038e010e4208b40ca872d00411c86700816302ca1c7c70d86f916422934110802f14e2065439080208df31c7c0b2816101ee058c0b28e19032a008417d86f89c371c7c0b28161139a088c07b89aa9c03386c70089ca9c0f1bdc14c82ab042a101c0b182a102ca0e4c17d8021032a08b470b8e190e3e386c70389ca9c37080c1038a4c9c333864111821f14e9386620383fd080627841108c5a9c2f05940b080f69c1f297410f89e69c0f26cc4d589b1043e081438f4a9782c6059470746f79c0e0a641558215152e101c0b181650dee081410389b10326317c01083931c2e384c3bf4e17840e0bf44de816502c608144d88c5f137626cc70b8061094238344bc802b0682332270bc45708a2385615582a1190933260b2816101ee086c6644e0f8376064c22480208def0a641558215152e381c707840707261bdc61c87230206384a392c2d505e11c8e0b181650e461c940104e139c260dec1bb89ba9c2727041be8aaa9c2303fc61c46f78556058c150816502c208ac38f86f900421c9c37b8e110e451be60b087290e4a1be4708c0df13ce0df44d54e0f85320aac10a816302ca0bec39580209c1b040461c4e0b85560a8428e822b1c13040c61c4e0782c605944e58e070042064c526820305320aac10a872a9c0f0a641558215152e29c44e5816502c20bec17e8ab715aa00c425080611c0e29341018477190e38243154e0794e20bf456a806109420bec55b8031089205940b081bb1c0e2c540f3899f068201fc3058e098a3e33ac0e38ce913ed381e53882fd15aa0bec55b8031067e11a45938e070cd2356a703c061094205940b0863f0d2a34bc0e38c9913ee086c5778b29820203b2593c4b903dd2a5e0b18165032a12bc01082fb05fa112422b8e0713962adc56a80311c1229340dd81e103c62a5c4cf8b15069a015c249846900fe334434a84c30b3a146459485cf164d382617d8ab70062080c390c721162a0bec55b8477040600c417e8ad50e0e07944cf83411c111c8636482fd15aa0bec55b833f0cfe1c843838633013a33444cf805700fd381e7038e049c13015c6b44e07840a1cb2702c44905fa0bec70282070e5938164dd89bd136211bc0dd81e103c625e44e3802b069a015c701c49319a51c7e0b181650e3e1c740104e01840a26c26ffc16502c6317c4dd803d12f20d346b240d9858e03626fec1cb03dd37ee098815c9bf30c0417e83ec9bef120c24083d49beb16e4274c4e9081137ce0cb819504550a7e1de83d684b3096414f4df183fa08c26f7c5410a9e11826d9c2dd1b6537b62438663063e03240b543f987fe0fe41f74deb859a17026f4c12b04c1371614b8293039a371214fc489037d08ce0e681e8845f08cc14f822e9bcf072c13e4de18b1237826f2c12d07ad378e0e58d43045937860a9827a9bbf0b8c2e6462781b6189a6eec5790bb1376e1668c409bb317a46ebc5470b8137560ea8cbe9b930b2c20f85e105ce31042ec85c309ee372205cc0bf017200826e9c24104bd3746241831e9b9f157409d827c9b9b04c41ec4dcb8c9a18926e4c4ab0b89371e1e081149b8b039c1154dc38abe172a6e0c1a904b936fe1de83ec8c0f01b4010439f8c0e0e7a6dec4ab0b1536ee25883309b7314442e64db7854a084235ec3bd07a916862d086050d7936d62b485ca9b6715842e54db1896234ea6d7c373081136b60248d369b5704ec2ae827a9b53072c11548db91b6144447d4da788fe06e26d2c8f312aa02c44364da3918e037c4564da188ee30a26cfc47f1b3b00f40dd4c619a3209446304d9b88f6362a6ccc05100f5365e6c780349b2b12840e341999ac61312088c1110331364e1a38d629b2300a464e8d769b1f35843194d8d892a11ac2604d8b894616ac26c4d89883e17626c3c06f1a710fde6b184c2879b0f341fb43cf87be09941e74b8380da2e0a6c2c0a50386360e0708d81827a17f26bfc60b0a3e1ab230ac615010535ae2458d6a9afb11d412a807b0c5a069a6bdc1e3037933c60208cf09af3011c2448259037935de2358c289aeb191c11d4d7389260d1c0148d7188d6334a222c455088a15626b7c46b091e2e4c6144d6d804a014403f4d6b80960c7a6b4c0810c1a315c6144d6786ea0c2a1c3c351070d35962608d638d2a358666880829abf11a4669ccd3098130ee24783971875357623e835b070d198e0248662870f01141c34d5b861a104c1854d59820603ba6abc2030475) (q (ReplayFast.packedGroup 6 0x34ac5514b2196422cb459b8d2b16712c862408b21165e349c59d4b218902149c33d8b3315022c562728ca095df2b84572867b15b91dbe0b181650ede1dc40104ad589062372478c16302ca116c65e48dd870a0c72374c16302ca343a30ac54507b10ed61bc87c4800b0014580439384ca0a342cb84d8811b0a640af82a70c2a20f2002c6e905320aac10a84071386001401f8393011a0244557820706fa1f12046c03f080e0e4c4e1803f040e0ed4709808c876b042c1da4005800a265a322c0a501651856476811d04b623721bdc6150cd5001600289c2861f015c0b2816101ee08a44d980dd89423322002c0dd0dd2008c14c82ab042a00141bd830f00ae191447889f51c2e086c1148a6d0942071c66486390682315c55981a50096292a478c05708ca0d1c701464580ae008c32288f11566012c52581a5156f353c31948f186821be2322c465068e124c65d8d6c861f008c187820715a223c430686450476086c70b8d9913d123c6232840702c60ff42018165187e315c0d28a4518be2a9c1be834d06150c3e20384ad18a20cec1a8839311e23824103830f13cd23c637c8aae86f7001410386e9004623c41bd8e1315da012c5da8d770c5e18cc3238cd10476086c70b8d9913d923c6203839105320aac10a820711dd1a7619d834f1b0e2b42029cd8f1aed001606e86e90046014c2388c290c663344478889f08e230a43198cd10c5e18641038023156e0cec03d800500a202cc1bd869c956f11c4614863319a218bc30c82071ad235b400280b306f6384c4f68ac906a6361a478c0530dd2314c2388c290c6633440118acd113f015c03d47ef8166001403d46f7959a0d14574469d93da361c5644053840e1ba4011829905560854203816308060594029869d0fde317c023847f035e0e4c44f86f706fa2a1452e805500f6182c28f8cad1586149c2d383d70ab11bde0af883d11ba100c37b8a10913f101c1c9829902be100c2e383db113e237441e88f111da236e298811d142d227e1be8a85157e282c12988de8fdf01e40f4469d840e0a6415582151139014e10380dd0dd20a641558215080e058c15381650fde1a740298c5f008e11fc6d3839304be225c6c5837d158d014e25181db043607745c1820705320a9c4ef805314aa02943078d9b11b6191c12e889f04720a24449469d81ba078c34e8a7182ca058411480f68d3b081c03c86e90046277c34e80a5156e18342fc80b306fa29041ad8a70956f008c6cc4a7186ea0ecc2188a5491b7165c103802304ca014c30686110bf2194c059837d14820124502828d04a629542d58a508fdf1fbc0f18a3e8fdf03740b18165170628fc62f85db0676279454286f986fa1fba34ec299055608542038391021a2ed41bd87c4861f0df447741df8d3a19a418540dd8556037410d86e9053208540ef8023061e236c4bc803f007a26ec70089b108de1be2526cc570c89236e103823b0c8a1a6462b8d1d034a236c025803f1309236e4c6803d14810c3e20389cd1342081c01f839315760df404641df85560a8406e822d0462086c3748023061e38040ef84710df3321c278cd750c5d0c3e15582a101ba08b411886e902ca058c62f821b00460c3c2788d2313760d0437c44f189e201fa187c16502c6317c187808309e3183c323823b040e270a187c05706761be4278830f15b11be619d830f137913c6103823b0c8a1a6468e8aa7061f12d413141df8046101c1fe84031c02236c11d864919a2020c03d833b00ae293206ec6e905320aac10a830f1c02037437c81df130a13c44e58a3c89e30c3c37c81df130a0a6415582150dd20374700802302ca058446d8c4b00a6183c323888509e1014e0418023080e0ff4201833b00f6015c0298a451436054c6734a4d84c6291246dc48d096a12a45218a4b00ae11941a38cd289e303dc4ef41df93860a6415582150dd20c3c06e84e31c0211c40d2862f0d3613cc1bd8647110a13c411d823d044229341ba8e0102ca05840ef80f713d9077e14c82ab042a0bbc2dd815f07fa0a846d288db0bba077c2e18579086217da526c16502c2278453289f7820603b237cc29905560854374830f01ba380437c89b108e200fc2718023190e18bc34d84f31c26235c4d582230126224246bc16502c22ca237cc4070dd200fc1c982990556085418780dd09c638040b281610df211c40d2862f0d36191c68e84f31c26221459489e6910b088c11d46f9807e05940b08a4106fa235c44b8223011e03b44ef408d811a1f1206ece01080e273452786f901ba268401f8393110a2aea06ec6f9139a008c3d581a50c5e18cc30c80dc910b0df444b40dd99a203740818d9913f103764e6840701b91be623889cd0046069431786330c32334433486f9007e22144d040dd87222bc41bd80dc910b101c1fe840302ca05846cc872081bb101c1fe840302ca058446b888501660374390c0f718b51be64e68023080e05841c98abb06fa235c442830b0df2024c4d046f9880e0ff4201834106960d340598ad915e22c6406e8ce118b50c3e374829905560854203816302be100c0b28c5f008e0e4c1878abb139a28541be8207107a225c0d788dd0def04741eb88ec861f101c0b2816318be0e4c374803d00460a641558215061e1be44dd897908de1bdc4d981db091a12a46ff89c68df3081c44e430f808e) (ReplayFast.packedGroup 6 0x58c14c82ab009a083c62f8193000a11e419d811905fa129c26ec0210356136a22ac22d1c2d09d6012802b137501360dc82ab054201347048230809b06e40028557132e013413a84791c2e11540c385551c3213722aac299054212a426b82f30bda0ee226ec7d30c6a046222ac04d037200142ab899704ea314c22a81191219115622a8237023223a222ac119127909d615582a1075e236c118827508271f6c3ff828b846e1f2a13ac2ab054208c41ab833b000a155c23c829905de1f6c70c84a903b6312c26a81e305e60994622845501061844329828b049a09d42de85550a0909d619d8c4509b90136002850904ea05940b184790a0e115c22c80210046155c4cb81b905560a84201804d07ee011c11683db0ab223f470c890f082624522acc33b06ae385c041860d187e18544dd855913a1185630a855915762a9c66689e68c2b2b745968ccd13f915661e68a10809b001413a816502c611e4283845708b200840118557132e013419d84dd89ba291a026c29904ea00142ab816502c611e4283845708b2008428485c1089a265c0dc82ab0542136c26b81e90b5223f4118804c89bb0d5c22a80830c1a315c68c8abf1b42274213ac16502c2356413a4455936e2a245428a3f00ae11dc6b44275855606e41508231000a11e4283844d04ea076c14fce19115909d630a835703720a841fe80050a1216f42e1816502c611e4283845708b2008422a8557080613544fb84dd04ea07a402381af053e15624fbc2ab03720a84118861506ae0014284816502c611e4283845708b20084226855707fa0a9c201816107d6013413c81e902aa011c0ae404d85420a9c1fb8c4b13ee013230ac0050a1216f40b2816308f2141c22b84590042008c2268557132e06e415582a1054e135c2d3861507ee013447e8231189627de0ab827a91fb338408c8103101118560028557132e06e415582a102ca058411689f711fa2cbc53a89f9093e185247eca81093627fc30ac0510d5618fc6688c53023201fa2abc47908060e141ad8dad0636141c284844d0c2a155a46dc3af18710fde14c82a70952078c26c8da7152e151c023825e8373001427283f7166623f423c80850a0a0dd446d81b9167225e44c2898d04063684017862f0c321914538897c9673001427284790a0a021446d81b918a62ccc622811916713116014802513612ce60b28161000a11e404284e50a0a236c62283af01de06e41ba8b331672015c6278a411376080c03f89e70c1a17e43224d0f8a32177c6ee4c4f9672015c00284e508f2141404288db03720dd403f860d187e0c2c23b8a46988b00142728479010a141446d819509460a6426b8c450b82177c28c4c458a0a14ec3b984608373128c0f181b891b7128c14c83fd0542146446d84d70bbe17042d385d89673314c56648fd80a62bf23bac04704b106e60c98299054e100c54b81b9001e37bc23085c11a5214aa1fbc05307ee2bf23a2c4a30a310fde251800509ca0a64155820f07ee0ff4150874511fa2ce420184a302ca058c14c82ab041e317c00284850326139415385ab07aa14ac2308519001e16ac251800505320aac107848509ca177c2818775185e136c4cac3af0dc523f6629840307fa0fac251816502c6317c24284e502be0a84153816109b2135c0f181ab035209e446d81550a0614642ec85bd07aa04e40ae47458946001414c82ab041e12143a284d903c613942518e0a91b70aac150816502c20ebc28e80ef04551d16251800509ca0a64155820f090a0fdc0b2816318be064c203815f0542100c0b085a90b4e0bcc1ea85c10a061d140108775185e136c62283af03191dd60b1815f037a04e426a876d0eea1d2c46d86ea8e8b128c0c9800f1a050fde0b2816318be0cec69c8263932e046655783411599014e00282ab02c60a640b280530232098c1fb8c5f041e2cca1fbc33b1a720fdc3a0c34d155d0fde4c8833f13190ece1d9834d069e2aaa1d9c99506922632131c053132e0d3c574411980a60cec08c8997068e270c5668b0504c6291c4f882031aee2934442411980a6265c0b2816318be064c19d834d068e26ec55382fd00420464131c2ab054205940b080f7189e098a08cc0471416009455d82ab02be0a8411889e7014a01441118745115a21243a081af11fa04642fe860d00f5014e02989971a4605940b18c5f06d3358c19ccb051a5a2aba029c005132e348c029833902ca058c62f8aaf08d22b342568d2b161a2a44248859d07ed0ce6272848503260ff41508acd05fa12b423083390a3216042ec40539a4605940b18c5f155e265c0298d231a1e009402b807f0c1a30fc191816502c6317c25c846906160dd41b48b1108620eca687cd0f00092cce2418b329a47265c4e18d23148d014e02989c29293086c70b4053880e05940b1805318be0e3c25c8ae9155e0db41bc894880a7265c0298a469a4f2a9c6698a409a4736446b7805500a22c145348a7113e1343e68782fd02c605940c9848518be00844dd8023008e26b4041860d19a230fc34a83cd1a5a352c4e889cd0922125427289d31366149c6504d0f82c605944de8ce70926015c62f89bb0056357a673c9b1137a334e02b8d72997b029465dc39d0c392cee2558d2a9673176428c4b3786260082599c38501092ca659484af095629f2594cb2f096629d2551ca9b153e)))) (q (q (ReplayFast.packedGroup 6 0x59462f820f1b4908e6046837500a601340dc807d000a0aac0b1829902ca25e44c88379131a317c10789851a2e080c4d0839711e502360028053009a06e403e840702c6059404689790472261462f838f131a0c5468b819302c605943bf80210356230a18ac991067a00c40b2816113420e5c24c8cbd0e8e25f433c867701ee30fc34f821b1a7e0c2a11cc2990556066c107808d12f2080c0028053009a06e403e847902c6059411c8981062a139468b8505191210ec17d8049004207a438243159322058c0b289a1072e23ac39387291a62322211cc2990556066c10789790406045c385408d809a06e437b808c815f05940b08885047633a44f4408d809a014c0dc807d011a02bc4de41a1872e2732057c05702c6059405789b118be09d44dd807f0c1a183c61f861706161d1c21a89cd195e046e1cc830f135502be02b800508f20aac14c819b0052083c03f860d0c16183c61f8c8b0c2e34844dd8747139a139468b8505087626cc68a84a1199226aa046c053009a06e403e8005080e0aac14c80250236066c2aa820f011a0e3c5538d1719262aea046c04d015e046c14c82ab0336083c11c81b902be068441e87c50e4623940868049062a23b404683671419068617d819b02c605940d08021062706540f441a185320aac0cd820f004a01340dc815f00920c4c18c87c31076239c0868367141a0474041862d03410d9e012816502c2015c6498d6900fe10d43068c57034203dc664811d140e28540e58b8a8473058c0b28705112e1c1c44a8b371911046e0268053037201f4002840705560a641fe84030472083c5228057004a11e4649807f149e182c2728d1719161414644843b023508e60578025009a001402981b900fa101c0b1816518be0e3c2ac836703c62984544805500fe1834305860f0bf2147c323864519be08e21b3c16502c6317c1b34559804a015c33685588d772aec38a89e68ab3015c203804d02ca058c62f838f015e009402981b900fa00142ac807f1926183430785f90c8e191435d823983c6064c0b181650e4213942518d170a3a06ac0d4821b00421d3411c8767051213543c046bb880e01341c7816502c21ed435d810c8e2b2e0c52e4559804a156438a4721880e0aac1fe82a1080605940b0822d0e411c5602b80250e291d1e1cb83aa8e2b05940b18c5f150a064c0af807f112e20d438a860d004230fc02381b50612282408e88b08ab3015c0f18a591a2a128466489e48237015c2ac40af8106182c645851f0c1a080c1008025009a001402981b900fa11e43a3811b192602bc52784e51a2e1414644843b0ab328f468a84a11992277a21dc2fb0946058c14c82a7080605940ca8ca100420c4c2ac84d6815f324c17c8c3f04020094203816302be0ff4201816518be0e3c68b8abb061610d421d8473195e2cb41cc877518b628546648a7503c602ba08dcc3f04060804203816302be05945218c5f071e2a9c68b82f706162b6421d847319be2b74530877503c62834057c835015e046a3a3c04d00a606e403e840702c6059402b805514c2290c62f81e3071e0d9e1b288bc80fb101c0b1815f02ca271c4cd8aed15a200941a282f900ae1d1c03e82031496064c62f838f06ce2acc43187650ece02bc0108047142633fc08dcc3f0bfa046c184407d938e266c5768ad10e8e015c1a28025080e058c0af81651066292c0c98c5f071e0d9c559886311ca1d9c0108047036a284c48e811d00fa326c18448338e8e015c1a2802502ca0584649807f1ad22c6430684350bf219144fa8cc901ee08a4536474780ae0d14012816302ca05841bc8ab318be292c101807f1ad2183c21a8647195e0e6435d89f48373014c0dc8afc8aab0d2c2aa41b9866a06e2284caaf06962ba20dcc04d132e101c62e838f037214244eb808315f6183462b8ac706f2368446181e314a914264e1804d15d201344cb840718ba0e3c0b2816305fa06e40ca8021004600144198a850106183462b850903c6011c3378747188d14261558299041e29042848d190b7a2afa419c2ab05320de446181e3041e291c10188ee8f9710cc179818c8e8f054c0ae470b93020a64153898904b6093c46f41b98372265a31ac38f0a0d06e60dc89c289bb01fc64f8cde837306e419a84dc8c2b355c520455780aa349466f44dd809a06e4253800508f20bf420382ab02c60a64153840302ca13741c7855709ca141c281820f0326008423081ab0fc6156629d852b0b5217022abc02514d2015403f860b0a3e337c58245559b4230f468944dd98ba06e6191804d00a60aac0b1829902ca271c4cd8aed14da009402a81b9163213745598c5f041e292c0f682030f56043434e8d69086a332226ec055004a0de41a5807f0c1a182c61f851f061610d435581c7129227d20dcc055004a058c0b2822119be18ec31f864719a208ec03f82030696292c62f8ab2809b014c57e89971c120aac0dc82a1046201342548e190aae22b2026c5551c120aac0dc82a1046205940b18299009a083c62f82750326001423c815f080613742ab81db1c32156401081b5008e0f5c2f680551066228403f88ab0c16047428f8a151aa6276a2f6c9b314ea298465e89e08ab3386438545578372382415582a1046205940b18299009a083c0c981ab03c6008470c874689bb064c0b1816505fa0d5c26e455582ca) (ReplayFast.packedGroup 6 0x4e61a18349154d01760d0811b00a6023c25781db04360244287804d032a10ec0e08139154e1aec249805d014a0e64321413982ca058c0298195027200840488407009a10ec1c783790dae026c3b341398342046c0298407009a065421d838f011e2e0c04882ab053200f4107813906f210bc333866b0c2e180c1d58d7713be0e6452141a180a601340ca808f095e058c0b282fd004202546284139807a057c04683151129046e0028053080e01340ca843b071e023c25781dd15fa025e25784e507fa0a8408d409180a6023c257800509ca101c026819508760e3c1fe82a1012e077404889c7023711e43f18d0f0a050246029808f012e2e0c4d5804d032a10ec4dd816302ca0d24048803d00420bf44de83990ed6026c36d4091832a10ec4dd83491356058c0b2809100420bf44de83990e2d024601d89ad13620a6415389b704b6093c45780910f5d025e0268053032a10ec4dd81e503c2271c4db89b1012600dc234834902c6057c0b2802105fa26f42498c990d2230fc62b830d034e32041e4824d027226b2047c04d00a6065421d816302be08e408d81e115d2023c4d889c7139a26ec4db803708d60d246968691187e315c18681a719020f2412689ad007604e2047c04d00a6065421d82390236078457482990556083c203838f012e06e4047808d00fa0d241b3408f880e0134029819508760e3c11c811b05320aac0f0820f15d2025c0028613011e06843e341b995a2292c58c8ab3072e080c1bc88ea812f06540b1816505fa12d4010809718a1046e11c804d00a606540b181650ab206e44e08aed02360bf466b8021043600f45da84f11aed046e11c81b915da2bc40268053032a10ec55589c102ca0584564833f197a046c4f641b9809a014c15582a102ca05841da803d0dd206e21dac04d00a608e42ac8407032a10ec1c7800505560a6410786130c9212d466b821b138618541da809118a118565598a410c2a29346bb4649880e0e3c44c81a1834218d41bc83b50122239419e834915a118d655383971575184e0b181650042112422b85068ab3080430985590139184e01e8a968ab3065421d808d0ab20d244e38203149515660ca843b011a270c1018a4b149e123c5c0436784060de45258a4f0ff61d1a11cc04d00a60aac150816502c2079425481b983b608c408dc0ff01dd02764e082031769023611c89ba80a7014c61c805301fe013203ec40707fa100c4de82031489014e04682990556046c1078053009a0014150822b06ce01f470c81b908aa00bc10185551aee18bc31986190cd202742178e0e813b120c01f843b0d8e038c04e831d06ea19144f4803f0dd234f22aac9f5043e29b222aca3d043e277a0dcc4e519e901f61b382a1055608ac04682990236083c026815f00fa114c38e86e7040602c452187391a7a322203ec05305420aac115808d009a101c0b1816508760e3c03e81b9004110ee0b1816505f600fc010436785420aac115808d00a601344de89b31356087c1b343a38bbe17021b3c2fd02c605940dc86e900423144384809d0d9506e6203803f071e06e43ea87d70f5a0e8c04b87d28373024404788a9114a0e8c453408d80a601341558163054205940dc808d04560d9c4d989ab0732087c454873d0fae023c010436785420aac046822b080e06e414c811b041e014c026843b08aa0e3c1b383790aaa156410188e501220ed22acca3d16da277c2508399014a087c321455582c6059401087230aaa1de222ac2a1055608ac21d816302ca00fc374802108b2115428e8e188aab080c1cc89de88ab1b2c399809d0e1110ee0b18165067a0d9c01f86e90042116428e8e190e3a1cf41018b7086cf29044f38a5d04060e6410f88d8862b025c048879b0f6a02c43d5430f85560a8422a4239840629020dcc45705320aac08d820f000a112420382fb0c69046e029804d000a101c1558163054205940c98c5f007a0e3c374802100fa0234115811b037233dc70c41b98e761cfc1bc839913cd046e4d989ab0732087c39f408d9c22013203ec2fd009a26f455383790dae03fc17e8a6105560a8411589e9043e1cea029c04d02c6059403e8ac905fa014c0c9803d0041014e0298a651382013415582990542083c5da820301fe08ac4f6821f1122023c38f407d94ca0134029807d13820134046800481c7058c0b287050e0e0082057c20f0a0d0236250806102ca058407b89ed014a33ac0718639073a315c57884e50a3a128c3748aed007a35dc5da407d85560a8407f822a80a730e453289c1009a0aac0b182990542059411589ed043e1b343658021007a083c5da82030f7d01360268ae904720c540468053009a06e403e8005061e0e8c05780dd06f226f408d81a081bb2a9c02b839707322aec4f384e50946147411480dd14b902be0468239062a0c3c1d1804d06ea014c0dc807d000a101c155816305320ff4201816518be083c68b81a106ce291456c8203015e35843244367880e0ff4201816502c2015c1cb8399149e316c10180f700fe086c30941a1834226f218ac16302ca311462f8274861f08e40dc8315137a0d14026808d06ea0014029807d08f20a64657848d0932128424e89cd1366274c272830f032a34ac281810d0db6171218ac1b9011a0de418a8239154e0d1402681b906ca253218ac08d06ea0aac0b1829902be)) (q (ReplayFast.packedGroup 6 0x63c58084e5000a01ac036855900ee2984512861f15c101de002800700d601b40278076831f0014073807906d62022057c23915da0d1c564407780ee0094057869d14da28bc3428b1e815f0d1c03f860b19a2322c34a84c5015e28745148c8d146d02be3418b0c80ef271c4d789b313a60d1c3424007853e001c566407187fa0a8415384030a5616f42ec4007800e00140278077068e124c0c789c3004a01fc657860d0c16334461f85f919161a544f8800500e22c042428013001200541538403014a0e641ce80af146613942578ca10a3a14640e681bd0376080405983750a0628ec6f785cf0a5502be02781c116021214009801505321a0c59481d306562c145578b0d09ca0e14057432b83822ca42498b0115562bc457c84e50d162bd42638a8c83a70704594849316020054234830b061a0dd41e48aa316522c042638b20831f063c01289c2831f27c41a38005009e01fc305851f1a5e29a2070c469061501de002804f138e27d4012869d00fe182c28f8077145e01c453684a10d5501de4fa89c7000a001c14f8079027601dc58080090d3a32f458c84af09ca013c2428013002a038410081bb027f073428e40e1960213940528025053201fc306860b0bf2322c059868306ea2c7c057c08f0a05001e14f8005009e0aac15081611946311434f807f0c1a182c62b8c8b03a60be4057821b0456075403881cd000e292c4e389f5145e063c6b48203014a17f421a8881027e0caa003c2f9000a013c622807f0c16186c64584930656334c4ef89b114360294070813f02861c3400341d395a201f433f8a42815f0014057807903da074c0278c45053e1a7c03f860b19161aec3348cd30cf11aee002807903da074c038804f188a2c0414f869f00fe182c645860d18ae004c52589c713ea28bc6d08d69197a1a0c559847516322c7c3678b1c8d3f2b3434ec34715f919e64ef8ced149d19de1ce8cae815f0a7c6518161015e227444182031b46277a1a8c35115a90a7e002807500f207bc14f466d94da29d46968a5c8cd70d44335466999ee2c0214fc005054201bc1558075045619a414f466b870a3162334c2a1000a01bc1558075045600ec580464994ca087c4f6464385560a84036823103b118de0218485041a06ea30ac105010e001201cc00900720012309c3891969180e0b1816508ae1164010455989561472278c21b0a3e071a225c21f04ce366464f81c28877186430743db820e00e405043b582c605940ca807500410ece23b8037193a321a1b3c0fb01e50d7607d8cb4862b087c3ea424f80de385a11cc3450d39076e1d98d5f155506e65788cdf14c906ae0a18569146d068661282f08273040c1cd839915b1046e03a8cd68207101c1fe840313da316c1cb89e881c70bbc0c640af99ce271a04ec3451925023e69585c4811b088448240538442346c66f404d820603ca01dc4ad19ed0016029804d011a001402e809f00750236002804d00a6017401d82990556023410781ab0dd206b40c988f1011e13e423082fd03ce07840d4815f07fa0a84153840302c205640ad83d7012209dc1f6876d0dd61bec3a587510ede04740a18a02811b0014026805300ba00ec0b18165011a064c01e81e700420bf402e816302ca042c04886d0811b0014026805300ba00ec0b18165013a023408586c70d9204e204ec9c30062023c52383751b42080c31786190c8a01340298e0d13e1025e1f78332811f0014026805300ba00ec049808e81232abc57e833f1599023e0b18165011e11242258020811f0014026805300ba00ec155816305320594047802108ae02440f380ae812305940b1808f0042115c002850702ca058c047802105fa1ba4002804d00a6017401d82ab05320a84100820f03c2024404e8aa714ba025c1168abb11ae088407189e681230aac150809105fa2b4453682ab054208b458c88d7044227d4071c39d0e7d027617e82ab0542027411688d71c321cdc19f8a6113d22b64697863711090276374809785560a84048ce0d045633da047c00505560a640c98459015d0176241803f06ba237201dc05d00a6013415582990076064c1078705011a023c1018e0d032a26cc1508df31356087c384408f82be1b942298193136202c438986c3075e3144047870e80770a64155804d012200f41078053012e00ec085809d135a080c3d5409d880600ec1eb803d013a080c4e1409d8532057c153889b1062047412d8892812f00f4523409182c6059438d8020811f0cfc521405d95fa014c026800505560a8423c836109b6128c254822d11ae386415582a1045a042c3ed4053809a00142038053032a10ec1c7808f095e01740488aed03ca025c0ee4091809a014c0ca843b00ba2aac0b181650122027401e802105fa2b2419f86c501361c4204ec05d1382014c0478091009a065421d8aab000a1394203838f05560a640af8403041e0274071889700760c5444a83050a0e226c24083da8123013402981950876001404784e5080e0e3c1558163053205940f0820f01260084224850680bb013402981950876058c0b2809100ba07940f0811b05fa04e604980208237046c5598a4b15a20de4018820308ee321c19e8c3d0615046e20383fd080604e408d842f170219ac24986031aee291208dcaa71482124c6bb846b172501760268053032a10ec08d81a100ba) (q (ReplayFast.packedGroup 6 0x69c1da8045008607b20d3c0070002013403b80bf1602058c0b281a718be07c45da8af114ca11ac0ed41a794ba069c02a81d300fd07c6241838683a738640f840bf96020024027807500de074c1a8807f14ba35fc4f34077809a00040038b010556057c1508165060602fc03b8009009e01bc11581d3071200ec06b8201041a01fc1d9845503e1074e0e98a6480ef02fc0268001000e2c0403b82398472299402a824e84730aac150803b047208aa127c495049d074e0e989ec849f2c0415582a1007633241154077817e11a4181804d000e069c70c807700a201fc0f8c60b19a2147c34a8d4d0cd901de4f0807703b7015464b41a780f2036c61c807701fa123c532805503b502fe003800105fa0ed40208a1100020bf41da80070086358c0268b010106183461f8c570bfa0f3405f8b01148e2c24042c67f0902080404240bf80ea0bf41da804300f20aac15080bf046207c408d40bf81b634b403bc40707fa100c62d823915e10136000800700ee01340048045017e069c538836883db29042358abb091e35920d3c0450086010417e8b0103da290450589e708d6014403f860d19a2315c34a81a709820954248848f157e2b0c1278aba83db01140218041001a0dec21b8d6318ae11a418683c91602352c26284910b2e07b45028a19034e09342978a170902163a0f6c4c50b2e352c2488d2d18ae11a418683c9096a0bf458083cd04b2069c1268b0105322c2419c81ed161909665278a5314a2093e2728527090232820f6c4e50a1a19ec2e240c181f6058465840bf8106001c02680430082011400680770002334434a80bf0182334434a860d187e0bf45808a5d0cda281c27284ad079a352c53c8491090229f429384608183334434a8d8c817f290451e8469092a1302026c07700020bf40038b0102c605941da804d06ea0e2c05f80c100fe18343058c3f0a3e320c5208a5d03261ab4010806f053d03060b18165009e01540108193147902fe0038077009a000417e83b500f2066c0f680c100fe014405f807e81832c041c583750c1a334461f86951906363452e40bf82c6059402780550042278407d86c2809b000417e83b500ee001c0af816501ae32d4100804d0cfe18cc668807f00aa014407d89e0809b2c040b2815f01ae083417e83b5147a015424a807f0c16334428f86950d5a35346a5804c80ef000417e800700f22c040af8165004600ac01483b5004e0e2c060404d853e086c1274027809a2902000c00700f22c040af816500ee02fc0008023005600a4013818f0926144c1d0832b0716349c505820d04b2033c55f80fb150a279c263839919c50cae0af816501ae08341958a408a272c040af816509ba030606b820d148d02fe06080bf1602144c02b807f0c1a30fc2ac85fd86ea038426e455980ae01fc3068c571602057c0b280d70402083433f8a468a272c040af816515920e2430980fd01ae27a4100820d00a2290c03f862d0cfd030605f80c10c1a01fc027805701db014407680fb13d1030661f85130ab20302289c3a100f22c04195c36b1a110306580815f02ca349c553819b041a124c0678caf01f60e6414f40bf960213940048045008602fc19583750182144c61f80e11a4d02fe02180450012080405f8513187e315c33f85591481144e67f80ed82ca058402b805500a229844f4822901d90cae0218041008a0cac21bc60d01050cae5808c570656282c520846b034e141c12a8481157d0cae61f855880ef001c03b8195086e0cac56c848f0a2616f66b18d2c8a272c040b18165154e0bec0228021031e013c6b8432b9602057c0b28057092632bc03f860d19a230fc62b86950a2616f42ac8abb06560e2c33f820101ad16f60228abb0ab311a46ad451396020e741cb8d2d19a6144c02280431a4d144e26e815f02ca0a7c06880d701fa13c61068bb489bb0e241c58aaa886f0654580816302be05940008023000600ac01480270656063c65d829f00da008417d8d271416083412c80d7157e0e242338c3b1555063e203815f07fa100c0b28a45031e2a9a195c15f02ca2aec0c78a4e853f057c0b289e7031e277a11cc0fd1871063e1c580af841a035a03bc07700aa0aac150822d000e02bc0c78009004601fc6bf8720831f02bc02a8b0102be05940c783890c26035c07e820d13f2293c01481d39afe01fa0c7c0af15b2101c1fe840302c22bc4339836718b502be24a80551602057c0b2822119be325c029863b0c7e10dc23482010d423344289807f0046035c1c4838b0c6a2aaa03bc00700f22c045308cd3147a01360f78636800f0014003806d14d20014003806d009a0a7c34f807700d6013c24a80af004a063c4d740af800a013c03f860b0a3e35341108b0480ef001402789c714da2c6401284dc809b0a7c34f800716021394002806b00da0a7c02780af009a26f45308a25004a01fc305851f1a9a187c10d855915c10136002804f053e001c036806b1602139403b80af092601344d789b3031f336c4db404d82c2009403f860b0a3e322c0c78a1d1a9a086c026418f96021394341818f1a9a086c2ac8b0c831f143c5808b2914fa34ac54040af95a2271c5368a2f004a1284342807f163e182c278855880ef2c042728005000e01ac036829f015e063c03b8ad114da28bc3428559163d01de14f8007015e341414f8007015e) (ReplayFast.packedGroup 6 0xc2418580dd079210d437e81c7150104265118a5d15762a1424d8cda81bb00ac185843508e6071c53c40bf894e33da052c0bf014a2aac0dc802b198d02fe0af8165149e2aec01483b300fe080430680d7187e351a052c15f02ca029410080d706ea02fc66f863b0c7e185c66883ab00fe0e6c01589e6817f28f452e80290cca3482052c053147a0ecc52e4085814a001c0268005017e02140278013002a2c04000847900f226f4012807f0c16147c084806d14c2337c56c84e509460372084c2ab054227a4086813f15b204e41188818814b001c0268005017e021402780151602000423c807905560a841da807300de3374115810d04ea01fc30680a5136626bc4d5844b136d029615382a104ee05840848a5d143a278417b8379014a1b543d08d810fd904260ed81091446069c4ee41db950a27940d3c3790629042615082a704ce112c13b89e706f21fb205fc04f002a2b244e083b500e601bc0128a65145227b42258a8c810b32241ba8005002600540038b01000211e403c82ab0542042405f84a7076a01bc115810d0fa63864272851b08c2021467c40bf800a013c0268001160226f4065802500fe182c307851f0c2e02fa084cc8906ea0014027804d000e00045808353137a009403f860b0c1e147c30b80bf094604fc036806b14c228945728d2b19de2b8205fc04f15b2337c1d58a6100da04e2026c04d004a270c5808001000e013405780290056000c23c80bf176a290417d838b196a03ec14f86730732187451e8a4f032a12a427280dd8a32140c0388460817f2c040008007009a00ac0af8165041a034406b80cf0716137452e867301f6279a057c0290056057c0b2800b04ea29041c480ae809b015c00380011602057c0b28109009a02fc00583890c2603f406b8201041a01fc3058c8b0cf20ecc4f38ced157502fe026810900ae0c8c0038001160202fc06880dd00fe182c6458679034e040c09c8ced15e1069e02b807f0c1a30fc580815f02ca32bc0d384990402035c1ba838b1a422aea06ec16100da074a068c1e30c6d02fe15582a102c208b41b381db064632bc0818139017e2992026c1091602000423c84e509460134281850506ea0e241c58201041a03140688b0107160e2425184e500ae147410d80dd045207c41d981cd1556279c1cc87b681bb2c041c5805700fe0ecc3058a5d0a3e3652068c057176a290403f860d0c1630fc28f830b086a32bc1cc851d13be086c1148d951479013600084a3160213940848057000e11e4155815f0542059404781ed00fe183461f851d043603441158ca10472035c1fb837507120374690830b13be2ed421a804c81bb0bec02b807f0c16322c580847909ca128c0f683231556037465783270ed61c5c24e83df09aa2b0c6998ac68473015c03f860f0c8e080411d41f180ae01fc3068c5706462c0464383b3086a2aac06e8cae81a32c0400380fb02be05940688501019d07b600a8caa811f128c272845b08ba023a038c4e5053201c2084c005160200040038109027e01ac03684a309ca015c03f860b1916147c28e85190436365450e868314fa173c540413f8946139415582a1190a00140098479094600542728461054e100c09f87e303da14ac29e853b1af6328c28241ed802611e4251801509ca340a0ecc0a51b0504fe25184e5027e0012084c05700fe1844329860b1916147c0038b01000211e415582a103da08c408484a903e210d424c89cd1ad219e40f18d7b03b209341c98a9a83e332bc582839d13e107b602b807f0c16147c002806d160a337c53441db8932128453a4109864617b470c8d948197004c00a847909ca128c23084d70a3202161fe82a1054e100c2b785d91aa214aa01ac30b187a321a005c35b15a9001e0048005008601040228023000e002c0658109010a015c0ed81ed03e2020401a860b191619e20f8cabb1996279a0f6c009000a01040118a151996276a0edca9b1996279201acc9d006902165538a0d1486021454441d381f632c20d3c60d0c16315c6458329086a12646438a4e8213002406080048197002400280450231002e00080cb09520024002800f160211e4272800b1941032e084800700120014006800f1602000423c80cb001200140228a5d14c20d040118a75061e126433b89e08213001c0048005008a000458081c100aa0464084830f1c32069c305851f19be071c2508ad8834f008c040410980120014006800f08f2032e27284a308c2002e00584e5001a003c047c2990a3201c60478070817f01540e0807f0c16147c6458cdf0372345456c400b8a06032c2824007800200246298009000a010c003804500162abc5238a91010b11dc6cb403588ee00d2005c007001200140218041140a01145058477141e008c0008b0102be020c3068c3f18ae348464383750402345c0058009000a010450a82ab054203ec11889db0446347a003c009066a0006580800700020cec684874115f901de084861280b30dd402c400180022bf2026c399195d009e23b802b02be059403f83b30c1a080461f8d6701ad000600380791602057c0b2800105fa013403b8023005600a41da84dd004e035c0f884f080ef01340008007160201dc05f81a7047202fc58084dd05fa0ed453880450082010c4f38a0b1482014403f860d1afa315c0428abe834f001c000807705fa))))) (q (q (q (ReplayFast.packedGroup 6 0xce64668287116d0cd61628cb8865704ec0ae432989aa2e52074c0e900410c9e0908020864b0914295431b84ba097c02381ba862b1e343c88460861f0c440f883d484eb161c13a430d848a0ac2184c4470886164217bc04506410bb621182ed0bb90b3e09a816a853f145c23042758b06118212cc1fb19c9095630482f0849f1454672423b859203346194239828605ba0f8c3ff071907b609883dc83d70c441ee41db8ae615f423041d983ee0842019c0331af9074e02a844a8103015404041b9892632620d5c349170104e62a5813881bb121c06e41a785ce37820cdc3bd1bc9063e02d8cea82eb0b746da40a5858e0292027c069009d05a60308d94809b121c026414580962e3209fc1e71b3d043e1af810e826704cc0b54139848232e2086c2e30b95042616381310aa2097a081c1cb197d03b620f82e70bb103766f6831a81af188435c816f04d6172a068c54b07b1033e4e289c30811032e1f1816e81830b946d440bf88460bb42ec40af8a963732052c5470b7d023e1168231014e181a042c2c3035236dc6e0407d80920f446e840778a023102039c5d90baa0b3c287839f02e101c62ba8d0080df05d417580f280b301040b48cfd19e1013e1ac83da809b01241e9403b895a146201cc00918a100d664881c6805b14642bb8dba804f15142e040018002265c30a80391602058c0b2803b000a009c65a838b005a065401082fd009e0794362402d807600140b08cb10076001401c8b0100de05941558163054208ac01684550d961b34010402d805a0cec5808039007600140138cb5071605940b1803505fa1b7c010403b811600b601680050542019c15580630456013401d80691602155402c80890f650166048805d0c920d0c566404d81121eb201dc02d000a01a41fe840300ca0fb415080670556018c1158b010196386401d81e70f5900ee002806900c60a8403382ab0456386402687d30fb21f5c192807c805b00e458083fd0806009c0378d0900e21ba4034806700c601941f6802d006a0244251803a806b05940af80cf040232d41ba803500b101c658080391a1201bc013807300e2028402782fd076a07aa027ccb5160205940af80cf09f20244027403588ee00d2038c039196a2c040b2815f019e13e4013806900ce018c0384073807232d4580816502be033c27f84db01122c0401c8027196a05940af80cf09fe135c69d814502c60ff415082a708060584039802100ee16a41f5827902aa023c2f38084811f05840b1840307fa0fac15082a704f2055403b815f031a1794042c1610e021e243ac81ab0f3101de14c815f07fa0a840b087ca80e70a640af83fd054205843e58b0102ca057c0678cb509fe135c0b183fd05420a9c20181610b520fac13c81550eae28ac534826704de2a7a038ce15007501be0af8165041a033a02ccaa71556297433989e6809f05940b186e9009e1b8c010404f9872013a01ac0370069013e0ca82a11be638540278e190e79013e09c8103009e2b2457880610d69013615582990f7e1eb40f3820e807700ec20383fd080629d455d8af115b2310c62d403b9c320aac150822d0099009e0838612800f00dc23b8c8680032c0400380270076000408c800b0ded01360b080f30fae04e4081839d159100ee003800100f22c0415582a105fa0ed401d800500e601bc11580bf1c32013408687d7009e2c1403c810d05420aac11582a704ee1f4402c839b1452099c546405993ba099c4f2404f94ca27841cd8a74809b0bf400383b514d2000417e8007076a00ec002807300de2c0415082ab045602fc057804d009e28ac2258a90809b27842ab89f88077009c19d8b011a121424580800700ed009e0038b0100020aac0b182a102ca0214057802705fa0ed41ab8ce1045600ec70c87330042013c039807705420aac1158e190e621cd4153807f0c1a182c28f861b009a337c4d989e1143a076413b88fe809b101c1fe8403139a29d462d8d851465009e5808001000e0214057800b009a11e45538027000a0054009804f00fe18343058c3f0a3e023c0368a6119be2b6427284a30a32118428e80710436140c02c81c6811f0ff4026840708062c040008007010a002c5538027137a02bc002804f00fe183462b8da1148a1844329860b0a3e11e409f8ad919be298425481e31af6190c26c824d04ca165c1468a88804f2c040af81650712184c07e80d713d20834028802714850216026800700022c040b08085014a03040688a430052023c56c80dd154e009c027805103a627a206ec1951602058c0af816505f60e2c01080d7009e01b4100807f13d2183c1118d74811f02940268b010002021406080d1148612a40ca800708f2139406e8aa705f60e2c230808f0a050376013804f01d9030602680a5010a001c580815f02ca298402a80c1033608340c780d700562a241ba807f0c1a182c61f851f06120c2c65683c908e62bba060c0a5009a298402a8085000e2c040008a43005201fc305851f19be2b6427284a3004e2a9c1c5835d1c29029604280dd01820bf400383b5014a015402889e0814b0a8417e8007076a0aac115816502c6037401081930c0602140008b011a16129c28e80a481bb02140008b011a160bf400383b50556057c1508165009e01cc037822b017e3864052820d01ae0dd4084802b00fe18343058c3f0a3e) (ReplayFast.packedGroup 6 0x35745b385970b4e016405286e500162f4c02a80a300d609942bc8cb30392070c24d821b01ea3002051c02517a6015460e833b1ad62f0455b8d1880d713cc2d48d5d16ce00942cb85a700b20294372800b17a618cc1c2837f06ea015460e84a507920c64101807b0c1a18442fc8c570d4e194c68c8bc1051e09340df82010556191405980a307ce05a433a8b1317362dfc10d83d100d605dc07b43e780aa2b9c2ab83d10ba230dc2ca80f507ce086c5cb826703850a3e14781c7086a10f429b4203879216a42d38c1d014a165c5c48055004a305c03d846d04a618343538537087e080a147c439051e08dc20d80b68c67307419d831d18b2008c5e08d190c663344011805500f513ce2d48b508407081c34c84f2806731fc659400b9aba0cec0f285db178230740198049063e0c7400583c906ea1a6c0148d190c5e18cc30c8cd1113e00a45b282030fdd1a6e1288475167e2d4c0d2c1a5040618bc318869b0d5214dc21f84f280672d445ff8b8900ae00ca372c33b00b22d5a2abcbcb0aae300236ecb5117fe0d1460645318a622ffa36dcc03179619a45cb46d980562f4c0e98b9a8daf2d445f9834b181919be0148c608b7f2d441a08bf28a632fcc19e8c0c89a3099428f8cb2899f309c198437d8942329a0efc37d0062077c68e435b84a208140d143078a6e10f45d941af97722f7c60980371a3104761028006816309445f7405989a2133c46085a908fa2fcc0588307014a169c23f85a9099e134402c8b510682047445c8bff07d219bc5cd826717a504762cb8265183a31845e040598b4e11fc1ad805881630164268847f079a232202cc4d1116602c4268847d0b4e0f742d484cf08f2016436b812d083620da058c5a90b4e133c23c847d09a2016436b88c90a623072052c5a917c501666ed80a50b0e06bc2df85a1118220dc45988c9113a230c08e80b1060a2e1402c8b608daf134446846d586822e9a2b6c3ff07a90ea640483a9101d0e065df83810ad91b461208d0c8d9f151c35a42718bd609c22ebc2eb0bad19f6214867d0c0d1b36208879e8d9713d467246c989f615342e346038566180a1cfc131073d06be16581ae849f07fc12744ff85c236e209cc2c502710aae155800109da0a6410a408f89fe023a363c06119191aee2ca85ae8cf7048433d46af85aa1aba1c5c4b508c10bde1c582f68497110c12546b5858e171a358c05511691ab61228ca88423064c10846ab881e104443342cf858a0b3a2e9c3c10ba51a861068de88b27164c5f5834117f108460cb82108d3f164c5a2833f1691164e1a3834d17c9142e242850a893312642c9467b878a19ea34ec40d08162032346c5610ad2250a344c2c71bde171a1e3c243055209141e3431383260c4a341c31d001a11822e9c2430ba519fe2428d9c8cf7090c5ce4679881e1044206886a8cef103c2068812864f103c208840b10e10106020832685ef120c17b42b985720bc2336c069007a0282334c26718c1199601e83668c9316d412086dc8c872f0c1108be083a3026426581d08c7731e42e04635829e075413e4627825a05aa0e8c1d103dd18760e58d43018106be27e85430b7d024e0d7809303d1186e11f827385b609ca2bec1490af90d762a58d0c85bb050c16e42c185920d72099c2c9018e04ca138c2c1004d07160c8868d0389087610e82708a5312c4294440385ca072c1718103080609e203bc2cb00ed185e24285028c2b30c428085cf0b0a096463c456b8cae15aa309c56108b91166124827887c7072c17283e284ab0b5c12a445388a6116428c437b8c421ae41bd460f8566181a225c44b09e5181e16b860385120bc22fec65b0d72370a2f6c283050e24922e5c6210d7214346ef80db0b9517362a285ac8b97143c11a45a189f6150c19b43d385ce0f4a2c8cc410b8213d427d86d88b1f129c23045878a8a0cda2c1c0c1054a040a2bec24702050b7616e85690d6205d22bac247056115be23f81bc8ab31884286455585a20bc21bdc2e306f508e616d82388a73012c5c74273828609cc6e5816e808708541088043176114d618082fb07a914be021804104b5117622e865a887314e421c8534853f145414f452b895e1462293c5610b410c6e163831b0b8d097612f804704b9144e16385510b8d035e17180d68a1b0b8c0b8450986220f5a12ac2550b9913fe0cb8195045901b6118822d00da32c2278c4850a0913761de831107a909b616e810d04da05ba186c5b706191266020804304c10776118822b095e0772240c2c70747151c1d144778a8e177c6f544738ef61df4010446b8a9611aa1c3c2e30c421ae41c3446b826a309a18dc25d090a0c6a22ec6b90219069e12081a688ab10041eb40cb8ac6032a225c69b0d25111e0318067045510de0a78dd487b70b0c0da83da880f114422b85188807157409d8cc487fb0f0c2b8853d06490da6161836887c70b8c1f143c7878e10221fbc2e302ea050c66143e383ee08ac27080db0a1e05c46118dde87b7031c10743d38b1217721e6c54b076b04c413043b38352084a1d5c2eb084630b423080e90a2e08d21cfc55103d5095612a86c08727054419683f0870f04346d5816e86f7377c313817086d304ac1ae4147829a051a1b3c06301410d76066816a86b7056c1304357877a156a075c16304861a22074c0eb01d10d4e0da812f04c1)) (q (ReplayFast.packedGroup 6 0xe142c583cf0b190e162d489a884d7261c2dc82a30b6a0aa42ae827907ce0e1413543e78606025a1f2c5b90b6e0bf42c743e18b72101415783fb158a2aa417e852887a3167c58543c98b6a101a1c2c2ad054616d42878221045a1cbc3a487370ac213543ca437f80be2c9a1b7ca6714be298c3358a728663015435b431f8b6a00ea18ecacf15622c1c256828c84d714644d1421f88ca12fa104caff068e2662046c2a9054609dc02f83fb0802064c0f7847f011a082426584a3094e0fd458782a3055209dc10f826b06330ab4151822d0b6a298c56d8269063d09ae15682a3045a0c7450f826b06310c762da8269063a28d418fc221120e24042af8908863b09a418cc3e11265087e15682a3045a0aa413b8a5b14422a2c54e826f07c20c62104c19305520a8c13b805f03de11fc04685b90b6e0a3423082fd05520a8c13b8097041213545498a6b05fa0fec20083f5145a16d4133875d0eaa1d6c2af8b0e84130fec20082fd07ea0aa415182770b6a1d443b887770ad22a8453f82671471025e4cc8acf06822ac2046c5b90b6e0fec2da84a50b2a37e4230405f83c2017c19d821f02b2025c6d8808c83a72ac41a48aea811b0aa41518277055a16dc1fd85b50802085c1f681c3089e16542cb84ab045a2a4c0e98a63144e2b6c133808c83a70d0c535805d03a6018433a8cdf1469025e10f805f03c2025c10b81c304122b3a04bc15900be0cec1fd8401012d0c661108900860f09a40464209868629ac5498b0f00ba01842ce8cad03a7119434b41c3959e0cfc55840a38b7216d4183405f83ce078410480a30a3e2a54537805f02b228c202fc5b90b6a017c5d9826719be12340e181d316350826051851f0b7216d40ac8319092a28b402f8bb30c3e071c66f8a9d1542086c104431983c229aa183c4ad0a450a3e2ce8a928147079c0f0868f01462bfa146c5b90b6e064c17d848b08c1087e0f38afe83a7086c29141c58442138c0e240a38b72101415783fb0326028c17e81b9091614a454981c9898a167458741b98b7216d40dc8a871a5a00ec54e41b985fa16e420285b7055e0fec0c981b90a52118424684ad03922af4562859d18e107262348d2d0986167459841bf964634b455c41b9890a12240dc84951a8a29ea0dccc95098e2c92051c5b90b6a06fc0e482170406086c0dc80a303a612ac28c40a38146352c55440a38b6e16d403081690c7e19c41be83df0146131445a85971b7a2b12051c0610b6a11a405186b70b2e201c58741b98b6616d45458a87014611a42cb81b9151e2a9421885ee842f124c24a8a62841312ac28d42038b6a03d20e9ca6314be29fc2ce80a2839316e42db819305f6122c23084ab0392296c53f859d0989072656781c180c22a4c45a8b0e837f2b3c58384931a5a13042328ab1034b29ac320805d9606017457540078942063c290800682ef018401a40f796c60cfc5b040b380b6087c01a40a580ce00f40f080a0814711a419f8cc080d712542614035892a00d202cc2c71bb100fe1438554804700ac2498d5e801716a43728023001600be0f28bd2801716a4005802f007316fc5ff402f8b52169c052833b0016008c2df86d7005e338401c8c4d168100e619d802b16fe30745e98d990bb618345e08c571a3100be5fa8bc7168e2f9c2ed8ce117522ddc0148d990c5a3462011c5970b52169c05286e50016008c0e0833b17e63074606802f0b7e2d445ff83e919c21b645bf402f83ce2f0401b8d190c56147c01783e917fe12840b4818f04362dfc0808c54805f19a45cd402386760e8436b853103ce07941f48bd317e630745e08b9b006e099c02f8d190c56147c66f81c31836087c6c38b7e80171b942d4800b00462f4c0f28d550db9008e2d4800b00461b7419d86e503ce02942d38c1d17fe2f041288475005e18ac28f867502b22e6a017c1a3185208145b38d09182d008e2d48b110b52169c0168c1d00460cec1f48b9b014a016425285971782064c6b58c59079200e41298b8906620bec2b883e5005e118201cc267051a193c01c851f0d45008e05285a906760fa45cd826700b2165c128847500460c7c1e4828d0073194432786a70a3e0c1a017c36f07a1008e0118c60805b16a4589400b85f60cec02c84a50b5235740058ce1007e00bc151829b0b6e0ab42dc8a01005a11843418b35032606541c2821714ae2a0c11a8b2b0412089438e402f807e002c670833b07d2357405285a9005e28ec4ff8d55150200e44d38069000900e601281d2805f0cec005802f00160cec2528038807f002c6ae85a9007e35545ae403f9aba16a4052833b00160fa45aa89d70b4e2dac4ec859704ce00bc011804b18c22d6a017c02f00b2169c252831f063a0dfc1e884ce805f0f946dd400b9aba1b9405280590b4e16a42cb800b00d6079c02e802f16d62d945ad8b6916ba094423a8205034618ac28f867502b22d52017c059067601ac01f831f0792043c1ba805d0dca079c2cb85a90b4e0294005802f17ae2e845ea825108ea0692017c06b0dca079c2d480a3005e2f02051c059067601ac01f831f021e0dd437285970b52169c052800b014630741e4859704a2346431886530d5218bc30c862b0a3e02cc0ac86da8167018414740a38dca079c2d48bc080d7165c2d485a700b20294372800b1aba13cc5e9805516ce009469284f30b52) (q (ReplayFast.packedGroup 6 0x2bac018804708ca077c4e289990046011c5758d2d0d2230fc01580e10a1e01ac34a8cd101fa0dd45898431076d03f615682a301fa020403f823100a2046c4f1406b81a22b3a018c0d1037e2aa456b80230c6e26fc018830315a601ac56d80471a5a1a4461f80e106ea0822035c023068e264c33f82010c6e26fc018830315a611a402385b30b6a08241ba80e10cce30fc30c86910c8a27ac5c1810114c6199403583ad0b2e17bc5734347804618dc4df803106062b4c02385b90b6a0c746968adb041214ac1ba8a6301c20cce64d8080863b011c6b14303890a011c2dc85b70326013c1818993063a298c25485db132a118218ec5b90b6a0154040860b0a3e337c3a28ada8607011c0118361118106fe02f8aff0b7216d401d81be841b0d64085866c837f06fc068804700460ab4151819315722af4242837f07c2297c11682f3044231bc452805506b2263a0dfc047032608340df848506fe06e2106c691187e11a4023802311820d645818485041208341ba802b06150be62dc85b30a1509de2dc82ad054616d428c80f5095e08aa133c063007a03e465b817b196106de110891081a3034413341919916147c17c819119660df42b385690bf6235427788c481a309dc0db8047004616e42db819308fe0c741818ac5094a034218ecaad0b7216dc388846109462af41cb88be860711fc01185b90b6e064c02d8023008e09dc23f85b50b2e234c68385610abe0c0c52f405b8e36016c4674277836e020c0118223043e0ddc4614267836e0c8c023802306c62302067cb030c6e033a111c1b701060824581421f836e2baa104c5b90b66185a0e9c6411645021e2448086837b2c3c5858489010e169458941b79626008c21885b311a2103c46540d18e361182043c0230b6e16cc6bc84550aa5019e156829b00cd016e2648460809f16e42d98502808f016c027833b008e35ac04b4083804610141c786370719011e04380830046011c098856e810f020c19d802309be016c0278023010e14e404b408788020342041c08300b6013c1048ad28107016c0278999068e2b3a033c10704290176111891080b7016c04382a300ca019c01182a9152609dc5358a2d04ce1ec202dc023007a0cec050810b0676008c01e80a1009e1014200805b028a14e462c8d6b018a02bc1c884df09da2b3c57f834300b9016e5588acf067a2baa027c33b01062664011803d00d219b417e82ad080a064c02d804f020202b401081b70cf60cca0dbc023055a0a6c0db81bd090a085202dc05b069a074c02d802306460a8c0c9814509160a341bf84ad09c20c7410f8a6a869b008c02f82ad0546064c55a848b051a0dfc2568a6f16360c66116821f844222b2041c05b00be020c55a808d80be064c245837f14de008c04681448107016c19d834f0106087c558828f07f60bf40c985b9080a0abc24583078a522c3a179c59d150d087e191802303262ac40a2848b051a3164100837f091a12b41ba821f160e0a3424684bf00aa31641ba8023028a0804348868f0d32147c6888323060e19ac581421f86de29dc271844b043d020e02d82fd06460cec2dc8405055e0fec0c9846308ca12ec1bf852906de2ac401182a3055214e46b582f30a9609e45498b0f04d222ea02dc083069a0c6419d834900b62662016c9a3130e0ab4151822d0059016e0c985b70b720bf423084ad06fe008c01e866d037608045758b07020227cc535805b00a50c66041834d06762eb4034899883930bf401182ad080a0a6c0c9804f015a0854010867b036d020e57f805f832611fc1f2402d8442228a011c02d00be0cec6268023159d017e18c802d03c6008c0418ad300be07242de8ada810700b40f1805f03260dfc2448aff1526020c668869507a2131218cc38b00be008c01681e303262aa45438ab506fe122418c438b80be008c01681e30326122c146837f09662a2c5698ae3033316740cc4075874212d403a8d34870b00ac3b4437f8b7216dc17e838a86332b042cf819880bf017c4cc420d8b7216cc2788503041a0dd44bd803101c1008e02f8999004600b40f18afe839316e42da852a804700b41a38023051a12cc5498d930391008e558834700ae008a183cd2f19be2bcc5658d8713dd0bce2328467164a2bdc3358ade84d7182c6688c8b0d2a0df426283df0b2e113a101c21b0405023614684ad163608044e5402d80be07bc1358a9307f60a8c1548401032611fc1f2802d0996129426684a304f202341f5829b054616d418382f306320dfc497892b0abe2cf21bfc5b5050e24fc3468b3c863316d4496895312a215a459e43078b6616d42f7818b0be1023615482a304f2064c23f83e507f610040468ae307d60c62046c345162616cc2da85ef08622baa016c19308fe0f941358a93011a017c2dc85b7051a11840168aa90056025c2db85b506fe0c1c2d48ae686ff298c5718cfb0c7e3344040402d87f60a8c2da82a908022ac41a0802d04f20dfc1c284d50eee1d442b483eb0ee10e1615482a304f216d453582690eba1d6c2af830286ff0ab41518a7f079208b44cf8b30805b00b42db85b5060f162c0a9858c860735241be426b86fe2a4c02f8193133a11fc181828d04d6263a181c987055a0a8c15484a5094609e44d2822d060e268a135c30307ca264c4c385b90b6e118413589a5012e128403085b70b6a) (ReplayFast.packedGroup 6 0x16e2908d1880670bec2cb85ab00162fbc5f8825104d200ca02bc2fb168901561a5834517c9014e224845108ae0c52023c2d705e101062da841f185900f60c383b88077110c2268506806b0cec23c84a50016135a018c03501fe12e4191810b06c62fa4018827f16e900c601880358686042c5f4403183c22f140858be90ce603fc5ba402d8aa21b42011c21f00620a3401184b3095612c4016803d008e2b3c0d28b06804700ec01180310a7200d425c8c65161e0a3c467403b805a008c018848b05f616e42db83f3007632844638b07072e2b3a01dc023055a0a8c01d822d0b6a234c46388ad0a222c1a01dc031091600b41f98035051a011c2558acf038229aa01ac02d006200d41af8afe806b00c401185391ad604c414d82a904be152c26f8afe805b00d4018828d09160bec01185b9080a0abc1fd82a30552064c01d899313160dfc29484ad130e09e44d28269005900ee01a8031051a122c17d80470b7216dc01d84a9096a32842598ad315162b6c571859d1ac631c201dc035004600c40a28201051a00ec0468ad314c6128c02a805315b500ee01a803d00620a3424680470046010431b803b137e2a2c531802519aa015445a822115c612ac56d403b897200c4146848d00460514100848b05f6011c2dc8405055e0fec0c98529095a017402b8a9d0076296a02bc057033229fa02bc055116a014c5984041804600c40a28201051a2b5c53984ad00aa014c591403586460e84018828d008212a401a4041808e00c4146804100ae00f424680230b6a016c25184ab162e29bc31b805d199e335202dc03d0046017c01e8031051a122c01180470b7216dc0c9864116462c6c31b84a500ca2cc401286c700b6230202bc2ad0546261c4ce84a3045a268c1cb81b68083011c0208057130e19044d1405789720c8c018828d096e00f401180470b6a015c031806700fe0094032863703a5019e30584d104d5019632089ce80c700f4011805f94e629dc31b809d136901060208a6b0062015c14684ab007a018c023805f0101018e25c80470046017431b8c15116a2a6202fc60b0a3e080c0b4405d808e009403a404180620a342558047130e269403088b5131500f6018828d0916008c0c9806b007a0174020899280bb0ab4151837f095a261c18c89a28083008c018814509da0ab414d8215008e0bec245828d00d6017c01e899d08ca0104053848d0b6616d4191805d130e01e40bb84ab0982086c4d2868f0d0a06444c180c502e50176191805f00d600f401883a109160bec02385b90b6e32844d1839706d62532020c99d0b720ab42db82a312fe02cc4c384b51942264c4d18231010e017201ec0230062051427682ad0536085401e804104ed00f60118031028a13b4156829b042a00f40208087020a205a020c023006214e402582fb055210040c98040807b008c018814509da0ab414d821500c600f456d4063804600c40a283550cda031462c403d89da008c0188145055a0a6c10a88c7006200f41aa80230a72012c17d82a90802064c1cd89eb0083018c07c80a71962317c0a38041022900f60118031028a3164062866d0079017e0118031028a13b4156829b042a01ac146848d0096011c1fd82a30b6a0aa402f84a3094a12a403c835f021e35ac06280a10cca019466c81790502020c033808787320e5c4fd40839296253c49483f7111901e64c989a3130e138c1cb82210d4a31ca03ac9c9136a275435889b880d701e41d0802300620514100828d00d6023403a803586d600d203ac4a309522c1c4e58a6a80d701e41d0802300620514100828d0916011c0c984b908ca00d41b5837f095a123415682a30b6616d411688d311a2130446388ad0d26144417084ff0c8e0294360823d0c120ae201ac04700462302018c06b006a017c041807900ea00c201ac22300d6017c0418031008e021c23280cf14be015401a8c970436028c55e40cf8062088c023808300d6017c0438385187e1a440dc4087956a29bc015846f06ee0ccc185408380620e8404180d1055a0a6c0c9808708fe017c5548993027e033c56b821506ee038456d895504ce03f2070c5b90b6e128c3bf8460810f034404380e1132503f61cd89ea81c30344011804700622aa456980cf15ae03844df83770742020c08287b481c311a40ef86f901c22b6c5c189ea81c3085c0d5408781c203f404380cf0b720c7c59140cf80620e840418208810f00c41d0808301a2011c0c980871572121417c837f07c2080452f82f304422eba043c48f0062011c2348087097a1a4461f842f004610141fd8401019d021e2cb808705fa16e420282af07f6064c5818b0b090a166418340fd81c20bf401883a10106011c01185b9055a16dc1518193162e2ad44ce8637090a27241bf846106f229bc2568b1b045a0884485809b0fa90386558803106ee0e8404180231185019e01e8ada806301ac02f803115fd00ee1108cd48063019c575803101a22b3c2dc85b501c200ec4d1403580aa00d2052c4b5096229dc1988b3080632bac02380310922029418e84c4814b2a4c2cf81bc806300c42328047063a130201ec03d0a1e011c01182ad054602941b38a6313d608d411287d281c3008c106406795d600c4276802300d6038401e806906b219b408080670392092c0dd40e195d6123c0188465008e03846b2898e81c3)))) (q (q (ReplayFast.packedGroup 6 0x1182010c0010041016e0348d3c80af0a0c2aa40318002121458a4001800200c43c8405589fe308c63d4053856619f2027c5471bd1011e15b803e808317d406c403d8bea01da01cc41f0ba900de15b8046806b030c107400581f60012019c2c71bad00c601884110de500c60c086e2805f177c03b402b825a0b0200dc2d7003500a6166816a80470afc6e9401f8a8e0b1c12f401b856617f43034015847e0a142b18272801f06a413040078a9607b2000c1890002006c003800f003600542d9805c803700043b982fd05f60d9404f86c4802b1e5c20d81850de5003e00a800f196a0012003c3ad07621b4a000c05705f60004015833b08a2112426b82fb005200f402b80010056079400d8bc5000e079c029803317e5006e17d8057000200f4014802b000e079c02981e50676114417e833d006e2f34030801b180e14c401a8d51181600e4604401b80ae0004014803d05f600ac0f2833d179a001c0f38053023a18ac28f867502b22e62003cbd9067a2f72000c023007a00a400f81e71782015c0178061004600a401e801f03ca000417d8bf3182e2c4c588811d000e18ac5bf851f0202337c00d8c1a805f008c014803d005e007a011c01f0892114419d84d70b52354401e802903ca079c000805705f6008c25080610082013c31c8c5700622e9c5ec8bef08e20d6a018c03d0052007c0f2844908a20cec26b85a900ae00040f38d51004612840188061009e18e462b82fb00820bd4237811d1492291c5b78ba3177a2efc080852504d2006c0e28bba809f115c2288cdf038e086c0278cad0a3a190a027c45708a2147460c404197da2ee460a8bdf182600dc01cc05b195900c602b803d000200a400f81e703ca114419d8d510046128417d818f0c72315c01881af17d900c602b803d000200a400f81e703ca114419d8d51004612840c7863918ae0bec0188471040a068c00380b117b100c602b803d000200a400f81e703ca114419d8d510892135c2d480230942063c31e86570b2e2e8c5de8bbf04d205641c04007840a001a011cbc3173e2f3c5e8820504a21cb4042874e803f013c17d82fd0122000402b80290676007c19f8023020e00c401c82130e59008e17d83b900be2fca00fc01f00ae2df40118c11073a1e0a011c2fb05fa0244014833b08ae114428c810b00820ee200fc2fb067600a4080804f05fa024402a400180520cec27680010046041c1c4801e804700a408582ff060213b4000802308120cec634402388ae11242d9829b055a008c1078504809f0bf417d81c315fd007e224804f003d015e01e802905fa0bec5f28057179207945fc834917ee042c19d82fd005200f402b8bc903ca2fe417d806317c9015e17e82fb17ca015c5fb834900c9015e17e805700cb2fe45ed806517560cec0338bfe803f01741dd401b88be115c2288449003e0054007845b003603c40778519044e0eaa033c44908a2135c2cb82fd05f62f9401b8d510b522fec5fe826918c1015e17e8065175600a419d80570202041c5bc8b631a5e14846bb406585fa0bec5f2803d0052079c5fc834917ee042c032405785fa015a032c33b00520bf417d8be5007a079c5fc806386922fdc02bcacf159a015602e83b8807b0cec224845105fa00f402a84db17f1015617e803d05f62f94007801500520cec050834902162fda01ec33b08a2112426d803c80a70bf417d8cf3176900f6007801500520cec05082fb021600aa01cc2fd05f600e419f80f7040e2fb201ccbb7040a303a015c02b17d20cfc602402b86860cf45f540298676114422482fd05f6015c2c984db05f60bf402b85930676114422484d70b2e019401c8d510b5200a42e4802b03c600f4029825117f60d045f7405380ae0bf417d86d5175500f617d82fd00ae164c22484510676135c01c80290bbe1e5c02982fb05fa015c2c9844908a20cec26b80391aa200a402a83a10bce177c01e841b0e9e04ac379403d85f60f740ae813b08521a04310803d0f0e1d7c20d8c1f0dda05ec37f403d882a105c3b186f5183e05ec381402b80ae0bf417d803d17fa2fec5e4852519f609a424f802a807b0d045f88bef178a12742928cfb04d200ae2b5863c80530bec17e80570b26114419d80391aa214d417d82fd00ae164c22484510676135c01c85a91aa2019402985970232018c04b8015001e00f42f985bb0056019c1a08bfd17f614940148bab17222f24134875880cf0bec17e80570b26046404b8015001e2fc45f7852500522e9c5c88bc504d2102c3a940298052346423a82510c621aa4299402b85f60bf402b85930892114419d84d7007216a46a880650b2e046404b826500562fbc033866f174d019e17d8bef0892114426b8597002a003c5c8827d00ce094c0ab8b848057099417d82fd00ae164c22484510676135c01c85a91aa201942cb8119012e0054007802b06822ff45fd8c6117562e4413e8bc90b36055c5c3403d867600f402a406797e21acc5e2406580ae0bf417d8bdb06822f62029c45b00c6014a01cc2fb05fa00e202bc33b08a20bf417d80570d3e01945a640578a6a2d3c02b83cb0f0901966a88038807b00f4031c2fb05fa025c031805500bb0bfc180805c80ab0bf417d8055168a2d2419e8b4a80ab0bf417d805505fa0bec5f4834117ed018e17e82fb04c5017e17f83010856102202ec42d0811) (q (ReplayFast.packedGroup 6 0xa405d8045033a0edc022805300222fa408880ec8013109c00b8369076e012407a8009065a022c1b5836508fa0c82024c07d002f01bc01a84210b6a109c024813d007a018c2c08585014206940bc806901ee122400b83b7019a084a00bc15f023e0db400b808b018e084a031c05302f61084164839307de0fe41e183c5018e018c07c80a48093109c1dc813d00921a7408fc0cd0a020e52088cb9907e2302c1378c4d1799043e16a8602815b0b2401080c70159018e16480c700c602b6094816a80fb0da4056806f806a15dc213807d07720edc1c982c102ae01ba03ec0350aee01f41c9806f0296031c164815702d501f601a8577084216d40af869d019a0b040ab83f900f903b63f687f1060a1faa056c4270bee0eec1d48c0c80df05ec2bb84210b6a0b240af83ef07f203d41e183c5018e05ac094802100c602b403780f30bba0ac411480ed022103e603780f30bba145c0d28c3280a705440a580c7021d004607a8151002219ec0958421059216042c2805f034a00040fd84eb07fe05741f6807b1b6100f627b844500d100d641580f9023e00d407c811f026a1ffc01e817b081a20443ef880b0f42183c15980530512196c12a839b0ab1047e01e869c81fb103c41640f9807a19da07ac2c9025619ec0db403d884e033416081bd037630c407c803d0a76150c04f80f50252047c07e81a9065e017207ccc3100ee0b042fa85a501f106a60d48020837b06ec0bd809f01e506ee015813d881604f203ec38f00fa0e420a2c2e9028906b618b83d48353018c1b84017802e0f146d7408983ee30bc04483db035902260d480890465015e1598056833f05440cf41b9881a102c4ab41b782d6031e05d80c6835f102c4a040a5815a02920d6c0bb004102be1de80ae833f052c010419d87420ea403d832d06c904f6207881e81af072c22c40758b0e173427a807480e301c42eb40c7818e0082026c2bb0d72377c24b86210aca035c136813d04ae06740cf804c835704ac2a386cf0d4200a2092c3c10249069627e84f700b9068622e8046809b068402641a38b6e319a026c04d0881068602686008333188c31282910c9a08720cbc2e30c421ae4136865482b309042014125824a1422026c1590822013202dccd902ba016c1f6409588420a4c14c85c31bea02520cac421077a16cc19b8c410a9a0a4c14c809509d2170a030c061066d008e2a58022832715ec2b8805c822f045c07441918b820cdc14a84fb09ea02040688ca90109063e15b8143016105de1e1832481bb018426e40a5859a00a4052812900410126166804901ba05dc01440bd82a202f4087c15700510326045810f017b02f4064802080bf173c02f417988f611e403440498092198c6e8806882ef0bdc0344135877a154409a83d8817f17dc05f41598de20604370404d82b21e3a022c2cd008a00a4024804d0642120c0344173883a33620b4c5511861004e15082990025058e175801282b30624370414785ce004a02dc4b100b50516041817881a7082c069413f85ca072c11682a5080504761728de2823715142b683d5071a04661df84f500b900c617584e0801b00340184095801a0252077c00d01dd034600680d080f7003403d40a1801a028202fc00d00bd004e006801280030034000408f801a023a046c00d0119021e0068086810b00340424083801a020a040c00d010101c6006807080eb003403a406b801a01aa033c00d00cd0196006806481ef00343454061801a018202ec00d00b90086010800d8e32003407b41158d7218840b78dcf0219043e0ad8028821706b40ec41078ae6092413d400b8b5a002c2d84069859a171a018c2e503ee08ac0ea85b3059600c403481630ae900c616585b305ca07dc1558c670061032e16d80ca805b0b1c0164105814e2142028c5e500a102461c1809081fb13e412c408d811a01da078c2a7078d03be2108c750156028204ac4210142176201ac54506ad009e2ef8026803b1514166812d0bfe07ac1ee8d09005100661e68145000d004e2f08094801b1b7c0068193032e00d4377400d8dbe03f400680f1082203ba006c189001a004c00e80190832104423940fd8326065c36f80fd006b0b2401a4101847e0b7207fcc410b8e16ac2fa40ef81de1e4a07ec41b0ddd03e60ab83f08197050c065403788ba00da07bc31301ee06540cb80f90dbe03fc115822f05d6114a07cc7430e5608dc3b040f781f203dc04c86de81f306540c981e901ef061c36140f18a020b2c10840ef83121b7a076c1530afd03a62a28c2681c30a0c30d40d1810231b2067c5511749030e40483a7102d02e60e58c628167106c4144079846201e411540b1834205ba055c1ff0d95029e0c087f2814b047c0b540a3984a31ea050c5850b02017204fc501047500c60fb8c49045630cc018820e813b107421985870a8a309c35e8dbf00920d4204bc5e1058e170204ac41f0bb2017c2e1407b812a022c010405f89563104272805e80a315e4076402580a2009403d4045808a0bdc19084870b8d024627380ab06e500060008688811f000431d408d80021852043c0010b210216000829e810700040744081800209d203fc001011d01c6000807080f3000458a40758002076a035c0011bdd01a600080b880cf00046e440658002323a031c00103f101860008c7880bf00042e2405d8002) (ReplayFast.packedGroup 6 0x24ec05e87e8807f000406788230d02188411c855102620444084829d005a00fc05e808a807f0dec0774029803e0e7c061401f802210a2000c0dd030200343d280dd0002109c00680b1025611dc01481810a8e013c00f86cf02220a741228485012200fc02d849900f100fe21280f0800303740c0813d000200fc06e81670302017c411840b020a032c40e405f8302017c0544001807e037400081810279000600081b8822b06c46f4408783061ffa01fc08701ba06043dd8115056a045c0ac840b014e00fc4b44117881625b208ac183035d021e043840f081623da043c0dd084e06040c187bb0bea37ac296811511f6056420588f5010e238208ac0dd0306102c4714113881e1044422410d801a221a083c143014901ce120843701f201ca077c0ef126103e60b280f881eb14f407a408b81161fe2081c87307ee213a07ac54901ea021406a40f58a9214f42d280f481ff077407f82a504b903fe0a581dc81f71334269805c81eb021417640bd8bc60362025c04b030e01f40254081881e104404040b1881e102c4b5405b858a151c2e384fb09ea064c1fe805d017a016c2d7404b81620604025841101a7103c43d404b815602c40c080d300950376208840b10dd034e20880d301af103443440d3881608dc43781691081012e05881810822216a01dc1351115001e2a58335048a0b3c2358139058a0f34003804b004e144c00e8d0900760ca435d40d1801a31aa058c0b9082502ae3ed818108222122054c241058e057c09580290c92096c29780a901a5028e0ba8926801b05f4006408d8ba6049c08983d8810f0a1c07a4081846e211203ac237108100360bd86cc800b001400682cb023a03142808c3302fa03ea002c11d000a01d400680770bc6251203ac187128d00160be800d059600140c0811d0a0201dc2ff85df12ce105c43b4005800a0474447819b056e003416580c50a0230cc03a893712c6246c05185ed07660ce203ac2b7001a01dc17785f5059603142808c3300ea240c06b82870252029409d8081082e244a040c421010101d615b800d059603142808c3300ea0ecc19c80a312c101d600682cb018a140461980748103023466c400582fa0014006811d00ee177c4ba400592e2066c08e888f001a01dc2cb82ef0bea001448c800d00ee165c17785f5000a140406280750766232a03ac2b712c2028c144892280e303946f8404d848e048c6e3400d801a061c4a2404596761ab40424031875e0c3a006c0b111f201140188935030221d44ba804d12460fdc4b780cf001901360b58971050604044b782b50f161554052865b0cba050435c81970c9604340fa81f3082e013408b8964806305f4043804512ea223c0188159119500c6447803112b2021c022897511f2248c0388289119625c40e880991bfa0bbc201813f052a146427a80fe80e3060443a82b500e225c417282d70d5e0954052865b0a1e04ec1c381150156041c14a81d7082e0174364896480e3006c3078255014a25bc32d850f0276188435c850d021a105c06d855d12ca01d41f84045810e00c44ac8071126a02c406e82d1030221d4357865b0c4208e44b78045001901c6058803112b2021c038897111f20ad4465805f0102248c09d828901490186030819109ea13ec29f808501a103761418287124612044b840b182fa223a043c1211231017e120805f0d6a0c6c09780b080bf0b1c175854f00bd0186127819100c2153428b80d080eb02ac61a81d701ba3132035c5a100e9011621083bd02de04ec66c8581008a15340d6405f8a82017c0428c630156075c035408182060a5404c81cb1bce07bc0f4847f00bf017c055808080e30bac2ef85a100e2021c14a816d010a02ac02e416d8bbe14ec63b4071889a145c038412f89ea13ec040400185d6108409785dd0a2e1454000806b09f605dc022412f859a16042c2805f008a02ac27d8000825305b448b80a312bd048611b88f88147028c0c7411d8062256207dc88f123201544b0407f859607dc61982eb0b6a03ac03f85170a2a0002063c5790c6a026430e81cb0afa07a4063811d01ca04a40104073824204bc01040318832066a006c41712c900160fb82eb0596003407d80e7000a30cc03981a3034a02140eb803082170ef4085419b830221d206bc9031236222414380d6831f1c9417882d3111105e60da802082d7184c30741538ac206820a8c36d094e0d920a5c1fd004104d611b8886825306cc042411f85860e8a07cc1fd01f10446152829704bd022e20c879c807f022c01f40338bd600ca085cdf7032903e61728ca481ef039c01040f58a4e36ca077c41910a903b620c879e81af0b6c0c740c785ca035a05ec14b017902762f4809c8173002441140b185ca02e2052c2d50161022e6108db28013002403ec1830d9901ce10a8485041d01be207840d12b901a606f807280c70b0c615405b894e0fc2029c40b1035012620b881a808b0214077400980121b32021cc250c0500f6207841110bd00d6208840b10ad005e20b879e80130b2401a842100120ef4099819b025a05ac05d819f00b5004640b83a5101d002601a8009034e0b9c63e858908420f4c03782c902be109c2fb803d002214740fb81a300ba0694085804300d100460a984ad07e1002600b8035001201140088062808b109c01a801706d219ec00480f50256))) (q (ReplayFast.packedGroup 6 0x2c0c1800103561f92000c17b001e001c000801d001a0064053400d80160b2431380bb025a00340fb801e803b00ec00780190016003420587f107c61ee2003c00700390006003800f001a002c0bd81f70592000441687a9057a102c4108183025a189c40280bb009e1fdc00fc2e5006202b4223803e800f003400582c9001e027c00380870032007c2a2812d0c4e04cc2ff83dd0176156c69b83c100f602b401f80a6803f002c006809f0d39000e0218003027a017433b4011800203f2001c0430006060c0068001084e002c04f869d008210343ef40038086060c0078011006a093400088050006003a008c001084e17d46ed800b0a021a72001c05d081a000a007c00b008602e2006c00d00861e943ed80070013015440b4007800220aa001c0231029000601485b5084e001c1758003000203ac16181f700860024008801f001e010c01387ba803f001c0018001003e05ec0128032803f000c00085b5000e0bac0758011008602e43f98021003e0da402340218d02188411c87a4801f0584211830d004203d41a98083028a05340ab800f01fd009e01480030086001c00085b505d603ac2138089031900960fb850100c601fa010c5f7017e0354184806480230b0c07c807304822d6421b81788007010c0014007808600343d2800b000e0112001c0030fc9001e00380030156003421385df005e03cc00883b716f6047c02640078042000c00680290016001c03787e506d231aa003c00b004a000c208840b000e212c0158920800f001c36640258006002c05c8411081a247c0dc895b0f3e00b406580a6800f0da400340038822010c3cf8043081e014c00180271051000e021882700861b340bd804300ae016c02f828900da002c1ba81670402027c06682c102b603cc5af8b4316e6000c21d802480db017c3d2810f0cc2196400f405f80521ffa02ec02b0015016e0148c6a80af010c022404d81be1f82025c40f0f4d00f611c814305660a0c11f803c808710440c3818110b6034c0be882f0096002c21382cb081a037443480c51862140403b8c330432212416a80770bbe21b443c804318f5012e069884b0016035c023c16901b900f616c8198800702dc00180b48017104400581830f3e061c005c40d0016011c4074027859a009a01dc40b0f45008e01d87de803b103c401400b8016011c3ff400b809a007402580470016008c2078429074204b441482cd0d92030c092831103d6032401e836d0a7e054427a80fb09b1008e16a80010d021a1c3108609183e05c409d80db0046180c3f2402380021f9c3de805700021f9c3fa85830045007600e804700890076005801d009b011c029404b8042011e0c0800b8822002c42d403182920132005c411001a31ac025803101b60b540b886290d7e188432d80011096015c301800b106e011c08280c710f1011e005810510fa377c287813e80630034213818d082200c201fc14f02b900c642d80310067104406b403181ba000402382d5081e1044425887b007e10a41d0805b10ca026c188803302a20db443c84b90512180c32f86050b4614b401883d509f6046202dc411074e21b2023c00d008d013e1418106807f1a0434386210c12307c02b813b007d012e006882e807f002c41b8583020900f60f883d68077006c40840358ffe006c41340338a8a026c0188311075e054427d811a80471f7416982370c061f3200cc1751842015a005c0751091000600080230016003400c4023830e002c0104019807602aa005c0010156001c005840f0306017a005c007000202ac01a804b081e104419381130cf204c42a581eb0d56002c00c8237007900662f38023009e21fa003c0350002003405584270032060c0c08007007d006601a8001009600cc02d84110816120402e8019005a037202ec83f108e00b41fb88388033000405582df006a012c081801900ba04ec0b786290d7e08dc051886080b70344019c033006b016c000800d006a02ac11b888b030e003401a87a480b7043401ac029006a0004055840f00b6017e0c087cf046e200a02dc029006a00040558081007900d601a805f030200a401680010156012c1ef841100b608dc41c80cb1085017e01a80290002012c055805f046e01b4065880080db00b43f4405f806a0004025805f01961f3202fc02d0f8100d62088001015600a402f8181081600d411b883e80bf00a400080ab007f102c01f82370ff900fe20587c88053061c03e4007800e00fa000c001001a00a40c08047882220ba014c001004300343d240018002003401480470a96006402e802100be02bc046815480bf04c42a5811101ce07346e2822b053a0d7202ec0991bf5011e0148181008e104441b405b90ba21340658858808f00040148181030e04c4213809900b6008401e840f008e196c310832b183d008612081cb0afa10dc049802101ca07f4060405b830e04c42a880d90a26042409b83b5022217d414e8245048606c4042807900e203da023c87b1272011c4bb404f87ee214a014c029008b103c4144029800200a400380010f7604242a88131022200a408a82cf053a060c28980d9001a109c2fa804500d900fe138818c8053000400684270052038c01f4029805210a201fc7bb000215441da81310222042414e82450362033c411802d0a261a043108239007e13d402e81cf0b96) (q (ReplayFast.packedGroup 4 0x60420d800e800700143d2817f00050016001818b0012000c3ff82b3000a20ac003879f0016209c144801b014a00dc20b8823027615740b9881a8017000c00988290bd2004c41480070f3e001441587ff0012000c00587f305060404411800d013a0122006c01310520024002882b00161fcc3ff82830202208c003879f02ae03a4024400b802620a4003800b103601ac076880e8017001c00b40058016208c00180070f3e106c41485e1000a0122005c0030ffe0024003879f0016209c20d8015082e20a43f9881b0bc2019c20980610832203a005c003001201442f287f301c21574008803d0fb50026005801d1056006441380070f3e054c3f9800d0f760564004401d800606143cf80b3000600340c587ff003a107c00c88270bc20b1c0b18c410a9e051c3ed87f30196208c21983a10516000c2f0841f09ee02840348816803b000c00680971052004e00980028033003400180591052004e0c2841b0f3d002600487da80171ffc0c58002800300040054005877a16cc20e8013032a042c20484e7012a02840478039095a3502000c0010009003600687e480230bac6c4400f800221d2006c0010312248a005c00112e5001e0c28003904a000602186cd0086000c0bd80010096001c00783f700160034053400b800204f2003c0110003) (ReplayFast.packedGroup 0 0xc0c480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22209 : (runProg 6 (evenMask 217) (s22209,get4 s22209 0) p22209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4856 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z6168 u64 64),Z1095,Z1095⟩,⟨(R u109 Z2323 109),(R Z7793 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z5193 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1412,(R Z6446 u64 64),Z1412,Z1412⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨Z386,Z5526,Z386,Z386⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6634 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2780,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z5962,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1957,Z7206,Z1957,Z1957⟩,Z3037,Z4612⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4888 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),(R Z6252 u92 92),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2420 109),Z3460⟩,⟨⟨Z190,(R Z5327 u20 20),Z190,Z190⟩,⟨(R u93 Z1491 93),(R Z6528 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2591 49),Z3821⟩,⟨⟨(R u76 Z488 76),(R (R Z5634 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1763,Z6674,Z1763,Z1763⟩,(R (R Z2838 u103 103) u120 120),Z4332⟩,⟨⟨(R Z904 u20 20),Z6014,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2030,(R Z7500 u64 64),Z2030,Z2030⟩,(R (R Z3075 u44 44) u64 64),(R Z4775 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5098 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z6362,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2505 49),Z3506⟩,⟨⟨Z286,(R (R (R Z5378 u20 20) u56 56) u120 120),Z286,Z286⟩,⟨(R u93 Z1530 93),Z6560,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2651 u20 20) u56 56),Z3886⟩,⟨⟨Z529,(R (R Z5734 u56 56) u120 120),Z529,Z529⟩,⟨Z1822,(R Z6817 u64 64),Z1822,Z1822⟩,Z2979,(R (R Z4405 u56 56) u120 120)⟩,⟨⟨Z936,Z6070,Z936,Z936⟩,⟨(R u109 Z2116 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3206,(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5147,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1357 u92 92),Z6414,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2521 113),Z3618⟩,⟨⟨(R Z321 u8 8),Z5447,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1568 29),Z6594,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2680 u120 120),(R (R (R Z4035 u8 8) u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,(R (R Z6994 u44 44) u108 108),Z1863,Z1863⟩,Z3006,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z1018,Z6118,Z1018,Z1018⟩,⟨Z2209,(R (R (R Z7714 u44 44) u92 92) u108 108),Z2209,Z2209⟩,Z3293,(R (R Z4830 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z6190 u92 92),Z1114,Z1114⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7800 u44 44) u108 108),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3339⟩,⟨⟨(R u76 Z175 76),Z5230,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1426,(R Z6498 u92 92),Z1426,Z1426⟩,(R u113 Z2557 113),Z3765⟩,⟨⟨(R u80 Z394 80),Z5531,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1734,(R (R Z6642 u44 44) u108 108),Z1734,Z1734⟩,(R Z2784 u120 120),(R Z4258 u20 20)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5986 u92 92),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1966,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1966,Z1966⟩,Z3044,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z6262,Z1193,Z1193⟩,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3465⟩,⟨⟨(R u65 Z226 65),(R (R Z5332 u20 20) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1495 93),Z6536,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2605 113),Z3847⟩,⟨⟨(R u76 Z496 76),(R Z5664 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1788,(R Z6686 u64 64),Z1788,Z1788⟩,(R u113 Z2933 113),(R Z4340 u103 103)⟩,⟨⟨Z920,(R Z6028 u64 64),Z920,Z920⟩,⟨Z2041,(R Z7530 u64 64),Z2041,Z2041⟩,Z3083,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5111 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R (R Z6376 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2509 113),Z3550⟩,⟨⟨Z291,(R (R (R Z5399 u20 20) u56 56) u120 120),Z291,Z291⟩,⟨(R u93 Z1534 93),Z6570,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2662,(R Z3992 u8 8)⟩,⟨⟨(R u76 Z541 76),(R (R Z5757 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1830,(R (R Z6849 u44 44) u108 108),Z1830,Z1830⟩,Z2987,Z4420⟩,⟨⟨(R Z960 u20 20),Z6080,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2136,(R (R Z7598 u44 44) u108 108),Z2136,Z2136⟩,Z3211,(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5161 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R (R Z6422 u44 44) u108 108),Z1369,Z1369⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨Z340,(R (R Z5469 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1593 93),(R (R Z6602 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2719 113),Z4136⟩,⟨⟨Z714,(R (R Z5847 u56 56) u120 120),Z714,Z714⟩,⟨(R Z1868 u108 108),(R Z7030 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3018,(R Z4557 u103 103)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6134,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2235,(R (R Z7741 u44 44) u108 108),Z2235,Z2235⟩,Z3302,(R Z4838 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4873 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R (R Z6206 u44 44) u108 108),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R (R Z7819 u44 44) u108 108),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3355⟩,⟨⟨Z180,(R Z5313 u20 20),Z180,Z180⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z6506 u44 44) u92 92) u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2577 49),Z3794⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1749,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1749,Z1749⟩,Z2807,(R Z4276 u20 20)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5994,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1974 u110 110),(R (R Z7313 u44 44) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3049,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5073 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),Z6272,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u80 Z2481 80),Z3493⟩,⟨⟨Z267,(R Z5343 u20 20),Z267,Z267⟩,⟨(R u93 Z1499 93),(R (R Z6544 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2615 113),Z3861⟩,⟨⟨(R u76 Z501 76),Z5679,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1812 u103 103),Z6696,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2965,Z4381⟩,⟨⟨Z924,Z6046,Z924,Z924⟩,⟨Z2071,Z7537,Z2071,Z2071⟩,(R (R Z3104 u92 92) u108 108),(R (R Z4787 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5134 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,Z6390,Z1322,Z1322⟩,(R u113 Z2513 113),Z3582⟩,⟨⟨Z295,(R (R (R Z5413 u20 20) u56 56) u120 120),Z295,Z295⟩,⟨(R u29 Z1554 29),Z6578,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2669,(R Z4010 u8 8)⟩,⟨⟨(R u76 Z547 76),Z5776,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1845,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1845,Z1845⟩,Z2991,Z4476⟩,⟨⟨Z971,Z6090,Z971,Z971⟩,⟨Z2171,(R (R Z7615 u44 44) u108 108),Z2171,Z2171⟩,Z3254,(R Z4814 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5176,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,Z6430,Z1381,Z1381⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨(R Z349 u103 103),Z5479,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6614,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2756 u56 56),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5863 u56 56) u120 120),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u109 Z1906 109),Z7091,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3028,Z4568⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z6142 u44 44) u108 108),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z7752 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3312 u120 120),(R Z4842 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4880 u8 8) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z6226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R (R Z7828 u44 44) u108 108),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3375⟩,⟨⟨(R u76 Z184 76),(R (R Z5319 u20 20) u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1487 93),(R Z6516 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2587 49),Z3811⟩,⟨⟨Z465,(R (R Z5577 u56 56) u120 120),Z465,Z465⟩,⟨Z1756,Z6658,Z1756,Z1756⟩,(R (R Z2834 u103 103) u120 120),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6004 u44 44) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1984,(R (R Z7370 u44 44) u108 108),Z1984,Z1984⟩,Z3054,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5090,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z6288,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,(R u49 Z2492 49),Z3500⟩,⟨⟨Z276,(R (R (R Z5359 u20 20) u56 56) u120 120),Z276,Z276⟩,⟨(R u29 Z1504 29),Z6552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2628,Z3880⟩,⟨⟨Z510,(R (R Z5703 u56 56) u120 120),Z510,Z510⟩,⟨(R Z1817 u103 103),(R Z6706 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2972,Z4386⟩,⟨⟨Z931,(R Z6060 u92 92),Z931,Z931⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7547 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4792 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5142,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R Z6406 u92 92),Z1353,Z1353⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨Z299,(R Z5423 u103 103),Z299,Z299⟩,⟨(R u29 Z1564 29),Z6586,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2676 u120 120),(R (R Z4018 u8 8) u103 103)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5807 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1851,(R (R Z6952 u44 44) u108 108),Z1851,Z1851⟩,Z2996,(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z984,(R Z6100 u64 64),Z984,Z984⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R (R Z7690 u44 44) u92 92) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3260,(R Z4820 u8 8)⟩⟩,⟨⟨⟨Z141,(R (R Z5187 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1408 u92 92),Z6438,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2549 113),Z3690⟩,⟨⟨Z380,(R (R Z5499 u56 56) u120 120),Z380,Z380⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6622,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2770,Z4196⟩,⟨⟨Z776,Z5954,Z776,Z776⟩,⟨Z1937,(R (R Z7138 u44 44) u108 108),Z1937,Z1937⟩,Z3032,(R Z4590 u103 103)⟩,⟨⟨(R u93 Z1076 93),Z6154,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2319 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317,(R Z4850 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4857 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),Z6170,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2324 109),(R Z7795 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1414,(R Z6448 u64 64),Z1414,Z1414⟩,(R u113 Z2554 113),Z3762⟩,⟨⟨(R u80 Z388 80),Z5527,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1712,(R (R Z6636 u44 44) u108 108),Z1712,Z1712⟩,(R Z2781 u120 120),Z4248⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5968,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1960,(R (R Z7208 u44 44) u108 108),Z1960,Z1960⟩,Z3038,(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4890 u8 8) u56 56) u120 120),Z35,Z35⟩,⟨(R u24 Z1158 24),Z6254,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2424 109),Z3462⟩,⟨⟨Z194,(R Z5328 u20 20),Z194,Z194⟩,⟨(R u93 Z1492 93),(R (R Z6530 u64 64) u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2602 113),Z3823⟩,⟨⟨(R u76 Z489 76),(R (R Z5643 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1765,Z6676,Z1765,Z1765⟩,(R Z2839 u103 103),Z4334⟩,⟨⟨(R Z905 u20 20),Z6016,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z2031,(R (R (R Z7515 u44 44) u92 92) u108 108),Z2031,Z2031⟩,(R (R Z3078 u44 44) u64 64),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z6366,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2506 113),Z3545⟩,⟨⟨Z287,(R (R (R Z5386 u20 20) u56 56) u120 120),Z287,Z287⟩,⟨(R u93 Z1531 93),Z6562,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2652 u20 20),(R (R Z3986 u8 8) u20 20)⟩,⟨⟨Z531,Z5740,Z531,Z531⟩,⟨Z1824,(R (R (R Z6832 u44 44) u92 92) u108 108),Z1824,Z1824⟩,Z2983,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z957 u20 20),(R (R Z6074 u44 44) u108 108),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2121 109),(R (R (R Z7581 u44 44) u92 92) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3207 u110 110),(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1359 u92 92),Z6416,(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2522,Z3619⟩,⟨⟨(R Z323 u8 8),Z5457,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1569 29),Z6596,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2682 49),(R (R (R Z4036 u8 8) u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5829 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1865 u108 108),(R (R Z7002 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3009,Z4548⟩,⟨⟨Z1019,Z6120,Z1019,Z1019⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,Z3294,(R Z4833 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4868 u8 8) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,Z6194,Z1127,Z1127⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z7801 u44 44) u108 108),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3351⟩,⟨⟨(R u76 Z176 76),(R (R Z5264 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z6500 u92 92),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨(R u80 Z397 80),Z5542,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1735,(R (R Z6644 u44 44) u108 108),Z1735,Z1735⟩,Z2785,(R Z4260 u20 20)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5988 u92 92),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1969,Z7307,Z1969,Z1969⟩,Z3046,(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),(R (R Z6266 u44 44) u108 108),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2469,Z3488⟩,⟨⟨(R u65 Z227 65),(R Z5333 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1496 93),Z6538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2612 113),Z3854⟩,⟨⟨(R u76 Z497 76),Z5666,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1789,(R Z6688 u64 64),Z1789,Z1789⟩,Z2942,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z921,Z6030,Z921,Z921⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z7532 u44 44) u108 108),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3089,(R (R Z4784 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5123 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,Z6378,Z1304,Z1304⟩,(R u113 Z2510 113),Z3564⟩,⟨⟨Z292,(R (R (R Z5408 u20 20) u56 56) u120 120),Z292,Z292⟩,⟨(R u93 Z1535 93),Z6572,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2663,(R Z3994 u8 8)⟩,⟨⟨(R u76 Z542 76),(R Z5762 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1831,(R (R Z6856 u44 44) u108 108),Z1831,Z1831⟩,Z2988,Z4432⟩,⟨⟨Z967,Z6082,Z967,Z967⟩,⟨(R u46 Z2153 46),(R Z7604 u64 64),(R u46 Z2153 46),(R u46 Z2153 46)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z4809 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5163,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,(R (R Z6424 u44 44) u108 108),Z1370,Z1370⟩,(R u49 Z2526 49),Z3641⟩,⟨⟨Z343,(R Z5473 u103 103),Z343,Z343⟩,⟨(R u93 Z1594 93),(R (R Z6604 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2731,Z4152⟩,⟨⟨(R Z722 u110 110),(R (R Z5848 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1869 u108 108),(R Z7035 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3021,(R Z4560 u103 103)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6136,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2236 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3303,(R Z4839 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4874 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z6210,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R (R Z7824 u44 44) u108 108),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3357⟩,⟨⟨(R u76 Z181 76),(R Z5314 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2578 49),Z3795⟩,⟨⟨(R u65 Z447 65),Z5567,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1751,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1751,Z1751⟩,(R Z2810 u56 56),(R Z4278 u20 20)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1975 u110 110),Z7314,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3050,Z4702⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5074 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z6278,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R Z2482 u108 108) u110 110),Z3495⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1501 29),Z6546,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2616 113),Z3866⟩,⟨⟨Z503,(R (R Z5694 u56 56) u120 120),Z503,Z503⟩,⟨(R Z1813 u103 103),(R Z6698 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2968,Z4382⟩,⟨⟨Z925,Z6050,Z925,Z925⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7538 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4789 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5136,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1323,Z6394,Z1323,Z1323⟩,(R u113 Z2514 113),Z3585⟩,⟨⟨Z296,(R (R (R Z5414 u20 20) u56 56) u120 120),Z296,Z296⟩,⟨(R u29 Z1555 29),Z6580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2670,(R Z4012 u8 8)⟩,⟨⟨(R u76 Z548 76),Z5787,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1847,(R Z6877 u64 64),Z1847,Z1847⟩,Z2993,Z4488⟩,⟨⟨Z972,Z6094,Z972,Z972⟩,⟨Z2182,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2182,Z2182⟩,Z3256,(R Z4816 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5177,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1383,Z6432,Z1383,Z1383⟩,(R u49 Z2530 49),Z3651⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6616,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R Z2757 u56 56),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u80 Z755 80),(R (R Z5864 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1920 u103 103),(R (R (R Z7121 u44 44) u92 92) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3029,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u29 Z1050 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2240 u108 108),(R (R (R Z7753 u44 44) u64 64) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3314 u120 120),(R (R (R Z4845 u8 8) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z6238,Z1148,Z1148⟩,⟨(R u46 (R u45 Z2339 45) 46),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3382⟩,⟨⟨(R u76 Z185 76),(R Z5320 u20 20),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1488 93),(R Z6518 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2588 49),Z3813⟩,⟨⟨Z466,Z5578,Z466,Z466⟩,⟨Z1759,Z6660,Z1759,Z1759⟩,(R Z2835 u120 120),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z883,Z6006,Z883,Z883⟩,⟨Z1987,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1987,Z1987⟩,Z3056,(R (R Z4752 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z6290 u64 64),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,(R u49 Z2494 49),Z3501⟩,⟨⟨Z281,(R Z5360 u20 20),Z281,Z281⟩,⟨(R u29 Z1505 29),Z6554,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2642,Z3881⟩,⟨⟨Z512,(R (R Z5704 u56 56) u120 120),Z512,Z512⟩,⟨Z1818,(R Z6710 u64 64),Z1818,Z1818⟩,Z2973,Z4388⟩,⟨⟨Z932,Z6062,Z932,Z932⟩,⟨(R Z2082 u120 120),(R (R Z7548 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3158,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5144 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1354 u92 92),(R Z6408 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2518 113),Z3614⟩,⟨⟨Z300,(R (R Z5427 u56 56) u120 120),Z300,Z300⟩,⟨(R u29 Z1565 29),Z6588,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2677 u120 120),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5811 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1856,(R Z6958 u64 64),Z1856,Z1856⟩,Z2998,Z4504⟩,⟨⟨Z985,Z6102,Z985,Z985⟩,⟨(R Z2187 u110 110),(R (R (R Z7698 u44 44) u92 92) u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3261,(R (R (R Z4822 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z5188 u56 56) u120 120),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1409 u92 92),Z6440,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2550 113),Z3691⟩,⟨⟨(R u80 Z381 80),(R (R Z5505 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6626 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2777,Z4216⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5956,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1940,(R Z7151 u64 64),Z1940,Z1940⟩,Z3033,Z4602⟩,⟨⟨(R u93 Z1077 93),Z6156,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2320 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318,(R (R Z4851 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4858 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1108 24),Z6178,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2325 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5213,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1417,(R Z6494 u92 92),Z1417,Z1417⟩,(R u113 Z2555 113),Z3763⟩,⟨⟨(R u80 Z390 80),(R (R Z5528 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1723,(R (R Z6638 u44 44) u108 108),Z1723,Z1723⟩,(R Z2782 u120 120),(R Z4254 u20 20)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5974,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1962,(R (R Z7250 u44 44) u108 108),Z1962,Z1962⟩,Z3042,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6258,Z1167,Z1167⟩,(R Z2433 u103 103),Z3463⟩,⟨⟨(R u1 Z195 1),(R Z5330 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),(R (R Z6532 u64 64) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2603 113),Z3824⟩,⟨⟨Z492,Z5644,Z492,Z492⟩,⟨Z1770,Z6680,Z1770,Z1770⟩,(R u49 Z2895 49),Z4336⟩,⟨⟨(R Z906 u20 20),Z6024,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2032,(R Z7520 u92 92),Z2032,Z2032⟩,Z3079,(R (R (R Z4780 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z6368,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2507 113),Z3546⟩,⟨⟨Z289,(R Z5389 u20 20),Z289,Z289⟩,⟨(R u93 Z1532 93),Z6564,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2653 u20 20) u56 56),(R (R Z3988 u8 8) u20 20)⟩,⟨⟨(R Z536 u12 12),(R (R Z5743 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1825,(R (R Z6841 u44 44) u108 108),Z1825,Z1825⟩,Z2984,(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R Z958 u20 20),(R (R Z6076 u44 44) u108 108),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3208 u110 110),(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5153 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z6418,Z1360,Z1360⟩,(R u49 Z2523 49),Z3633⟩,⟨⟨Z329,Z5464,Z329,Z329⟩,⟨(R u93 Z1590 93),(R Z6598 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),(R Z4126 u20 20)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5843 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1866 u108 108),(R Z7008 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3012,Z4553⟩,⟨⟨Z1025,(R Z6126 u92 92),Z1025,Z1025⟩,⟨Z2232,(R (R Z7734 u44 44) u108 108),Z2232,Z2232⟩,Z3296,(R (R (R Z4834 u8 8) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4869 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z6198,Z1140,Z1140⟩,⟨(R u46 (R u45 Z2331 45) 46),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3352⟩,⟨⟨(R u76 Z178 76),(R Z5269 u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z6502 u92 92),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,Z2575,Z3774⟩,⟨⟨(R Z402 u88 88),(R (R Z5547 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1736,(R (R Z6646 u44 44) u108 108),Z1736,Z1736⟩,(R Z2786 u120 120),(R Z4265 u20 20)⟩,⟨⟨(R u80 Z827 80),Z5990,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1971 u110 110),(R Z7309 u92 92),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3047,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4903 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),(R (R Z6268 u44 44) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u80 Z2470 80),Z3489⟩,⟨⟨Z244,(R (R (R Z5336 u20 20) u56 56) u120 120),Z244,Z244⟩,⟨(R u93 Z1497 93),Z6540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2613 113),Z3855⟩,⟨⟨(R u76 Z498 76),Z5669,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1800,Z6690,Z1800,Z1800⟩,Z2946,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z922,Z6034,Z922,Z922⟩,⟨Z2067,Z7535,Z2067,Z2067⟩,(R (R Z3101 u92 92) u108 108),(R (R Z4785 u8 8) u20 20)⟩⟩,⟨⟨⟨Z87,Z5127,Z87,Z87⟩,⟨Z1307,Z6382,Z1307,Z1307⟩,(R u113 Z2511 113),Z3575⟩,⟨⟨Z293,(R Z5409 u20 20),Z293,Z293⟩,⟨(R u93 Z1536 93),(R (R Z6574 u44 44) u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2664,(R Z3996 u8 8)⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1834,(R (R Z6863 u44 44) u108 108),Z1834,Z1834⟩,Z2989,Z4436⟩,⟨⟨Z968,Z6086,Z968,Z968⟩,⟨Z2156,(R (R Z7605 u44 44) u108 108),Z2156,Z2156⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,Z6426,Z1376,Z1376⟩,(R u49 Z2527 49),Z3642⟩,⟨⟨Z347,Z5474,Z347,Z347⟩,⟨(R u93 Z1595 93),Z6606,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2734,Z4164⟩,⟨⟨Z724,(R (R Z5849 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1870 u108 108),Z7082,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3023,Z4564⟩,⟨⟨(R Z1038 u88 88),Z6138,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3309,(R Z4840 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4875 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z6218,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u46 (R u45 Z2335 45) 46),(R (R Z7825 u44 44) u108 108),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3359⟩,⟨⟨(R u76 Z182 76),(R Z5317 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1485 93),(R Z6512 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2579 49),Z3799⟩,⟨⟨Z455,(R (R Z5568 u56 56) u120 120),Z455,Z455⟩,⟨Z1753,Z6654,Z1753,Z1753⟩,Z2828,(R Z4280 u20 20)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5998,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1976 u110 110),Z7318,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3051,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5079 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z6280,Z1200,Z1200⟩,(R u49 Z2490 49),Z3496⟩,⟨⟨(R Z271 u8 8),(R (R Z5355 u20 20) u103 103),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u29 Z1502 29),Z6548,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2617 113),Z3868⟩,⟨⟨Z504,(R (R Z5698 u56 56) u120 120),Z504,Z504⟩,⟨(R Z1814 u103 103),(R Z6700 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2969,Z4383⟩,⟨⟨Z926,Z6052,Z926,Z926⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7539 u44 44) u108 108),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4790 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5137,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,(R Z6398 u64 64),Z1327,Z1327⟩,(R u113 Z2515 113),Z3589⟩,⟨⟨Z297,(R Z5417 u20 20),Z297,Z297⟩,⟨(R u29 Z1556 29),Z6582,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2674,(R Z4013 u8 8)⟩,⟨⟨Z564,(R (R (R Z5792 u56 56) u103 103) u120 120),Z564,Z564⟩,⟨Z1848,(R Z6931 u64 64),Z1848,Z1848⟩,Z2994,Z4492⟩,⟨⟨Z979,Z6096,Z979,Z979⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7626 u64 64),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3258,(R Z4817 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5183 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,Z6434,Z1406,Z1406⟩,(R u49 Z2531 49),Z3684⟩,⟨⟨(R Z351 u103 103),Z5491,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1659,Z6618,Z1659,Z1659⟩,Z2768,Z4184⟩,⟨⟨(R u80 Z758 80),(R (R Z5865 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1924,(R (R Z7130 u44 44) u108 108),Z1924,Z1924⟩,Z3030,Z4584⟩,⟨⟨(R u29 Z1051 29),Z6146,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2241,(R Z7767 u64 64),Z2241,Z2241⟩,(R Z3315 u120 120),(R Z4846 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4886 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1149 24),Z6242,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2409 109),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3385⟩,⟨⟨Z186,(R (R (R Z5323 u20 20) u56 56) u120 120),Z186,Z186⟩,⟨(R u93 Z1489 93),(R Z6520 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2589 49),Z3816⟩,⟨⟨Z478,Z5608,Z478,Z478⟩,⟨Z1761,Z6662,Z1761,Z1761⟩,(R (R Z2836 u103 103) u120 120),Z4314⟩,⟨⟨Z900,Z6008,Z900,Z900⟩,⟨Z1996,Z7492,Z1996,Z1996⟩,Z3061,(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5093,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z6350,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,(R u49 Z2496 49),Z3503⟩,⟨⟨Z282,(R Z5373 u20 20),Z282,Z282⟩,⟨(R u29 Z1507 29),Z6556,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2649 u56 56),Z3883⟩,⟨⟨Z524,(R (R Z5713 u56 56) u120 120),Z524,Z524⟩,⟨Z1819,(R Z6712 u64 64),Z1819,Z1819⟩,Z2976,(R Z4390 u103 103)⟩,⟨⟨Z933,Z6066,Z933,Z933⟩,⟨(R u109 Z2110 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3195,(R (R Z4796 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5145,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1355 u92 92),Z6410,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2519 113),Z3615⟩,⟨⟨Z314,Z5434,Z314,Z314⟩,⟨(R u29 Z1566 29),Z6590,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2678,(R Z4030 u8 8)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5812 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1857,(R Z6970 u64 64),Z1857,Z1857⟩,Z2999,Z4512⟩,⟨⟨Z986,Z6106,Z986,Z986⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3263,(R Z4823 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5189 u56 56) u120 120),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1410 u92 92),Z6442,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2551 113),Z3719⟩,⟨⟨Z383,(R (R Z5517 u56 56) u120 120),Z383,Z383⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6630 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2778,(R Z4222 u103 103)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5958,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1943,(R (R Z7152 u44 44) u108 108),Z1943,Z1943⟩,Z3034,Z4604⟩,⟨⟨(R u93 Z1082 93),Z6158,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2321 109),(R (R Z7780 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319,(R Z4852 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4860 u8 8) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z6182,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2326 109),(R (R Z7798 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩,⟨⟨(R u76 Z172 76),(R (R Z5218 u56 56) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1420,(R Z6496 u92 92),Z1420,Z1420⟩,(R u113 Z2556 113),Z3764⟩,⟨⟨Z392,Z5529,Z392,Z392⟩,⟨Z1727,(R (R Z6640 u44 44) u108 108),Z1727,Z1727⟩,(R Z2783 u120 120),(R Z4256 u20 20)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5980,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1963,(R (R Z7258 u44 44) u108 108),Z1963,Z1963⟩,Z3043,Z4668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,Z6260,Z1190,Z1190⟩,Z2435,Z3464⟩,⟨⟨(R u65 Z221 65),(R Z5331 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1494 93),Z6534,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2604 113),Z3843⟩,⟨⟨Z495,(R (R Z5659 u56 56) u120 120),Z495,Z495⟩,⟨Z1787,Z6682,Z1787,Z1787⟩,(R u113 Z2921 113),(R Z4338 u103 103)⟩,⟨⟨(R Z907 u20 20),(R Z6026 u64 64),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2035,(R (R Z7524 u44 44) u108 108),Z2035,Z2035⟩,Z3080,(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5101,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R (R Z6374 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2508 113),Z3547⟩,⟨⟨Z290,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z290,Z290⟩,⟨(R u93 Z1533 93),(R Z6566 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2654 u20 20) u56 56),(R Z3990 u8 8)⟩,⟨⟨(R u76 Z539 76),Z5746,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1828,(R Z6847 u64 64),Z1828,Z1828⟩,Z2985,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R Z959 u20 20),Z6078,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2133,(R Z7596 u64 64),Z2133,Z2133⟩,(R Z3209 u110 110),(R (R Z4805 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5155,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,Z6420,Z1368,Z1368⟩,(R u49 Z2524 49),Z3635⟩,⟨⟨Z332,Z5466,Z332,Z332⟩,⟨(R u93 Z1592 93),(R Z6600 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2713 113),Z4134⟩,⟨⟨Z671,Z5846,Z671,Z671⟩,⟨Z1867,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1867,Z1867⟩,Z3015,Z4556⟩,⟨⟨Z1031,Z6130,Z1031,Z1031⟩,⟨Z2234,(R Z7740 u64 64),Z2234,Z2234⟩,Z3297,(R Z4835 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),Z6202,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z7818 u44 44) u108 108),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3353⟩,⟨⟨Z179,(R (R Z5303 u56 56) u120 120),Z179,Z179⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z6504 u92 92),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u49 Z2576 49),Z3793⟩,⟨⟨(R u1 Z408 1),(R (R Z5555 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1737,(R (R Z6648 u44 44) u108 108),Z1737,Z1737⟩,Z2787,(R Z4274 u20 20)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1972 u110 110),Z7310,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3048,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5069 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z6270,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u80 Z2471 80),Z3491⟩,⟨⟨Z255,(R Z5342 u20 20),Z255,Z255⟩,⟨(R u93 Z1498 93),(R (R Z6542 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2614 113),Z3860⟩,⟨⟨(R u76 Z499 76),Z5671,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1811,Z6694,Z1811,Z1811⟩,Z2962,Z4376⟩,⟨⟨Z923,Z6038,Z923,Z923⟩,⟨Z2069,Z7536,Z2069,Z2069⟩,(R (R Z3102 u92 92) u108 108),(R (R Z4786 u8 8) u20 20)⟩⟩,⟨⟨⟨Z88,Z5131,Z88,Z88⟩,⟨Z1321,Z6386,Z1321,Z1321⟩,(R u113 Z2512 113),Z3581⟩,⟨⟨Z294,(R (R (R Z5412 u20 20) u56 56) u120 120),Z294,Z294⟩,⟨Z1553,(R (R Z6576 u44 44) u108 108),Z1553,Z1553⟩,Z2668,(R Z4003 u8 8)⟩,⟨⟨(R u76 Z546 76),(R Z5767 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1837,(R (R Z6866 u44 44) u108 108),Z1837,Z1837⟩,Z2990,(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z969,Z6088,Z969,Z969⟩,⟨Z2170,(R (R Z7613 u44 44) u108 108),Z2170,Z2170⟩,Z3242,(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5174 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,Z6428,Z1380,Z1380⟩,(R u49 Z2528 49),Z3645⟩,⟨⟨(R Z348 u103 103),(R (R Z5477 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1606,Z6610,Z1606,Z1606⟩,Z2742,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5853 u56 56) u120 120),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u109 Z1905 109),(R (R Z7088 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3026,Z4566⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6140,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z7751 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3311 u120 120),(R (R Z4841 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z6222,Z1146,Z1146⟩,⟨(R u46 (R u45 Z2336 45) 46),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3373⟩,⟨⟨Z183,(R Z5318 u20 20),Z183,Z183⟩,⟨(R u93 Z1486 93),(R Z6514 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2586 49),Z3800⟩,⟨⟨Z459,Z5572,Z459,Z459⟩,⟨Z1755,Z6656,Z1755,Z1755⟩,Z2831,(R (R Z4284 u20 20) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6002 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1983,(R Z7369 u64 64),Z1983,Z1983⟩,Z3052,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1203 24),Z6286,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u49 Z2491 49),Z3498⟩,⟨⟨(R Z273 u8 8),(R Z5358 u20 20),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1503 29),Z6550,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2626,Z3875⟩,⟨⟨Z505,Z5699,Z505,Z505⟩,⟨Z1815,Z6702,Z1815,Z1815⟩,Z2970,Z4384⟩,⟨⟨Z930,(R Z6058 u92 92),Z930,Z930⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7546 u44 44) u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4791 u8 8) u20 20) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5141,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,(R Z6400 u64 64),Z1328,Z1328⟩,(R u113 Z2516 113),Z3591⟩,⟨⟨Z298,Z5422,Z298,Z298⟩,⟨(R u29 Z1557 29),Z6584,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2675 u120 120),(R Z4016 u8 8)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5798 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1850,Z6950,Z1850,Z1850⟩,Z2995,(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z980,(R Z6098 u64 64),Z980,Z980⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7631 u64 64),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3259,(R (R Z4818 u8 8) u103 103)⟩⟩,⟨⟨⟨Z139,Z5186,Z139,Z139⟩,⟨(R Z1407 u92 92),Z6436,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2532 49),Z3689⟩,⟨⟨(R Z352 u103 103),Z5492,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2769,Z4194⟩,⟨⟨Z768,(R (R Z5869 u56 56) u120 120),Z768,Z768⟩,⟨Z1936,(R Z7136 u64 64),Z1936,Z1936⟩,Z3031,Z4588⟩,⟨⟨(R u93 Z1070 93),Z6150,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2318 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3316 u120 120),(R Z4848 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4887 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),Z6244,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2411 109),Z3427⟩,⟨⟨(R u76 Z187 76),(R Z5324 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1490 93),(R Z6526 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2590 49),Z3818⟩,⟨⟨(R u76 Z486 76),(R (R Z5621 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1762,Z6666,Z1762,Z1762⟩,(R (R Z2837 u103 103) u120 120),Z4316⟩,⟨⟨Z901,Z6010,Z901,Z901⟩,⟨(R (R Z2001 u37 37) u47 47),(R (R Z7494 u44 44) u108 108),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,Z3067,(R (R (R Z4764 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R Z6358 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2499 49),Z3505⟩,⟨⟨Z285,(R (R Z5374 u20 20) u103 103),Z285,Z285⟩,⟨(R u93 Z1527 93),Z6558,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2650 u20 20) u56 56),Z3885⟩,⟨⟨Z525,Z5716,Z525,Z525⟩,⟨Z1821,(R Z6730 u64 64),Z1821,Z1821⟩,Z2978,(R Z4392 u103 103)⟩,⟨⟨Z934,Z6068,Z934,Z934⟩,⟨(R u109 Z2115 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3205 u110 110),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5146,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1356 u92 92),Z6412,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2520 113),Z3616⟩,⟨⟨Z320,(R (R Z5439 u56 56) u120 120),Z320,Z320⟩,⟨(R u29 Z1567 29),Z6592,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2679 u120 120),(R (R (R Z4034 u8 8) u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5823 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1860,(R (R (R Z6985 u44 44) u92 92) u108 108),Z1860,Z1860⟩,Z3005,Z4528⟩,⟨⟨Z988,Z6114,Z988,Z988⟩,⟨Z2189,(R (R (R Z7713 u44 44) u92 92) u108 108),Z2189,Z2189⟩,Z3291,(R Z4829 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5192,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1411 u92 92),Z6444,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨(R u80 Z384 80),Z5522,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6632 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2779,Z4228⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5960,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1951,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1951,Z1951⟩,Z3035,(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R u93 Z1083 93),(R Z6166 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320,(R (R (R Z4855 u8 8) u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22209 ok22209)
