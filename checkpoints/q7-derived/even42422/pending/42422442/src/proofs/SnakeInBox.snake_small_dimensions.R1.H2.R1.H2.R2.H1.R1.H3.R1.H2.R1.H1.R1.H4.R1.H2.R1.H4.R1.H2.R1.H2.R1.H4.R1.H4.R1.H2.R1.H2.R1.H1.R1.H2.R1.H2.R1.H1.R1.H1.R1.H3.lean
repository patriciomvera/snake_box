import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30795 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810727102260609040) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 7822230218754297856024) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663171) (lf 7822338321638029361206) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 936845484885409824) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652559497) (lf 864790095440904244) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709976289488437388) (lf 1008901984512376878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 138552693194836) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 114910844559501) (lf 16912769148) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 8707691939896383438856) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619))) (node (node (lf 120958896808084) (lf 864770298527350800) (lf 120958896808084) (lf 120958896808084)) (node (lf 864792845495992488) (lf 100067235512366) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054863) (lf 114358605185036) (lf 6376054863) (lf 6376054863)) (node (lf 3342663) (lf 1153055658985029712) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 774708756306296856) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 7896125303430559924288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 936856480001851424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321394720907) (lf 918839888039215168) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365801) (lf 900825489059938368) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 7674476113383164837896) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896983) (lf 1153018272770555942) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657363) (lf 783712106733486096) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 8264925065921484406828) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 8707800026287440527368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522833) (lf 129754720993336) (lf 3522833) (lf 3522833))) (node (node (lf 88253503491431971867082756) (lf 9298113855443775946768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548467) (lf 1135002771931119662) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 1044916484389994516) (lf 942147) (lf 942147)) (lf 3473751))) (node (node (node (lf 13221601413) (lf 105563585798208) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 8265105198911463276568) (lf 15772000427) (lf 15772000427)) (node (lf 126458200121538) (lf 112163608428616) (lf 126458200121538) (lf 126458200121538)) (node (lf 68726792429613) (lf 1098992666072973344) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6346382602072256233604) (lf 13422362691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524526737) (lf 1008918477186793548) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322848423588720623686) (lf 9127067656) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 206716105719864) (lf 127554489745446) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 6641530511650192507012) (lf 92368640737296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986675685277862) (lf 7527136367765052981292) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761883) (lf 747674506507845644) (lf 761883) (lf 761883)) (node (lf 3457325) (lf 8707800059272789360708) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 1008892088639291416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 7896071253637961613364) (lf 12685058205) (lf 12685058205)) (node (lf 1597603) (lf 107762072190996) (lf 1597603) (lf 1597603)) (lf 3178857))) (node (node (node (lf 79791760605864921497911300) (lf 1134999476013858856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 810742501396086828) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 9298122895628379537484) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413527748780) (lf 7231871364596804927524) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 44533509398541) (lf 639043) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 7084324435803647606824) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 91268592222216) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153060608667254972) (lf 7674737344151785357360) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 18143619751945) (lf 6715425569931664982032) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639449) (lf 116559775957036) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 7674638245168773726220) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 127556637229126) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 7895981166252251250712) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208974138999439392) (lf 1135006070466002996) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443613413) (lf 11006148640) (lf 16443613413) (lf 16443613413)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918813493921603600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7084369463003828371480) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 954863182198456374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1098975073886666784) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 918833285130903604) (lf 11476770955) (lf 11476770955)) (node (lf 11142112670088899674150) (lf 864790094971142196) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 44535388872717) (lf 262171) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 129753378816036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220755) (lf 6346364587667236257808) (lf 1220755) (lf 1220755)) (node (lf 101716973625493) (lf 112161460944936) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 7674728314962298044424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251))) (node (node (lf 53328528744465) (lf 9298023783451228373008) (lf 53328528744465) (lf 53328528744465)) (node (lf 864792845361676440) (lf 8265006131814288850990) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12986944728738600452128) (lf 129751768203276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457357) (lf 134156257230956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 109961363914776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 963875879145553984) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1071964470836232224) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 1008911880586788928) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189333009) (lf 963875883843240000) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306960662733) (lf 666607513789169672) (lf 130306960662733) (lf 130306960662733)) (node (lf 13798700558169410289718) (lf 8707691956389057855526) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670547) (lf 900805697045331984) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544570728498) (lf 7379508371979579588652) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1540282755446358086) (lf 129751499767816) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3408153) (lf 8707908139066776682552) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044026257412) (lf 138548129792016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 116558702215235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 9298167903037351002136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 15972810784) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046286980775231620) (lf 954875276826345539) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766697) (lf 117658213859406) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 1098953083653980168) (lf 44535523156041) (lf 44535523156041)) (node (lf 14020088513050675347548) (lf 1153049059096592422) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7822230220957683957892) (lf 7084324422609508073488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 8265006130714777223212) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 891789696731185164) (lf 778267) (lf 778267)) (node (lf 3457327) (lf 129755526299716) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 6641584554839210524696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 900818886755680308) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 8707800032884510294036) (lf 7852597349) (lf 7852597349)) (lf 3244397))) (node (node (node (lf 110510650499205) (lf 864785690951942188) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 954857689472204844) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 14227767374) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 8707610890496253411364) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44533509529617) (lf 14228414548) (lf 44533509529617) (lf 44533509529617)) (node (lf 16308953267) (lf 783718699374067752) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734800) (lf 1153012773199069192) (lf 123159329734800) (lf 123159329734800)) (node (lf 17181884654) (lf 8707800048277673082928) (lf 17181884654) (lf 17181884654))) (node (node (lf 10330428900450345582600) (lf 7822230214356251344912) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 123156845821996) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 9002803818478277361676) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 135253218738246) (lf 3408193) (lf 3408193))) (node (node (lf 31339370061863) (lf 7084333434206809341976) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197695665) (lf 9298113875234985246772) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1107975676205760544) (lf 16443547813) (lf 16443547813)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1008885487811190800) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 8264961083723387158552) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 936849882931986464) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 1008905279020490804) (lf 13624500363) (lf 13624500363)) (node (lf 11879702695) (lf 12080873524) (lf 11879702695) (lf 11879702695)) (node (lf 100344237589254090412032012) (lf 13959299099) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664330421) (lf 1153049058962374692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1728659) (lf 7084234350616960499728) (lf 1728659) (lf 1728659)) (node (lf 134702322458773) (lf 123156577386536) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 9002893888271801679880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 108863999754296) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 7822338300747308433424) (lf 319523) (lf 319523)) (node (lf 499739) (lf 7896125293534955274286) (lf 499739) (lf 499739)) (node (lf 1585320401323032608) (lf 1153051256375050252) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440975) (lf 9003083094431732973676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630683653) (lf 1008895936929988632) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 7896125281440327368728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 56630687948871) (lf 116561118134336) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 1044943972181000224) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 12885450816) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 918844285615964232) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 8781316786604770230280) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525703317) (lf 1008892088102420496) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639155) (lf 98967589650476) (lf 12416639155) (lf 12416639155)) (node (lf 12618104422856248672326) (lf 8781695088973470040072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227941) (lf 1153056756886061112) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063557) (lf 810733705034629144) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 138550143057966) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 96766955749396) (lf 1990887) (lf 1990887)) (lf 3408225))) (node (node (node (lf 1122313) (lf 1597596) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 864783497901375528) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 13690847308) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 1062977062656868384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1433739) (lf 13690830883) (lf 1433739) (lf 1433739)) (node (lf 7084346957107568115856) (lf 1135023664799907924) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 44535523123217) (lf 90169080578056) (lf 44535523123217) (lf 44535523123217)) (node (lf 114852565098911132447113276) (lf 7674674293757002055728) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429659283) (lf 94567664025616) (lf 14429659283) (lf 14429659283)) (node (lf 4362543159) (lf 9298059827641410191404) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1062926485121400844) (lf 1810643) (lf 1810643)) (node (lf 3391797) (lf 8781695121958818873412) (lf 3391797) (lf 3391797))) (node (node (lf 127005875314855) (lf 6420241640352802766872) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 918833285265195060) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 17181081620) (lf 7315693605) (lf 7315693605)) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 11543085091) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 1135001674567352364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 1135024762163740750) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880275) (lf 8560081973902582349860) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 1135023662652096579) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 7084360464600666636328) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 8560081958509419560968) (lf 5839167571) (lf 5839167571)) (node (lf 17249050849) (lf 129754184122416) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268876937) (lf 7084369458605781860368) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719529) (lf 7896017207143898185774) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 8707691942095406694412) (lf 16980353237) (lf 16980353237)) (node (lf 3522881) (lf 129756331606096) (lf 3522881) (lf 3522881))) (node (node (lf 57728185999399) (lf 7895990173451506008088) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906352) (lf 9298167918430513791028) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047274535) (lf 882796790993436704) (lf 7047274535) (lf 7047274535)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 1134996725959720976) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 864774696573861912) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 138550679928886) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474212521) (lf 1071957873766367264) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887652990688889487364) (lf 100060793167926) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 100066027749430) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 15838699628) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135041812513849524) (lf 7674638259462424887334) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182836929063844724740) (lf 83572547584016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 8781541966586139164680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3522827) (lf 8707800052675719594040) (lf 3522827) (lf 3522827))) (node (node (lf 1466531) (lf 9664315408) (lf 1466531) (lf 1466531)) (node (lf 516123) (lf 954858784151945262) (lf 516123) (lf 516123)) (node (lf 17181712604) (lf 828743699054985236) (lf 17181712604) (lf 17181712604)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 10201186328) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 9298122889031309770816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478797) (lf 13959299104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95118293049477) (lf 918844288233209928) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681310224) (lf 1135017067730141256) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707800064226900869260) (lf 828737101985218568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913337) (lf 8707800042780114944038) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339626117) (lf 6420223621556246741008) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577405111) (lf 7822239236948668891180) (lf 16577405111) (lf 16577405111)) (node (lf 135254360342726) (lf 666609712812425228) (lf 135254360342726) (lf 135254360342726)) (node (lf 3162407) (lf 8781541999571487998020) (lf 3162407) (lf 3162407))) (node (node (lf 6641602578041397330052) (lf 918820096091717656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 100067638165556) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 8707691946493453205524) (lf 1925315) (lf 1925315)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 864783498371137576) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651596) (lf 1008898685977493544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 116561923440716) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 1099008059235991584) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 26939175837705) (lf 1135019264605519939) (lf 26939175837705) (lf 26939175837705)) (node (lf 864788446912512144) (lf 15033663584) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750395921) (lf 1153011673687425032) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664527037) (lf 9002839867066505691184) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1761427) (lf 7527055287578597376016) (lf 1761427) (lf 1761427)) (node (lf 35737953542185) (lf 963864884029276204) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 8781587036667273412678) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583082487970) (lf 7379472332187444281368) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 11806208975238779568176) (lf 112162266251316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 792723697592205344) (lf 15906709733) (lf 15906709733)) (lf 3424633))) (node (node (node (lf 756688309946753156) (lf 1135001672419401772) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8707709976289488486564) (lf 918829991964803118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 8265105231896812109908) (lf 13758980235) (lf 13758980235)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740197) (lf 9297969753449839362088) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 7305739390291907379208) (lf 16309199059) (lf 16309199059)) (node (lf 141304157438144) (lf 1153049059767681072) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 221195) (lf 8264961079325340647440) (lf 221195) (lf 221195)) (node (lf 106115288703129) (lf 7527091332868290822190) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353181) (lf 107761535320076) (lf 16980353181) (lf 16980353181)) (node (lf 3227973) (lf 17181573200) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128485) (lf 7084360455804573614104) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1062940778772611104) (lf 6912794663) (lf 6912794663)) (lf 107212853870608))))) (node (node (node (node (node (lf 90119) (lf 819744752043212816) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 8264952076524132401176) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728707) (lf 7896125297933001785398) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 11811553312) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 864790088998453300) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 11678220334) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 123159664394326) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852433461) (lf 8560181053094384680996) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 16912449603) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 8781478916191355863048) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7674728341350577111096) (lf 3293443) (lf 3293443))) (node (node (lf 120958896808076) (lf 7822284257551779889168) (lf 120958896808076) (lf 120958896808076)) (node (lf 864792845495992472) (lf 9297978763947629002798) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297)) (node (lf 3375437) (lf 129757942218856) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 810737553325326360) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 9298023787849274884120) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 112163071557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541313192) (lf 13153894432) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95117487743115) (lf 918839882200670272) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622125) (lf 918839887569453120) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 76974940848136) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986896951) (lf 7674674288259443916838) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516071190675) (lf 810733704497758224) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 95669054717996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 9002947931467330224136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178773) (lf 134152767569976) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044227608610) (lf 117657408552976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548459) (lf 7896161322331974303790) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1062930883167911956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 109964250284104) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 117657945423896) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 13422411848) (lf 1646665) (lf 1646665)) (node (lf 59930162339885) (lf 140751447654432) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7526974222789667537028) (lf 13423370312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783081) (lf 13691486284) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322920488879407095882) (lf 1044909887320227848) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 206715971502136) (lf 134151559610406) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 7822122132367603810436) (lf 6420241635954756255760) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 792710503452639244) (lf 778323) (lf 778323)) (node (lf 3506477) (lf 9002947964452679057476) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 10470227992) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 8781532965983954173972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625))) (node (node (node (lf 79791760605869319544422404) (lf 810742501865848876) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 819749700650844204) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 123158993305676) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999))) (node (node (lf 26940249612297) (lf 1597518) (lf 26940249612297) (lf 26940249612297)) (node (lf 12148170899) (lf 8264916056523206393896) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 8560036922513145774088) (lf 123709085524113) (lf 123709085524113)) (node (lf 1139544861982818492) (lf 108863462883376) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31338296188949) (lf 7084360451406527102992) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 9298113870836938735660) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369941) (lf 96766418878476) (lf 8389369941) (lf 8389369941)) (node (lf 3522875) (lf 129755660517446) (lf 3522875) (lf 3522875))) (node (node (lf 31338833174565) (lf 94568200896536) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557171377) (lf 7896161325630509187124) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 1044925280483049504) (lf 15906676933) (lf 15906676933)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 79170072240144) (lf 1138821) (lf 1138821)) (node (lf 101716705222823) (lf 7527091320773662916632) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 12214452278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1107982273275625504) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 900818891990171700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1007648) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706483601589) (lf 134151425392676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 6420151563962208682000) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 11274928168) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 107761266884616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3482023) (lf 8781532985775163473976) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 7527172381168909221904) (lf 53330676293657) (lf 53330676293657)) (node (lf 516157) (lf 105564793733166) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 134149814779916) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490125) (lf 135255768875116) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 918823944382414872) (lf 2483134469) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 9298059816646293913624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 12885540928) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 140750642249760) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 1008911876090257472) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622097) (lf 1008911880117026880) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510062301325) (lf 6493920521460625080328) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880279) (lf 8781478932684030279718) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 918820095554846736) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512781245968695334) (lf 7822230229749414133804) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1540295950055694418) (lf 130851011411976) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3424537) (lf 9003074058645175894072) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 756690509506084888) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 6494001592850987663380) (lf 1876163) (lf 1876163)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 123155772080195) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 16375513120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582788) (lf 1008918477656555596) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318390276241) (lf 1278030) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412365) (lf 6125057697579801018376) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050675347516) (lf 9003074048749571244070) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7822230220957885309060) (lf 7527046280379342618640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 936825693675978764) (lf 680011) (lf 680011)) (node (lf 3178801) (lf 130855037943876) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 6715371531134182948888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9298023808193998979228) (lf 7822320306140008218676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047258181) (lf 127553281785876) (lf 7047258181) (lf 7047258181)) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 954857684640227372) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 963864888726962220) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 1135023662652096590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 1153012775078117412) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436856328) (lf 14227767363) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8929043885775664726162) (lf 8264925063722461151272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329702032) (lf 6789194527430081380360) (lf 123159329702032) (lf 123159329702032)) (node (lf 2097398) (lf 9002947953457562779696) (lf 2097398) (lf 2097398))) (node (node (lf 1261038684137005076) (lf 8264952072126085890064) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 106115288719541) (lf 9298167914032467279916) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 7231952416195958210572) (lf 16980386013) (lf 16980386013)) (node (lf 3440961) (lf 17181491270) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663433) (lf 7527055291976643887128) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115490054320) (lf 8265105214304626065460) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 140748494503968) (lf 15369543845) (lf 15369543845)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 117659958689846) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047028777) (lf 12348489760) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 1135006072613863476) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 13959651408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134705544077493) (lf 9003074047650059616292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 7526956208386795044880) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 9298167911833444024360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 7674737322161552801800) (lf 134705007206597) (lf 134705007206597)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 1007677) (lf 8265060175009817395246) (lf 1007677) (lf 1007677)) (node (lf 141302345474257) (lf 738671705165398036) (lf 141302345474257) (lf 141302345474257)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 1008889885857701912) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 112160387203096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 47834057990151) (lf 9298113881832055013440) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1062958370958917664) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293082253) (lf 13087801408) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 109961632399432) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629901) (lf 738665108095631368) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577650871) (lf 108862791794726) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190661) (lf 10470162448) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 9297969755648862617644) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 1153049057083326472) (lf 14430134471) (lf 14430134471)) (node (lf 3260709) (lf 7674737355146901635140) (lf 3260709) (lf 3260709))) (node (node (lf 99517413499013) (lf 819740904289386520) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 7084369478396991160372) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 9002803822876323872788) (lf 1892547) (lf 1892547)) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 138548935098435) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926672416781) (lf 900812294920405032) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1135019264605536332) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 1071984262045827104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11678122122) (lf 13691543628) (lf 11678122122) (lf 11678122122)) (node (lf 864788446912544936) (lf 1008923974744932438) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750412305) (lf 8560027915313891016712) (lf 53331750412305) (lf 53331750412305)) (node (lf 141304224719085) (lf 101166881374256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1499289) (lf 9297933711458680799248) (lf 1499289) (lf 1499289)) (node (lf 31339772715033) (lf 7896125292435443646508) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 1098955282677235724) (lf 1810635) (lf 1810635)) (node (lf 3424565) (lf 114362497499206) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 6641602569237720039448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1153049057888632852) (lf 7852564549) (lf 7852564549)) (lf 3277175))) (node (node (node (lf 110511187435657) (lf 11544059948) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 810743600907714606) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 15033172046) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 1153018272636338212) (lf 16577880243) (lf 16577880243))) (node (node (lf 11879456909) (lf 1008923970718318659) (lf 11879456909) (lf 11879456909)) (node (lf 64324987297813) (lf 7822230227550390878248) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 9002803816279254106120) (lf 7718232147) (lf 7718232147)) (node (lf 17249050817) (lf 134152230699056) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416393365) (lf 7527091316375616405520) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 8264952088618760306734) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 8781478918390379118604) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 130855843250256) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 95667712540696) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441873584) (lf 138550545711156) (lf 140750441873584) (lf 140750441873584)) (node (lf 7449927751) (lf 936839987327189024) (lf 7449927751) (lf 7449927751)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 1134986279256612880) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 7822284261949826400280) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 109964048269376) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542600) (lf 1098979471933243424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 954863182198366262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 963870386285101110) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 630578716770140168) (lf 114912724082829) (lf 114912724082829)) (node (lf 1103514964915290292) (lf 96768163708966) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10182981059645284720658) (lf 9297843639466133225488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9002857884217955877012) (lf 783720898397323308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 9002902895471056437256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 8781587028970692018232) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1134986279256702992) (lf 1351717) (lf 1351717)) (node (lf 1007679) (lf 963865983540903982) (lf 1007679) (lf 1007679)) (node (lf 17181712592) (lf 882786895388737556) (lf 17181712592) (lf 17181712592)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 92369916756008) (lf 13221568645) (lf 13221568645)) (node (lf 3154468875) (lf 1134990677303214104) (lf 3154468875) (lf 3154468875)) (node (lf 117661167575234) (lf 123158187999296) (lf 117661167575234) (lf 117661167575234)) (node (lf 68726792478765) (lf 1044949469739221024) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479093893) (lf 109956397858883) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132547092496) (lf 112160655654988) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132620) (lf 882780298318970888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986815033) (lf 9002947947960004640806) (lf 7986815033) (lf 7986815033))) (node (node (lf 117108525670533) (lf 6641584550441164013584) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 7896026213243641315372) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 81373255860236) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 9002902928456405270596) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113757855906) (lf 85772108152856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 9297978767246163886132) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 8781478922788425629716) (lf 1925283) (lf 1925283)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 900812295390167080) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292645) (lf 11275567144) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 9298113888429124780108) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 140753863868448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361882121) (lf 116553870327875) (lf 44531361882121) (lf 44531361882121)) (node (lf 864788446778294416) (lf 1135030261869674592) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750363153) (lf 6494001586253917896712) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153060609204256988) (lf 1153022671488221232) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1761463) (lf 783705505234534416) (lf 1761463) (lf 1761463)) (node (lf 35737953542169) (lf 11543363628) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 6494001588452941152268) (lf 6510321749) (lf 6510321749)) (node (lf 3506487) (lf 9002947965552190685254) (lf 3506487) (lf 3506487))) (node (node (lf 1035927981128999074) (lf 7527046284777389129752) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 11806208975238779568160) (lf 9298077846437966217268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 828752495148040224) (lf 16443580645) (lf 16443580645)) (lf 3449251))) (node (node (node (lf 900803498022609028) (lf 11678277678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707655931444491223180) (lf 95667981238318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (node (lf 7852679253) (lf 8781478931584518651940) (lf 7852679253) (lf 7852679253))) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 7084369471799921393704) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 7674674271766769500168) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 9003074054247129382960) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 101716973658265) (lf 819750794927980590) (lf 101716973658265) (lf 101716973658265)) (node (lf 9298167940976408625308) (lf 7674737324360576057356) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3293509) (lf 8707908152260916215888) (lf 3293509) (lf 3293509))) (node (node (lf 31338833158153) (lf 7379508360984463310872) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1098969576328445984) (lf 16040927463) (lf 16040927463)) (lf 756694357259911184))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 98966247473176) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044931877552914464) (lf 16040911047) (lf 16040911047))) (node (node (lf 9814001136677395988491) (lf 900818892459933748) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 61026184060967) (lf 1135002774078980142) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 138552827412566) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 114360215797796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845489248239752) (lf 702645114417381392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447589) (lf 8265042157312772997160) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 9002839845076273135624) (lf 64327135158341) (lf 64327135158341)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651824268) (lf 8265006115321614434320) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 833265998702641304) (lf 7527136368864564609070) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555735073) (lf 9002947933666353479692) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391821) (lf 134155988795496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 864780748853870616) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 7527172385566955733016) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 9298077853035035983936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108407095464) (lf 1044942872669356064) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112709673787531) (lf 105558351306816) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 105563585888320) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 8707493781512778776584) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798679) (lf 101166210285606) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235091) (lf 819740903752515600) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579666835947558) (lf 9297942734051098345516) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1761367) (lf 1153035862943596552) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 135252279214136) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 123154966773776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1098959680723746836) (lf 1892581) (lf 1892581)) (lf 3539287))) (node (node (node (lf 13221666949) (lf 112161126056012) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 9298122867041077215256) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 116561655005256) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 15570108448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 1135017068199903304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524493969) (lf 1135019266753396812) (lf 97318524493969) (lf 97318524493969)) (node (lf 12322920488879339946054) (lf 1062924286098145288) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1024123) (lf 17181229094) (lf 1024123) (lf 1024123))) (node (node (lf 7822230220957885309074) (lf 6641602564839673528336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 828739301008474124) (lf 778315) (lf 778315)) (node (lf 3359023) (lf 1153035866970128452) (lf 3359023) (lf 3359023))) (node (node (lf 30239724216359) (lf 1134992878205894680) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 108861583835156) (lf 1876069) (lf 1876069)) (lf 3260777))) (node (node (node (lf 84122371432581) (lf 810742495423397932) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 918828892453175340) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 138552156323916) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 91270471270436) (lf 16040943791) (lf 16040943791))) (node (node (lf 44532435656713) (lf 138546787237955) (lf 44532435656713) (lf 44532435656713)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 8707610875103090622472) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001711) (lf 8560181059691454447664) (lf 17249001711) (lf 17249001711))) (node (node (lf 31337759285257) (lf 7527082309176361648144) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 8265105209906579554348) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 8560081960708442816524) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 9297933715856727310360) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 8265096207105371308084) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 1062939679260966944) (lf 15906676901) (lf 15906676901)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 954842291477438480) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 819738700300075032) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 140749299908640) (lf 15503777959) (lf 15503777959))) (node (node (lf 1400971) (lf 954862082686738484) (lf 1400971) (lf 1400971)) (node (lf 11142328850567662002218) (lf 918833290499686452) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 59928551661581) (lf 134148203479067) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461525) (lf 17181212708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 6641512492847125954576) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9298113868637915480104) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 8707745983091911983112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3547567) (lf 9002893914660080746552) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 109960827043856) (lf 53330676293649) (lf 53330676293649)) (node (lf 499763) (lf 109962840309806) (lf 499763) (lf 499763)) (node (lf 12986944728738600452128) (lf 17181016076) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359055) (lf 135256305746036) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 83568118751256) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 918817892102406168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56630687899719) (lf 1135012667535769664) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 936857579513495584) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 1008913531800387648) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605737) (lf 12886179904) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 81372987424776) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880247) (lf 9002839861568947552294) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 85771571281936) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544570728486) (lf 7896017206044386557996) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1540295949585891398) (lf 134149546344456) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3178789) (lf 1153051259327840312) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 774704908015599640) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 91269397528596) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1335452) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 774711505353801768) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 138551887888456) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 16509747232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187979) (lf 1008918473160097859) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 138548935098446) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523155985) (lf 6493992579054663139336) (lf 44535523155985) (lf 44535523155985)) (node (lf 14020088513050675216444) (lf 7231952435987167510576) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253523) (lf 774698305979777040) (lf 1253523) (lf 1253523)) (node (lf 35737953558569) (lf 9298023798844391161900) (lf 35737953558569) (lf 35737953558569)) (node (lf 679963) (lf 9395503116) (lf 679963) (lf 679963)) (node (lf 3211569) (lf 134153572876356) (lf 3211569) (lf 3211569))) (node (node (lf 100617059377319) (lf 7084306412609045069848) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 129752305074196) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 1008900885000749100) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 1008923970718318670) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662547) (lf 6789194542823244169252) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090458612408332) (lf 1135023662652096547) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1482805) (lf 95668786282536) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 7674638242969750470664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2097390) (lf 1153035865627951152) (lf 2097390) (lf 2097390))) (node (node (lf 1261038684137005064) (lf 98965710602256) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 101717107974313) (lf 138550008840236) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101304989) (lf 7674674273965792755724) (lf 15101304989) (lf 15101304989)) (node (lf 3473729) (lf 8781695123058330501190) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128487) (lf 783709903281045528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620096901296) (lf 117659824472116) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 792724797103849504) (lf 1892455) (lf 1892455)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 7379562404179991855128) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 123157516910646) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 1044936275599491104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740152582149) (lf 12080144436) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040468655) (lf 864791194482769974) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939107644646129676) (lf 15570264168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135041812513980628) (lf 6789194543922755797030) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 684626313432203280) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 138549740404776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 9002902921859335503928) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 9298077826646756917264) (lf 1368227) (lf 1368227)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 140752589652176) (lf 747678904554356756) (lf 140752589652176) (lf 140752589652176)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 9298077831044803428376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458493610) (lf 1071965570347876384) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112710479126669) (lf 1135012670153392192) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 954873082634993736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898132676) (lf 747672307484590088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1112522164304265398) (lf 8560181054193896308774) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235077) (lf 1134992877669023760) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639143) (lf 7084369473998944649260) (lf 12416639143) (lf 12416639143)) (node (lf 16577650899) (lf 9003074032256896827400) (lf 16577650899) (lf 16577650899)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861))) (node (node (lf 125906229502117) (lf 864776900563173400) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 1153018271562596372) (lf 1892515) (lf 1892515)) (lf 3473761))) (node (node (node (lf 40133315338245) (lf 783718705078321192) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403915789) (lf 918826693429919784) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896161338824648720460) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 1099005860212703264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 13690830915) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 14362574934) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395977) (lf 8707601867903835865096) (lf 53331750395977) (lf 53331750395977)) (node (lf 141304224653533) (lf 8560118009296671146032) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1761433) (lf 6715398548333900709904) (lf 1761433) (lf 1761433)) (node (lf 3825655849) (lf 112161729380396) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 6493992581253686394892) (lf 1728715) (lf 1728715)) (node (lf 3359031) (lf 8560226107782356140102) (lf 3359031) (lf 3359031))) (node (node (lf 819750800968704162) (lf 6715389545532692463640) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 35737953509409) (lf 7896125296833490157620) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 1153055654958497812) (lf 7852564517) (lf 7852564517)) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 819750800162471982) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 1135030259721961550) (lf 5302231115) (lf 5302231115)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026940557) (lf 14362001475) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 8264952085320225423400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151123) (lf 1153018270757289992) (lf 5839151123) (lf 5839151123)) (node (lf 17248821441) (lf 135251742343216) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416393353) (lf 819734302253563920) (lf 12416393353) (lf 12416393353)) (node (lf 101717107875993) (lf 98967723868206) (lf 101717107875993) (lf 101717107875993)) (node (lf 16980353229) (lf 9002839847275296391180) (lf 16980353229) (lf 16980353229)) (node (lf 3178821) (lf 134154378182736) (lf 3178821) (lf 3178821))) (node (node (lf 31339370061861) (lf 9297942723055982067736) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 11140382752) (lf 7449927719) (lf 7449927719)) (lf 734170311808974864)))) (node (node (node (node (lf 873787397950750852) (lf 89620667891736) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101716168319113) (lf 7896071238244798824472) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377182341) (lf 918839882334961728) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108541542568) (lf 140749836845088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887797121270128132100) (lf 12215148598) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071953480082866342) (lf 12215091254) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130305886871749) (lf 6493884492663606050824) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135041811574325428) (lf 8560081975002093977638) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10182981059645083369476) (lf 756690508969213968) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 7822203208151649861676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 114358336749576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260685) (lf 1153035866164822072) (lf 3260685) (lf 3260685))) (node (node (lf 29140078370853) (lf 8265096187314162008080) (lf 29140078370853) (lf 29140078370853)) (node (lf 417835) (lf 1008901980485697582) (lf 417835) (lf 417835)) (node (lf 827459) (lf 936830091722489876) (lf 827459) (lf 827459)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 98966986522676) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 116558433779736) (lf 11745468587) (lf 11745468587)) (node (lf 126457260597442) (lf 9298167925027583557696) (lf 126457260597442) (lf 126457260597442)) (node (lf 59930564993069) (lf 1062963868517138464) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112711552835717) (lf 109964249645128) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524526761) (lf 954875281658249292) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854107422429315212) (lf 891787497707929608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852597305) (lf 9076734924254977064998) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136348821) (lf 6715371526736136437776) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577388723) (lf 100067101294636) (lf 16577388723) (lf 16577388723)) (node (lf 761939) (lf 8707529812508821061644) (lf 761939) (lf 761939)) (node (lf 3326247) (lf 114362363281476) (lf 3326247) (lf 3326247))) (node (node (lf 8412490009117514285188) (lf 954848893110747160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 7527136372163099492404) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 9002839851673342902292) (lf 1990851) (lf 1990851)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 11275624488) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 1134999475544096808) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 8265105227498765598796) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930401964) (lf 6494001601647080685604) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 26940249612301) (lf 123151745400899) (lf 26940249612301) (lf 26940249612301)) (node (lf 1466419) (lf 16912711804) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 6789149491433807593480) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153060609204256956) (lf 7674728336952530599984) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 117659959230610) (lf 95667175669776) (lf 117659959230610) (lf 117659959230610)) (node (lf 4362543157) (lf 1135001672419491884) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 91268860657676) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 9076734941847163109446) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981531652258) (lf 774702704026288152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806208975238779502624) (lf 954862082686828596) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638241477) (lf 882795691481792544) (lf 15638241477) (lf 15638241477)) (lf 3506553))) (node (node (node (lf 900812294115631236) (lf 819754099167117364) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488486540) (lf 954858788983832622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 123159530176596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389566565) (lf 1153022670682914852) (lf 8389566565) (lf 8389566565))) (node (node (lf 97316510998665) (lf 1135030262339436640) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025331) (lf 8264961092519480180776) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 101164197019656) (lf 16309215443) (lf 16309215443)) (node (lf 3187075) (lf 1153051258790969392) (lf 3187075) (lf 3187075))) (node (node (lf 103364630315148) (lf 9297978747454954586128) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115288604825) (lf 7896026214343152943150) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338135) (lf 108861046964236) (lf 6510338135) (lf 6510338135)) (node (lf 3342661) (lf 8781713142954398154832) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999397) (lf 7527082313574408159256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 140748628738080) (lf 16577798375) (lf 16577798375)) (lf 774698305241579536))))) (node (node (node (node (node (lf 155659) (lf 864770297789153296) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 9297969744653746339864) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 9298077847537477845046) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1062946276330831904) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 918833290969448500) (lf 1155211) (lf 1155211)) (node (lf 61026049810471) (lf 819754098697355316) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 138553498501216) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576213) (lf 127554355527716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 6198790635077291409424) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 109962437656616) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 1153022668803866632) (lf 64327135043605) (lf 64327135043605)) (node (lf 3416479) (lf 8560172056890246201400) (lf 3416479) (lf 3416479))) (node (node (lf 35736342700049) (lf 105562780467216) (lf 35736342700049) (lf 35736342700049)) (node (lf 864792845495894168) (lf 7896071250339426730030) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348688) (lf 127552744914956) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440973) (lf 135255500439656) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 864774695835664408) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 8265042148516679974936) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 954868679756595264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 1062957271447273504) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 954868679756505152) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622121) (lf 954868684588482624) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724033677) (lf 8781280757807751200776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 8560118003799113007142) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 864776900026302480) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 127552476479496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277077) (lf 17181376568) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 9298167898639304491024) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12617924778) (lf 9298113871936450363438) (lf 12617924778) (lf 12617924778)) (node (lf 1925349) (lf 140747420729364) (lf 1925349) (lf 1925349)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 10469621827) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 123155503644696) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 9298113886230101524552) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 15838576672) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980976582794) (lf 112155421147203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783057) (lf 116558702215246) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 1071931485487104008) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 7822230218758660702340) (lf 6715389541134645952528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 7896071249239915102252) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007711) (lf 882782497342226444) (lf 1007711) (lf 1007711)) (node (lf 3440943) (lf 127556503011396) (lf 3440943) (lf 3440943))) (node (node (lf 88858040197222780681601030) (lf 6420223625954293252120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 9298023803242437673012) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (lf 3342697))) (node (node (node (lf 92918464454789) (lf 864785697394393132) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915728511141) (lf 94568469610540) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 963886874261880910) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398537) (lf 1008922871206674499) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 7084333443002902364200) (lf 12282388627) (lf 12282388627)) (node (lf 114912656949392) (lf 8781397851398063046664) (lf 114912656949392) (lf 114912656949392)) (node (lf 17181884654) (lf 114361021104176) (lf 17181884654) (lf 17181884654))) (node (node (lf 31338296188937) (lf 810727102998806544) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 8707655913298387664908) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 134153707094086) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241189) (lf 6715398552731947221016) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728433) (lf 116560312827956) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 1098968476816801824) (lf 16443547845) (lf 16443547845)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 1008895936393117712) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 7896026202248525037592) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 9298113876334496874550) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 882806686598234144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 1008905283517022260) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 98966516121652) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114947140) (lf 828759092217905179) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664461493) (lf 8707908128071660404772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1466515) (lf 6715299469142098378768) (lf 1466515) (lf 1466515)) (node (lf 103915996881045) (lf 117659019165736) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 8781532959386884407304) (lf 134704470319301) (lf 134704470319301)) (node (lf 3383707) (lf 7674737348549831868472) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 918813494055895056) (lf 303139) (lf 303139)) (node (lf 499755) (lf 918829986730311726) (lf 499755) (lf 499755)) (node (lf 1585320401457250336) (lf 1153049057351761932) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408207) (lf 17181868148) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 954846689523949592) (lf 2483200005) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 7822338305145354944536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 47833655336967) (lf 7896161332227578953792) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 13288128544) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 12886237248) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 1135012669683630144) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306960629957) (lf 8707529810309797806088) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781975) (lf 1153022670817132582) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 954848892573876240) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 8264952087519248678956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295950055694406) (lf 8707908112678497615880) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 3195173) (lf 1153055657374416952) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 783712107270357016) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 6789194534027151147028) (lf 1925351) (lf 1925351)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 1278019) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 819747501627588648) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 954875276826361932) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 2097184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1433745) (lf 1008918479804039244) (lf 1433745) (lf 1433745)) (node (lf 106114751733905) (lf 14228357204) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412361) (lf 6789140484234552836104) (lf 53331750412361) (lf 53331750412361)) (node (lf 14020088513050138345532) (lf 7305739412282139934768) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282175635) (lf 7822194185559232315408) (lf 12282175635) (lf 12282175635)) (node (lf 35737953558553) (lf 109962706092076) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1044912086343483404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244337) (lf 135253084520516) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 8264898033328603856920) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 9298059832039456702516) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 1008900880973979692) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577741) (lf 11544002604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747592) (lf 14362001486) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090458612408328) (lf 1135023665269669972) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 31339638464533) (lf 6715425583125804515368) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 96766150443016) (lf 1728595) (lf 1728595)) (node (lf 2015470) (lf 127555160834096) (lf 2015470) (lf 2015470))) (node (node (lf 10330428900450345582600) (lf 9297969740255699828752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 6715425586424339398702) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 101164465455116) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 127557308317776) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174537) (lf 7822203197156533583896) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441906360) (lf 123157382692916) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 828753594659684384) (lf 7047274567) (lf 7047274567)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 7527136356769936703512) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907571875973) (lf 9298167919530025418806) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 1062950674377408544) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217707533) (lf 1135006073083625524) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452199) (lf 918834390011314230) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 15838576667) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135041812513980596) (lf 7231916401692590342182) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 8707754990291166740488) (lf 134704470204565) (lf 134704470204565)) (node (lf 3358987) (lf 114361557975096) (lf 3358987) (lf 3358987))) (node (node (lf 1400995) (lf 954842291477528592) (lf 1400995) (lf 1400995)) (node (lf 516139) (lf 9298077843139431333934) (lf 516139) (lf 516139)) (node (lf 15101296848) (lf 792714901499150356) (lf 15101296848) (lf 15101296848)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 963853888912998424) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 117660629778496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1098987168514752544) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 1135012667535679552) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 13423050824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117504253868195217548) (lf 792708304429383688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913385) (lf 114360350015526) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136316053) (lf 6346436645261274316816) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 1153055654153191432) (lf 16577650887) (lf 16577650887)) (node (lf 3326245) (lf 8707755023276515573828) (lf 3326245) (lf 3326245))) (node (node (lf 125906229436549) (lf 900805697582202904) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 810740302842593320) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307651620) (lf 92369446354984) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 8265096220299510841420) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 140753058463776) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143082815497) (lf 13691805772) (lf 18143082815497) (lf 18143082815497)) (node (lf 864788446912544912) (lf 1135024764311535702) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388905489) (lf 8781388844198808289288) (lf 44535388905489) (lf 44535388905489)) (node (lf 141304224653501) (lf 8707691961886615994416) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1499283) (lf 7084333429808762830864) (lf 1499283) (lf 1499283)) (node (lf 3825655833) (lf 9298077842039919706156) (lf 3825655833) (lf 3825655833)) (node (lf 14765670602) (lf 6789140486433576091660) (lf 14765670602) (lf 14765670602)) (node (lf 3408183) (lf 8707800060372300988486) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707362447522) (lf 7084324427007554584600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96716463925156082222497824) (lf 8265060178308352278580) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 747687700647411744) (lf 6778560549) (lf 6778560549)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 1135001675037114412) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 864786796436258862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 16912449614) (lf 15772262603) (lf 15772262603)) (node (lf 1108019665060905138) (lf 8560118002699601379364) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 11879456905) (lf 15033720928) (lf 11879456905) (lf 11879456905)) (node (lf 93091568025198314593337364) (lf 98967321215016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 7231952413996934955016) (lf 14430150867) (lf 14430150867)) (node (lf 141304224555201) (lf 17181311024) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101165338624136) (lf 7822239221555506102288) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703145) (lf 9297969756748374245422) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832738461) (lf 1153022669072302092) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 135253889826896) (lf 3195205) (lf 3195205))) (node (node (lf 26940786647049) (lf 6715425574329711493144) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 864791189248278582) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1044926379994693664) (lf 7986798631) (lf 7986798631)) (lf 878285499884830736)))) (node (node (node (node (lf 1089541) (lf 756694357796782104) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 8265006119719660945432) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 7822338327135587500096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 891820483057057824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270329483268) (lf 918839882200645667) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1135007172125491254) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 6789032397843495747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 9002803832771928522790) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720644) (lf 774704907478728720) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 8560226073697495678984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3457297) (lf 127555697705016) (lf 3457297) (lf 3457297))) (node (node (lf 29140078338053) (lf 116557896908816) (lf 29140078338053) (lf 29140078338053)) (node (lf 94905178124558540946620442) (lf 11677581358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843843) (lf 9932374036) (lf 843843) (lf 843843)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 105564056289344) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 9298113859841822457880) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 138551351017536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429645) (lf 1071971067906097184) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552966797) (lf 13423108168) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 963882480913006668) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 936823494652723208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 206716105818168) (lf 1153035864956862502) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 117110136283269) (lf 7084306408210998558736) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577388711) (lf 9297978762848117375020) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 738667307118886924) (lf 761931) (lf 761931)) (node (lf 3391789) (lf 8560226106682844512324) (lf 3391789) (lf 3391789))) (node (node (lf 8412526037914533249156) (lf 963856092365504536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 7305793440084505690132) (lf 1990819) (lf 1990819)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 13087604776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577771) (lf 783720903631814700) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 117661435084876) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 6789149506826970382372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44532435656717) (lf 1335374) (lf 44532435656717) (lf 44532435656717)) (node (lf 3691421747) (lf 6420241649148895789096) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 7674593206973476683784) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153060609204125884) (lf 107763951239216) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1253401) (lf 9297942718657935556624) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 8265096202707324796972) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 6789194529629104635916) (lf 8389402717) (lf 8389402717)) (node (lf 3359035) (lf 1153035867104346182) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 7822194189957278826520) (lf 1384489) (lf 1384489)) (node (lf 11806208975238511067168) (lf 12080234548) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241445) (lf 891802890870751264) (lf 15638241445) (lf 15638241445)) (lf 3539321))) (node (node (node (lf 900812294652502148) (lf 819754092724666420) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709974640019669132) (lf 963865988238589998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 9298167936022699835476) (lf 1679437) (lf 1679437)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697043081) (lf 1135030259721961539) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 100066832859176) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 1153055656837546032) (lf 3219847) (lf 3219847))) (node (node (lf 120956816359564) (lf 7527136352371890192400) (lf 120956816359564) (lf 120956816359564)) (node (lf 7084382990303170461848) (lf 8264961095818015064110) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338127) (lf 8707754992490189996044) (lf 6510338127) (lf 6510338127)) (node (lf 3162439) (lf 9003074071839315427408) (lf 3162439) (lf 3162439))) (node (node (lf 57727112224777) (lf 810731501045317656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 828759092217905184) (lf 15638257863) (lf 15638257863)) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p30795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c07280e31ac11b2636286c88e031b141d986ca8cdb17ec30d427585fa0e9a0d0c5e10da6196432b81a104de1284259826504ea165c2ab83a70df219b41f582fd0d2d06862f086d30cae19647cd824b08fe19e431b90870b6216fc337908d0ab215a42b786f90d3a0ee41768fc7074e097c13183eb1f3e0d0c186836b0c3a075c8489095034237046e58db11a7636b46d485cb005a1c020d0c1a10d8632547608eef1d0e1f5c0f0870714ba1f9c3644701a12e06440f68ff9034506860d08d5d211e358a0d0c0df0052027c38d87010e621de484b8edf1cfe063c0fc81a0a12f0fd42e584510811425675b8ee71b023cf47428f6f032207b406e802d0342027c849d0110e6142466fa8e031c8a423e0f68a5aa11b165c37c83b9211719a4844c23d074d421e36985e10d2a1a5c2b783bf0b2e12dc37c85550a360c3418183eb04be0e9a842c6d30bc2127425785570cda143c34a50838cda155a840c2ef0b9a00bc0d3507f8d221b7a065c1090285031e063800b019541ce839858aa0fb1acc375507b879e412a83cc68d0d0e170a83bc3b50c8a1b3a83ac58d20e70f74838c7b70f721dba837c6f50dd6180c1de856b0dc218a40a5506d8ab6161a835c6f50dd92aae4e08187155541a62ba86e082971b7c370866b0bc2170a0a2c145001a052a833c04508414196317847ca0c7022c24d80c4a0c314d42ab4fe3857e3f8a395c7db0e5511061ff85370c12110282fced30d763bd282ec5dd083d416e0ca83350426076a289c50f0a26155a82cc60103b5415e0ca8601041e076282ac5db0c39414e17483a6a0a315bc25d504f85c20d02826c045028d412e1d783dc9e2f3c5c7b786bb1eed412612582d6a08f0f141d3504582120572821c4f70aad1c963f18724a08317ac02384228ef71eb43bd503f8fc61cba81ec66b0d6940ee1a289c8a073116c81bc5ff20691cde08583a68e0b1c1439b443b87fe10ea81ac3ff08791836302860d053940b61ff902ca06706b400e503183ba181c817c60b0ddd40b6306843ca057182c0ed5029832a0772813c4dd0b2d40962b68f98a0470f141f0478d8f1a1fcc3d75021827604a400e4125824a04d400e501f8b6e1a5a1f0c57307c140762b7851aa037043c1d3501987fe110280bc37d202b0ee416483eaa0270ffc3068440a0231f4438d500f8de6308a806cc630dea308a805cc630de23192804c7f30f191c9e3e687268f931f443e450078cd61a52802c7e30eed400e30681da8f371ebc3c9c7f30f351c2e38587928e7f1fa439f50019f421ec27ffc79b0fe61f923d1c7b90f451e7e384879e9ffb15dc7fdc3bb03050fb616183ec9ff31dec3d687349fef0ee47ec4f9b8aee3e6a7fac5790792060a7f9c68107661b327f8c6290cb13f861618fe09fdf1d4c3ed87ea9fdb1c243ac83289fd708f414e4fe98bfa186a7f3c5db0d2e16c430d46259c8a1af470946238c4616943124fe580ae32da7f1c3b907d53f861be83ea9fbf0de47ce4fdd8176060a7edc19703320e9a7ecc23d04f93f5e4c682b1169d323e1e386550dc50ea627084dd0ad2131c37886f50752323a7eac6b71c891c3e387875506513ece1e68fb296a33ebc1ed4b299f5e0f621d4cc1b16520ea455b475183560efc13b43a99f360ea45a8898d189a2ffc5a78751030e0f3415883c107ba060c0c087690936045409e87070aae31143cb84ef0ac63f4e33f850c96a30ebc1d68b5087530ea45148f9b1fa606041e08751931a31345ff8b4f179a1b141e6835105be0ac43408fbf07b21d9c3b4870f0e0e1d7c3a887e705ea1b341268541073d3f4e7cd8115025e26346268bff169e2f341e6835105be0ac434083d905ee1da47e8c7e90ea13f3e20084030aad3f36278850c9f9713c42954fc5817a06cc13f4fbd85f23f1a594cc1b1f7a22fc461898d189a054c0ab80d1145200741b38e131f8a0ce414f82b105661bbc5a78b070cca199c14c8fc9017a06b45e6827b0d0212643298e4b0aae19b42e143a995720ea41d68b289f930b847e34ab9875e2ae27e3c23d077e0e9a7e2ce031c263f0e14a8fc186721bba7dfc6c506ba1a041ec86cb1f5f3e843b44c8f9f5e323c7decc1b131a061c0a98a2893f70d9c1ae89fa9f770f040978180991f034c0438c8e9f731c3c3cd852a9f6f06ac16c4fb5936e061c4944fb1830605fc1e08146991f263460d8b8d189a2ffc0c382ab079e1b141d78351156e28a41ec8f9b030605fc3b38b4f05ae0f040b9870f04722f34647875f05be0e7a7d7c98d18362e3462682ab079e0ebc1ee87670ed61db438787090e161d54395871f01da024c7d88bff01a60d440468faf02aa31243538fb706523ed416e82df1bfe0e9c5e683bf05ad3ede5ff8b8d117e0b6458381d5038a37b27d7cfaf14513ed60aa837b18922f343538fb385be0ca27d8c15314520d9c7d7c16b022a05fc55b4fad826e05da7d5c5db0c353ea62f384248f7b1cb43b8c7e10e711c3638687708dfb1bf43de85a296533e6c59483b316a11d263e7874896533e6c0c089d9025e2ca23a2c7f30e893e9e084801c9f4b13dc28e4fa3836208c27d0c7e90fcd3e7e1bb8f9d876e0faa7cdc0bf1f330f140c14f978afe16321f0c13103010f7e2db85af02aa054c35a438b87c20e2c1ef4f9580ee05da2c8c4770969163e2c8853b0b1d3e4e1a783cd07bd) (ReplayFast.packedGroup 6 0x44c67e483868db715ac36d51298662057288cc6052031439e2b3851a8817174c20550df8076177421146218bf6188286ac3bb030119b62ee866c9f673ecc73b8e5f03da39b2863c57702fd42762b790998a3641de2aa84b69f53083414945178a2e3ea2837c4890fcd187e2ec861ea063178c2114ff3814200727eec6f507e51e062b6817e8e7b1e0439e81c89f673ecc73881e91ccd3ece0f882031cb90a4e14987f38c0e07623f4cfcf218d018e02580628fc317c484c440987ea10223edc3b521a9068631481a08fa7065481846258c4a392a3e7c3fd22611f3601a91288f7f17ec88c47b987fa439a3dbc6b721391eb60b390de8f571b1483b47a9a0de41aa3d3c5771fb91b4636286d08347063c0d141a9831e06a20d3c18f034d10361fa840c838f0d147d941918322071a21ac3f7086907260c881c88ee71b147f946cd8d8a1b32367c6c50d9d1bee3b986fa8ebb1dcc3ae47218ee61c823c5c7b90f6d1d963dc878a8e2b1d9438a47038f5a1c0a3c4c7cf0f111c7e3e7871e8ea71f6c3a947178fd21c5a1cfc7e9073d1e163f487848e331fcc38c40858fe602123aac7f30ea91d863e687d280131f8400445a38f7e168a2a7c7ab0a9d1c663d3854e8e2f1ea42a7439f8ec20e7a042c71701091bee38c808480131bec00447038e060022876c6d30bc243b282dc04f20b507060c981c0a0cb1004832508183fa4202833c3fd20cd41761fe905c8493065c12441d9832a07620ebc19503ad11f6200847c837f064c0df41bb832606ea0dec193037907560ca81d488430ff4210442787fa109a175c19905d5140620185008373064c0dc442387fa108a20fc3fd083d10fe304843ea203065c880504187fa4102647c575191d44c62538422a25f0e941a0512d89ee14e2895c14d003944a611180fd00f10a06066801c84f709ec1d18280a13307b484c51278c0a40d2892c6290cad12c62f184b0a2470b647e382da8e7b1d9439e432f865e0e9a204c02d012e102284cc191050a426284bd0970c29448603c911f8016034a815c195067e40aa19bc195066e182c0eb46618aee19823cbc7e90f2d431e841855702221402086c10d0aad145628a90c688170fd420541cb8322072a880c62d2201447630190f283bb065419f81dca1df0644877511b8c56155a21fc3ff0a6e10fa88cc2270c3d445e12985cf091a191a39cc739056d0ae60c882b8a22b180430d475f8fe61d7c1cf474b8bfa1d2a889c5b70cd1117601b807a887b0ffc2ff845d0879400e0ca900280ff05c403f5059832a4162291c03700f1147e28f85510a4510961fe8424a22315cc0bf510f8c3a44362d38668a1ef155429c474ba1ee1ad215cc1c905721ce63a5873889630ff402084b0a2170a3c1d3510986720e1a183c30705f60e9a190c1910641191e3138646a20f19cc1d350578522415a882c331074d440e14180d2896312c42115101851e097c0468248a1ff05cc1c250fd8c02187219dc33b074d43ee2fe861c83b706540ed50f9810e03cc06950f78b521872190c5f7064143d61fa8027081543ce3148668a08b05cc82250eba1d6195a3e8c245074d1dde3e88776a0b706442fc81ca8f8f180482d426d8e2a1d943e3861484bb09b412e83a6a1e31ad4301906aa1df0a140e450ed8cb243ae2db8694a1d31b5c1d350e78cd6179c2e14fa987fa3ea2872c03501e242d2840c18f210110e634a82e50d31018e0c881ef03921c44031431d87fe10e218cc31d07420c62871c4dd0d392c9e5998bc7076a2c9a599c3af07560eb459950e19c26437e0b28d9e9cb7396c86f8de303f6385286fc1ff040e376a72dccc3197207f46594da79cb637ac1798da6a1bb064c01f81b8a1b70d7c1a38359141143661b4836513f1435e08481408d3b159c2cb46998d3a16a434c4661802602a47d8465d8cc2169c32e50d58d8a159404b90770c8a0964869c7ed0e831f3c3a050d18d021a0c61950cf82fe04247d850cd9472133451950cb84720a320e0c5eb0381432619f83390459431e2888556a18b021c06050c38cd61a5a856d0ad0b2d0cce19983a6a18315b42cb50bda17a35ba560c097158142fe2f18ff0a17b362c35e8d86a1773e7c85cc109028d42de04380d2a16b021c06250b39fb60e9c33982eaa14f04442ab41298252429a0eec60b03b942c637a859aa15f034c11f808704fd42b61fe85670ad2109a855c3b907e120960c488248ec70e7c3b987628eb31f6c3ac50a987fa179c21385730a2e0602853c573030142960c38aac95572aac0c681891369428e04380c2a14313e433b505fa0be3bba7c6c197047e0072190c32103953c967c686bd1e49427e17083a6a13b1ae478f509b808a050a388c7710e211f8e3f1896f0cfe25a23f1c6810d062682397c72f0fa31f8c389474f8fa21d3a84cc6150392425e3b887c08e971f843a5477f8efe1f8438850958a1242463f587998fb61e62847c5c30ce2155a842c5830df106862f086d30cae42140d0508d8bf61872843c4d318dd36b61cf87670fe61d7a6d4c18f1ff206a26b0c3cf07b135763098b029a770f3c1ed47d98fd61afc384c7090fb132561d786ca920f157c36447e787ea10223e1c7c30fce37dc0f08de28fcf07e40f68dd68f87376470281e71bd906960c781a48dff1ddc37f87c30c291b2e36286ca8e37241c1b3893e8e0f)) (q (ReplayFast.packedGroup 6 0xcc3f3440b88160bcc8af4ff98066175c0d247e78fce3fe40d251678bae459a95cc923022e241295bc5cb0fcd4ad62529040a26b176489a92b3a1f61bba958c17100f14abe3018668a55b03fc01a807ca557079403052a98b8e07cc30a474d8e821db22e6c5cd0e9a0ada39cc2850e7243ba953c60521e54a562f1803b08c24a52952c4650c454a8e2fe86eea54325744c3929f8546254280fd01f0cb14a76849809a8b9b07e42e6529b808a435a21ac04d08694a661fe83ff08d94a5e0d98276a52b1294211472f8e5e017a136c5ef04d94a4e3f3877700c11f2e3e5877b0fcd1d3681f874c8c0318040ec507f8ae20f0c83f5291861606ea947c5e30bc21462946c7590ed54a2e3178556a51315cc0478556a50f3fd401e9260a50b062c482528382b20072940c4f70a3549fe2ae922ea4fb1a2434785c28d471a8c33d86bea4f716c42d2869aa4f311c423485ff203149de2608f558e161e8279fc58f01da1c8639087ba9a3f3cfc68f84491ea91b7e1e486dea4eb15948d186d0a47315e491c52618af24982939c12f063149c61d682a324e149962bc9264a48f04c488851d98782491a3d5c55d23b21eaa938c23904b149be2788718a4db15b42cc526b87521662934c1310a35479e1ae91e6a36f46dc91652678ada3eea932c12f24c1498e05a8ff4a4c30f240c0525f87923fd42569068a4bb02d40bf4c478d021a0c623525b8dea492a8f0c6f523c149663a2828883af182c0eb5257812605f292ac55f0ee5494e1de86f307e1494611c82a50fb5493e2b6924d8dea1662925c3b706f20fba913d2270fd5492637983eea48f04bc0be52458ce21402921c673232549061db83eea47f0714144523d816a3ff291dc2c71fbd1b4632285650da148e61e486e0a46f15943d5523587920f82919c39505ed48c608a850aa45f11d4249522d8cfe1afa915c5e10d3648a62db865aa44f1e6428652078d02481a912c2df069647ca8ffc56b078e1bc437086eb0dda192c8ff522389c248862b48596a43f02bc051801ca43b0b8418b44818e321e642408508a437178c21252198eaa485e35381c6a42b2ca4366521385be1a148f952118ac61afc8db86cca41f3ebc367520b8ad6482a906d1b3091d48262b69208a4171bc42cc5209a04a060401e80a702420072903c2df23e70ecc8f952058bce108a901c60703ad48062b68180a3f30f148fc51ff8c06052a8fec6f10b3547ee0f28e9c8fbf1c343ef51f98ada46828fbc0b302fa09f413b812d23eb17940df51f385ee1d4c3f586cca3e30ee437983f123df3fd42bc826f0dc147b60d58314a3d70ee415f83f0a3d302cc7fa51e78d061afa8f2c1c5064d478e059817ca3c301742cd51df88ea130a8eec137062d46962d491a4979719fc3408bcaa3b70ee48e451d98fde475e3c58586a3ab02dc13e51d38ac61dca869d0d304ad017602e83b9059a47227f7cfef05ed47467d08772a39f150c28451cd86360e9413c51cb89ee14628e4c6f507e1017637a805ca227158c33f86cca1e343c43019112a38f04f40c0405d80ba0edc8e2c0fb07e1470e3228adca3830edc1f8405d89c201742b586f7077a1b7c37085e10cb616e42dd87a8a37b1e6428451bb885614ba8cfc56d21a901768de8acb237a138456191bd00ba2a4454e8475237a467c27184c723762b728dfc4491ec146f637a856d0776060c08083f0a37719142b283b105be1bd41a586810da21fac3f687530f120bdc249848f022a024c3c08ab7080e2b3c8dcc5670b31467e8cf82cf0dea0fc41dd8a6ea33f138c311919ea36b18040eb519f89c6467c37a91b4a36f1c243f551b596622db434085990ace1a647c251b38eca1fba8d8c7eb0e121b0a7c4c6450cfe3e228d7c47d0aad468e3f6878909254686059818280bb03ec8d084e109c603d407c91a30dea01728d6c2772357090432b51a98a3a14648d3c045206146962db8656a3370dac7ce405da3360fc41f983b9077a0dcc1b8865d156e296c5378add1386017430986451a5d468e07a919b09c22b0a0dcc0430371468607d84e31fba0dc4311519f95ca184c5a7519d8bbe06ea8cdc56d1ff546662b68182a32f00e40de51958bf207228c9c10b05d5102e283840aa32316c4889518f807e06f28bcc5eb22f119be33782eaa31b07647e481daa317010c2f48311037d462651c84cb148d45a602084208b9b17348b451878bd6011c2135185811641928c1c249074d46063188248a2ff16dc2d3869aa2fb0f8c1d3517b82120c240a35179808e1092136c26d00c1145e02285168f9f01043e750ef8bea43ba8bbc309037d45ce1789172a2eb175c3f351738baa069a837c5d720dd45c62ef861ca2df11dc31a516d8e2207228b5c25b074d1bfe37f87e685770f5415d51698056093c0d2516780620bbc0d351658bd206fa8b1c0b70971458609b8fa4a2bf1df438281a6a2bb132c48a473d8e7a10d28adc5eb037d45661518908a2af00ec230807ca2ab17ac0de5153825e0f048a8c5770301453e14a80d28eaf0a5487c44bf8eae0ca225cc4b90aa612fa881c5f9009e1dc488181c8a29b0a6c303902885030424140514b85361fca8a4c37307d5451e13291458c5a44e28a1c58b0e2e1ec28a0c2e1062544fe12285c2a27b16bc32b513b8c6244e60448248a26f17ec87951358bb24232899c5d90c39) (ReplayFast.packedGroup 6 0x15c1a98cb8a7bb14042ab53c3a78607ec0f78dd6a78732d40f18cb2a7674ecc0f881ef19854ece6fb82071969415693880d527860b840a993b3077e0b841a086b1074e096c18a8b1120aa396a9e1d3dd182a2eb40e293c2a7bb49c458853db85fe0e9a9ecc2e3074d4f5e87990aea7ab035416c53b3877e4ecc03c53d39d5e33a40fd8e6aa7a307f46eb53b383664eca9e7c3bf036604e41895271859249c29e6c50125154f2e1ab8a1ea79300d413b53c7877e0fc20ebd20303ae1ba29e2c00d02b94f0e1aa8deea7830b247cf53bf87a64d7a9dec1d106813f965238fe516214eee05c8276a62f15cc98b4b0580ae016458253b999b2079c69953b789a203ba9dac3cd069e0f6a1cec289073a0c929d9c0370625289e5138363069e2bf2513ca11069a273a02dc05700b6289a9d8c6f91c194ebe1d2831aa75b0ebc36653ab8d661bba9d4c13706314bb61df92ed06254e9e33386eea6a3199c33293509f6f3edc13f538b95b204bc9309271a716321a3a6c74d24e1052e7e7814aa74b06c418953a383620c629d0c667205e0a729cfcfcf26c94e76348931ca73709fc3698318a73304cc189411f8cc61a7c377411b8082146a000c11f0002046a9cbc5510aaa12f29cac19926a94e4e8ec80a701724e1c00e5391891a3c0a9c7c295259d4e3612083a6a69f02fc9a7538b8d8e4d7a9c4c5ab0d290c9e03e8176850f0e741438326a70f0b8c7e353858df21baa908c67f242146ce91b91b3260d4e0e85b91d8a70306cc851537f8cf21b329bec57b0aad4dee1d39379811a034a9bbc695062d4dd61df932f074d4dce093813900394c962b79324a6e30c6486f851ea6df0d941b389cea60f15943229306a6db18a413c536b812649c29b4c47901a54c561558baca5ab16948864b7f96fe4bf43318b69175a4d5c11c8629262a0a343a4876d25aa2b648a99358a6cf0e9c1208668a6cb034400e536388de12942365361a14e05729afc6f91c9d4d761728676a6b70c5418b804303794d6660a834f148d4d5e47d88f70b854d56171801ca6a7078c3f35351877e3f1c7ed82e50b853ef67de8beea69f15dc0c253098d624c229a6c7a703021984093801ca697076c14e534787820b849a3534988ee11e412453478d621ab489f534383024d0c0c1513f9fb644fc1d3534585560ac45904b7f879e2dfa9a1c03d01894d060c18181007a42d297bc2b125ed4cfe0e282a91bd92dfe1e68b7ea67b036c6a1533b802e034a99cc3a705f209da99bc2e5074d4cd62d485a50d694cce976831aa6630e9c7ed82410b854cbe11f80d2a2d70efc17c916aa65b004c0ae532b85660aac5754fbd9f7a30ea994d2af0dd54c862748eeca5cb13a47214fbd86860ebc97286371f7a4bf41c587691f421b3c2b193209f7b18dc1d783431f7a0e2c3b48fa10d9e15946318f9b15b13ef61d78343053e0aac9888bad06da30547de83cd07b61da47d086cf0aca4ca27dec23d077e3ef413b532998c602fc56c428b873a0a2a972c6f925c94c9e16b8e0ca64b103c25a52e586864b9497e838b0ed23e841d7911326432b648e38c7ca61f023412452fd85622da2972c34325ca0e2c3b387690eaa3e8498792fd03be0db40d59320a6471bac95786eca643092c1d78443175a0f3c8898c7d0dd64c84631840f1c561f9c6f553218d3e444c63e8c15077e15943668ad90cf204f418d82dd06514c7e0d9827aa63b103c28f530fa63a4c3c56c531d98e6318c27484cd1ef14c6e1df827926330be41d352e5877e0a7c1559311175a06ac9725317827a061298acc7318c613a432284cd1dd14c4e33385c2a6230acc588530f847a0efc05f8fc7261b0be413f530b855641ea984c6ad0b854b5e2b992d6a60f025c917c4cd245d1d963228764a60b09048b75303879a2d42980c70d07b54bfe1e280bf04f94bf616c8e0ca5f719948b752f9878a02fc7ec52f7875e48dc3ed87f1072e1c341ee52f586ce0f6a8e3c3c1238d4bce1df813d017e0612978c66305154bbe1b1838aa5db0e9413f52eb85fe09fa974c27b04fe08f416c4765812e09623a1c7650e854b9e1e08180a5cb08f413c52df82aa4b7a954c5f125514b8e2ad850c8cc3002c330529f8afa3f2a8afc5d522bd4a16155929ea4ff132c93f51ef831a4a128f6c3c723dd453e1df91eca25303ec8a7506f805641ba0bcc10f225102160bc80848df705e437d52dd857a4b7210bc5e9042d45d60199174a32b013c8ca5249877a4922368c3b50da146861e291a0a38f15cc8e34fbf875e3efa792cf250d6e1aec79152bd87760f828aac3032579437e02391548dbf15e436f446388c6437a0e0c04703814b861e486e30c9e19242ab84fd0b854b7e37686eb02a6180c35a52dd8cce073c7f552dba08212c413b52d983064a1c06252d78302060c0439020a5ab0eb415883d6a4130f1490452d381664762968c0b5248d4b3e37c86eca59b0d9c1c552cb869a0e2a964c18b0b1d4b1e16683f0a58b0e941d081ab04f14b0e043801ca5830ebc889521b808a145490d52bf8aee060a257c65520d112765c68c1b05562632196c49d095e155a195c32d072a0caa93bc58109e249dc29452bd821619ba95dc10902e20572875c5e121d54a4681482c503b5457e17981a6a00b401495b4217842e4a4284bd09703911f9e2eb87e68817175c019840a8fcf))) (q (q (ReplayFast.packedGroup 6 0x3f960d893988c0f0f0c34885710dc5075e02d81d70c0e4bf44e7d2cf052a4ec2303c05b139e075c06a83b706f20ddc3038ad926ea4f241f48fe4a7934e2c1f853c7883604fc80e53b38ade12f42aa8520939f273c9af538b852a1bb29acd3592715442e1e09144939f016c1db83eb139e0b8488549cf876e016c1f582c32766273c70953b380b60edc1f5828f074e0b8c14a86ef266e3f6c0aa86b50b6616949b28ad9238e1a545c453a595b600e41895145825e45148ec5359a6b24f2a9c5d35917f14d363228c62a67f14f429546cb849a1b2a995c5df0bb60c6297ed2fd18754a8e2db85af0d69460627b9069881e4072305c60b0d693ef62158f109423065c0ca829c939f284457e8357139d357e76b8e6d04aa357a56dc313277a06f2560c4f70ade103c28c4a6d8b5e196252cc1570039270627b815c8fb700f401f83188c0f2c441578b6884df181c0ed405b83ae1f6c52c82e100b60f0c137857924c23fd418692a30dc509be02d83c303ae1f6c13780d514b20dac1b682d105c20e9c4e08d43158215d453686e30c924c3a536c1d70fb609bc06a8a5906d60db4168805b1382350c1858dd91c1a1b4c703825514d927060eb87db04de035452c836b06da0b441b793e5138232da02dc1d70fb609bc06a8a5906d60db4168836f05da016c65b80811f7a2b6c1e0937494b3075c3ed826f01aa29645afc2d71c05296652c83c30fb6075c06a83770de60b541f84a5983ae1f6c13780d514b22c1616b93b0950315bc8214a59a7ce075c3ed826f01aa0edc1bb82d51a8629648e3817d1ffa0c34184865d1c123764703825516d619fc5af4a5981aa075c3ed837705aa4fac60a8a81267e2962524ccc3196a079c659405b81aa29247de805b160a273a560cac114d92d2604691809383270402b8a5894934cac524426f84de0ddc5a4474d8e9a233a806c5792472463431486ec96ff15d4834864923191f6e06a8ad90fb642dc7fa4aeb8d4e0ca2571c3c102724e92467c3ad07b91f6e5bf86f9190e2b641e08fdb16fe0f4c0eb8bad15c62bac11c87db119e40349a2d1c7078215dc8a9934ca31f19e408a8fcc919f3f3c2bb88cea28b4ef48c7831296ff075c5bf8ad90dbe48e41e08ff5228a498418183a696ff075c9d98b4901aa4d149c582d716fe4f1c5244b7fa766075c9a280d505ae1bb4375860315b20f0495785b70b4e18c41d382e116fd4f1e1b38edaa77b0c4c2f48316a68b4ecc61d4b89878204e418c803f02f92d269a28b4917114ece56c83c107dd496692c87e4a6b70c542f2935aa7470ed4889532b80ae2c4a988d349074d4a8e8a283a696930aac1528b48a4e704cc9d151318b0240243c984c30a9614aa82acfaf07b939c635a86ee999715bc25a4aeb83ae2da2571c2a516d1289e0fe8e9c915b337466581fd19c50be69d98cb91bde07cc70a426f84de0a941548ae284df2bac1578b2083af0be456c826f03ae3f1c17d926083af09bc5138ad903ae453c47d82e3033208f415e93c9077e06ac456827684df0be41df8ad90af2075c51381ab04de3f3c7ed8e7106360e9c09c81271f1939c61df82e305f6061405c88ac84df0be41df8ad903ae289c0d59273229e0b84738931526b209bc6ff4e7183ae2b6417c83bf04de4152456c0a70039075e56c82f922620be41df8a27035639c46fe86d30c963f24347868903ae22b49c593591c3922b645688a925ba170a738c2f915b244c495182f915b215e451383bf1fb63f3c73852a3a6564f1c17c9359262a2b649308ff51bfe0c0c12e4e7185c20efc73852978bf64a8a8fdc4cd01d944c618692609ce34e34170868f24fa4c249de4dfd847a0af413c4a27944e075c6fe93c7226137f694b8dfd278e289c0eb91309cbb4c4461d4dfd83ae37f47014ccd999a39c48fd8cf0999b33340f981ff1cb9289e51393d505f23f1c56c83bf24c20c0c137c5791fea09bc37153d5944e4a5e0eb93d4a3db079c6f74a27a3da3f2406a91ed278e4a5c0eb93df144e4c446ff53df9602287c9ef8bf8a52f08f494b53c783ae4e2a9b7c4e91c014cae0eb8c3aa3db075c6fe90551bfe4e2c9b7518d8dd61bb4301814a9bfb4cac58082a91711075e1df81d705920ddc1f541d785f2075c37991ea83af0be437981d705f24f1c8f68a5883af46341b593ed07d2075c8c693ed06d637f29f6c2f90de64f1a666cccd03ce336a9e4c3bf03664eea9dfc3bf03664f228c6d24905f128461aa836914210806100820503d63a9a17cd3bf05f230ea19bcd3303f2336217cc33705f24fb415f837723194a5e1df93e5252d463611e93a12319344e2238d1285f30cdc15f8f9f05f133a66748cf503da34ca94bd29700f10be69f68337047a0afc9d08fc726360be489987c316214fb67f18336a7d70ddc1b581d4a7d301640b653e1877e04e405c817ca6eb01e49f2803702f90cde06a9375066e4f841df83a505f209dc9f3c0d5216d4f9601a8078a7c71a5418a52b3a11a4aca9f0d3bf066e4152938c03500f541561df83eb18750cde82a927104164f54105833706d60fa490186e8a7734ee46745271a0aa49c41b6836b27a949c693893e120aa035416c8dfd87d237f45d681c518294bce2b992f2a7c341549df83bf01aa2c041f4916b0dd61bb430193d6a0ab49c482a93e1067e0a4e14986eea7c349c40ea9054a7bf) (ReplayFast.packedGroup 6 0x500e1bd81371f2903260eb80c8816302c400e43098612500aa40c55f0aba2b12850c68b214151fe2af855d1329385670a8ddaa8fb2a840c68928a8f729440c6891ca8f310fc3775331877e4cc2a3bc55f0ab62b429c8d3911e3151d60ca822aa8e73d4c7b7844f1a3951c66ed82551c2d51be1538ccca39b0efc8e6546d9c8a17bc717546b8bc6107a174c6ad05d151a60998048a8cf0eb41d78a70a8cb4c243775463807201f298cc305263139de99a90069ccf15f42c54cd393960d444e648ad99a639dc73381e703fe22b273bccd3040e07c44564e67999e07cc72f4cd399a6399c0f181fb1159399e75381e519fd334e73b8e6703de334aa30d46128c6079c0ff8ce0a8c733440f98e64a8c33a1c69381e51d8147be2c191ef1556249a99ec5e70d293a761df8041008a4cca073c0e71a96036465f40e781c2039c64d4cf19c024cf465b4cdb99e23a5474e820719b533c6a308cf103e233aaa30c1f303de3b52a27c5b10a01255e0f18dd892972564151894a926f24dc4ab5403a0820c2c28f53558abe15746124b1987822b9e7ed9355074d2b7e7d7838a92af255ca01944f15c1255e58c8ae7055e255a49bcadf126d517e2d885a50d294f8e0c9819927c551760e28ea2a0ab0ebc82a93aca57f02d495f53e38b7e16b49f14b51a5820ebc5a854599ac609547375455878216dc9879336a89f0a84152893ea887157c2ae855b18b54ef61b1834f12794dde9de937692731e2c2c74937926e250c156893895bf0ac415582b315bd50ee1d683af12a550762be8526a4eb19141da9274926f0a8c1538936a8070aa41508948a7af0ed49084829831220a28d0c57323414b1e1dc92c6a67f4cfc3b951f584fa010c8fa50ffa1fe50d29acd0dd037205f2990c57902954c5633386b48bd317a434b52fd8cd6411e34b85a520793b6e76d941d17e13b6e34094429cbb15cc0c14e0d86e20ddc1754d77943e0e9a19ecad90dd61bb43018d77286a0cf472e88fb208e054c0aa814d0d6a19cc70683c117f20e0476d504795b235dca1a833d1cba411a706cfdb074e18c49ac8b48867b2b649c48d77286a1bb4375833d262a4bf43328299078a3e6c7ed83a7143e043c9f092c528aa16ac32b433d867a2b646bb86eb0dda180c06a88fb1c1a411c0aa814d07be1ad42df9455287a01ac67a80e52641411e6bb8ad9286a383461d8187148d0cf656c8d77286a1bac19e93d7262a4bf411e9046a7af2b646bb94350dd60cf40ab833902a61bb447d8edb14060f045718fdb074e18c4a2a53bb835a4eea9c4c3c91fb640326bbc0d527ae51649eb86ed0dd62b6406a8d7728060f14a278fdb11f60f7c9acd455225302e4096817c9aef4f5c37586ed0c062b6406a943b078a0af49c4935928be287c1c183a704ba38740468d772252037c78e5389a89e0f147ed900d0dda1bac3568339067a0e9c12e808d030605f4894857328ba4f3c8a7938914b1517650181471c3a00dc64f544f878a043c084825d02f950ee9eb80d52805287e19e944e9407287c5018bc2a7eb0f349fa53d78dd61bb43018ad901aa0eec1f7938b21fe0ddca1d916b27ad43fe37583bb07de0ce4376944f074e2d24164825d21fe05f2650c707194203746764c9fa8ba037c0728c9ea8bf06ac9eb4d859b0a035c691545d9ada035c67d53dfa7be0572a2dc03900f1423e7e7908ea21b17ec8865459a7160b62a2bc46d09d551569b292aea8a708b411580770c35514617882ef1b65513e087944c83630dec0d8806b0455513633982eaa8774e2c16a51e5a4c20484a1d428b838a0d5414591e4a87b15dc096943ca8970ebc1a291d328933ebc6b0524186ee49029a7c3c5269d511e0f98ea0a88b2c440ce8b68a88719fc5f2544181263fd2501c3d314050bde1d582f6a87f010c13b543d817605faa1dd28726c950e61d786cea86f045c7e6439f84720ec41cf543587760fc2a19c37d07e550c67e882f6a85f49849438146a69b321c9a68b68895f0f1c2574a03943e0d9c5015409835a5022a16c3c7074d50ae1ae838aa7eb0d149fa54238ade12f4a1184baa85309dc31485e50cad509e35386bea31b3f6c8c686e0a84b004c0695423881e13aa8c6c64b231950862d38696a83f15bc2ab849f0a4150763418c7ea81302f413b44ff8cea13fc1754bf997f250245e14bf986ba0d2c5fc42e985d20d02a0dc2df05e9506615e81cd1fd5030e009800d0185505e3428563022e47caa0ac193032a08b298ad3151875504e23a84cd098550460d680bd04f5503e01a80c2a81b4e2c7064a1f86ba0d8450f4b7f9fb62dfaa05c339070550261a88bb68bef17dc0e4540786ba0f6aa02c29505ad500e9c582d6a8030e9c5a4c29916914ffe37686eb27fb0f7c957501f8bc2407a9fdc23d1fb209e401f85df037d4fe62ed861d0b621a5a9fbc5df04f54fd60e3928d07ad4fce1e683daa7e300dc0a053ef8b4a1a5a9f6c14d05d54fae08782eaa2b7011c8ad53e78bb61a5a9efc00d00f147b613e8279007e459270ad1ed1c294f5616d8e028807100c1fe851883af00fc01e831280b7075c1e1805b1fb62b642bc9261250e049c9cf4257875a095a989c66526254e9e9e280c4a68f15e47e783c305c21f447ed868f24fa4d1c9d34259875a09629adc3c326b61b8a065c0cb15b54f2e18b804306294e6600b80110181)) (q (ReplayFast.packedGroup 6 0x11a423394ed0c3a089c11480750956542c2e0882911661be43fb83671e3917061dd83ea89573f3ca7888fb003600442de83fd23de49247cf857b02824f9c28f42098b8222e41048cff108508262dc85b30cd20a5410488b911c6137c67f87f91f9e12ac6a68e0301b23302104c8b911c6137c00885b90b6619a4141820900f211942e083ff07fa38bc7118e031c8a172c40b885f212e0acca6e8df511660dcc0ed420988ca11fc2e083ff07fa077c7178e231c063914a3685cb212e1bfc6fa803304123782471ce3929e223ec2d985ab07fe0ff426388e3118522e6a7888fb0b8254bc45c9531898e53c447d85b30b560ffc1fe88e388d2119c30e807511c554be71c85b90b6619a4a78952d819e13a239ec5f9009e1cf2a76c5b30b560ffc1fe94ed08cd54ae1d79072aa530d6c5945527889e3422a92c7af0b0d548e3c487b48f1b1e342c35521a0e20f6aa8fc4cb0b19544e0a99512a3a3161c783d1d10f6133fe2bb8fce99ef33dc7838cfea6030d7434083af0ee647cc3f883952601547600d8011078a5472a00c2eb2801547605991a1028e05f2a8dc4e91c8141fe379907eaa3316cc2d583ff07fa03e430e8466aa2f0f240c25507876e541aa8ac6690ddd544e2d985bd02aa1ad292ec6f91e5d3c062bb925c99ef33dc22784551e0154462248cc2a42b0ebc90a4b2987662ca48e9550f80e605daa86c5710a35542e2bc8fceaa134b148a7550785c20dac18b5505875e4ed2a81c4cb0f55540670982f11bc153fe9e194c291c7205c26988e2a9fb3e848e954fb844206faa7cc4e30c353fde15f8ff6a9db01dc30e54e98dea53462b4859891871704461548f8b82210a2e8c5d129a117061fe94e90b8253b4a4754f784a23fe28dfc29b01a517068df80f908861702a74c3ff07fa3cd422185b30b5653a47a984510c363d82a74c3ff237e110c07c94e88f7b1ef484045c18b82006c008801709d6139c0698569273d53a67b594e909d553d61278d88a91f523c79e84471edd523e22584451e8d46fe1fe83ff291e53b48df4da9806636a2a47c3fd07fe110c2d985ab291e186c69354f39c4638bc2248cc09ce3055473854f190a215b47e754ef8b26155aa76c4430b6616ac30d4d1388aa344a9d7c3bf03564ebc3a854eb859606ac13d54e98b263f3a69dc3671a75235e2458e26917b238c26588d6917322e426588bca2ef141c20650f58b9611548bb90f48003058c00054e782ea0572a72cde11c0607dc66054e38d224772a70c3bb25ad537e2f086d32185481628d92050a3953767228e030406384aa6dc4d5099e3142a6ccb110c26312a39cc04b03d61ce28bbc777299145b60f580d9009645b4a644aab808645da38ec1030101027e06b8161013e0004393871c92632aac8f78930a2f7010c8bd54d7a16e039aa6ac03f04d203cc85a40db8042036c03054d3a2f213748c3509783da013c84b54d184a206926acc2511ab1533e4d48645132553361dd817ca9970bfc8c95077a0ee148284bc5f1212d4fce52481ff03e6375a9e9c35127e536a62eb8da8a6cf0efc7e3936680ff00dc03f4cd9a7a607bc0f18cd8835300ac17881a8a557009495554c9809607ac03047cb891a00b43e59116a98f17cc37e54c585e23d0aa61cddb1bde079465c54c1806606a2a22d44517dd337e0f18cdea97f15542a98518a97b2d843228c58a97752ec4c684d5132552ee26d84d9188139a67348cd51a02078c6724e69a97607ec0f78e68a97739e40f28ea8a97315bc28c4da99b5210327c0ce851f020bc478e54b782060fca999c0b7059a09ea36ec3bd0db93e962b38fa4a61b0efc0d59332a51f0efc1d2930ca2374a3c88d8656a96b0ef437b83f0a3bb0b841b791dca9671f649d644838cfe159436284f10afa41b43d787b10f2e3e8428486cd0d920e442418718a96305349b254af87b652b6838858ea9570d141ec47dd8f461f728b7c64922dd52a6327868d0dc5501e1d59406a44f474c3429226a01b0f24806539d826e4e72934c57324d149ce1bd9272a5f7091497d515f805e457a970c0251d094b0e2bc92e09423284496151f7878a47daa42c3c126e64e5418d4201a90a0802a53d1bf28e651a668584511a4d3c4e1da86cc9d3306cca34468b99da079474c467785ca1a2c33b4cf9a46e252231ad02b0a71091e123863499ef33dc2238cf89e0f3c1c2248f12993b3274210548da37e342ca468d2699bb337469381ed19c152962aa85530a39528e1e186e2a943163c838838aa93f12346a5549d83c207dc66f549183265242414c18d10514e061df8279270209f2a4dc5790dc5526604683a6a92f0e94170934aa92b0034171812b15b54c5e1e09316a92732dc70281f31bd9428617290a0a917115479e4cdba6e606020f4c1e919b50ae614282b8a37f522c8df8f46a923065c13c548fa916342ca46c4471a29522e22784551e694b663ed90b49d3b410420f90670bce0c62678c5791fea021c96c4ce38bb6177c18a4cdd83d6081476042b98bea0ae2650c55d0ab62af264ec0471d391c1e1e1927d0dc5039e0738ca10e0e037c0748c9c81cf039c67842019cde3a6c0f28cee83d308040f481ed040633720f4c20119c607a467f54898aea12d2a43c3c1272a0c5c18a819326e55216a428ce103c23342a42c1f703d63992a41c193032a08c2a3ac19328e9) (q (ReplayFast.packedGroup 6 0x304ca4fc57d26114e56a4f855b272a161a286c3bb07c205546068c130a1a156c2be87b12612161ca47897b247a302ca63c4cb1809523e1dd818914260f840aa8c0d1826156c2be850d0f62523c2c3450d9f421e5c1dd83e1181a156c44e850d1832474c5dc915323b2301491b8087167a4f84895450d87760f846068155182613c4932926117720454341850ca9630f042b6919926624b9a97cc7b11f4252c497c8c190ee62ee48e38a9ca5f33054067897b03121bcc5fd836725f22a72a58cc15019e25ec0c4855f0ab62a7460c8c0d0de62feca58836725f152c6067897b291e163a97cc7b10f763f44386838b079215c4067897b053e4be41588c05167a08f41d3948705ba181c3718279177219e40cd83ab05e9527e2bf8c0aa93b1abc35585c2a0e341c42c5520f875e483c1ee5493981a302c2ad88b90f761c34a498f9b1679524e97c838b0ab6524c1b38a12a9270eb497c889d181615fc2699075079e50f493e8b80a5f30a7c15582b117022cf432a92f8a91f134c60554878c6e30542ae8c0b0afe132c2c687b10f0a3e8493f8093287252167fa8c18a8db0aac4bd5465a58230629ccc6f50dd54e562658c0aa537147494d8518a72715b42cc8c0b27262cf48d986f118314e4e9338bb9204630349b9c89d0de21bd460c8bfb075e158c34291d306ba1fac3f687990e8205540a68c131f9a045454e8feb0f022cf4421808712f60074158943d242a30141cb8764a6cb158c2cb84c709c2138c6058c0517fe11d43228407091d4d461c18e128eff15ac375814b0dd917e6340835d2965036e22980da84c7098c13983a6886b17e421a877f29914d16036801ca67707ac8775293804e114c0259292a663021c01e80108dc315ac1e4818123324a1c04380108297180c370862902954c4e31486050b854c262ad858aa5af0ebc8898faf2a094b0e278857d0a514aae84f86b49f4f18ac045847c802300447d3529980225382941c01128c949f600894b099b7004466d52278022521a90fc0112909482600893308e0f004438351ff80224e52573c01115cd2c660088b18a3cb00449b94a5980222962895c011225545b600891e4a27f004498950e180224d1284bc01126c941e60089350a0df004489f503380224e4a810c01126113fce00892d6942300445084feb802248227e7c01125853ed60089282824b00440924fb3802249f27cbc01120413e36008921e9ef700448ff428180220a0278ec0111f193a9e00890788f5300443d445c38022170a00ec011003939b61fb94c69cbf40d42d7847c8e930f3c3a4876d07b138ce07c807c9bbf00e4a7d4aa19f6a2a826c4c4f11a93158c9134cff80761082667cbf3166219145ec47778bb2196206dd06f0eee036a65ac04b25553106142802122d91c76111871c979f03fc9384bcb95de0d445784aab806e05c403d4a27988e2f2c5e749c980224a1c94148b989a63e5a428c01104fa09e404390328b9b0e941d18312816307e412785cc814b004405280b0908700440568ff28b7b16f44e6835d139116f61b0836715e116e6a6d8c4085d30044174931289ab13542658c428b6716cc2dc8d81090e35e22dcc48b091a3cf22d9cf711b1212247a445aba92616ac66181eb1bed16ae10281ed196912ce1b283ff85660e2a1fec2b1119d0bee3cc87868413157ca95401b87560d6c1ed4017a1c23302008d4f10412214437680112a161be2008c5b30b560ffc1fe82fb0772004416690ab07d61bcc00b8fcf291e12cc94c84690c3a03d400d821f04f512ce00b8011291e01d4a8c40178022210c10484010b7216ac91e865705f6004416683b907d616ac059951d299a09eca758aaa8023004417d8f9b077216e42d5801723e2034c32b82bf11723f8a255c63724fd004610486ef1f9e004499d401b8b7216ac254865680230bec1dc82090b66006c00885bd057e08f425583a706760bac0ed8751258a12cc85147f986d6413a255c2bf1fd5100e059827685f70bec42844018de61bb217dccff05f6333c274840085f70bec20085b30b5648f408182cf0ff212aa17dc403247a0eec20082090b72006c2de80170b82033c37782491cbe0e9c19c94cd05f60baa201c4031086100466780111f9e15dc72f84ed299a42ec2d985ab002201e43fc48bda77207940ff8ec88b9705e41d344038b9616ac8e385730b7a1bcc34b840283eb3ecc45e81f503f2078475348bd917a078c51348c39a92377c12a8e3290870824a8986ee8b97082437644ab999e1392200c843080233fc2e544019086230c1ff83fd080203c4234440188020ff425b84ab0971210e46183fd07fe119c42183fd07fe11a42dc85ab0cb6110c2d98011002e187403a8227018a08241fe8f3d1ee23b9c7b985cf1b011f2e7bd8f7f0d7a3c622e7c5cf0f95210e66788429cbf004400b80f50189333e104906a8d173a14a4e868a91f7158c2788117244d238e72f8e6d03d6333a45ece9503ce3b5245cc5ab003600442de823d04f20e9c98d8e0d037d22ce74881ed1cd51f9e12887e690bf12242438d50908722f447d44ab8b7216ac255865a90530f3c1ee48179c42527c71e47f98c3a4a623fbcfa10d91172e2dc85ab08020ff49cc84b7097212ae2ba86588413082467f88508413230c10494f10b7216cc255952d0cd112aea9894f111f616cc2d583ff07fa) (ReplayFast.packedGroup 6 0x54c58c881f06b6215a36cc095003203540078015055e1b64060883b1bda0b6a41dc957290d1b660ca81931a7e35040f18d44812b035404a82af1c06524c16d409580321b6404a80d50b6a16b42df819910aa41bc41d83bd10b2216e15882db1a8520ee00c83431076006436c883d90ae21842d685bf0d2e1a046a946d981aa16b400785bf002a03046f686d907920f0441e885910c2215c15886970d020b6c704483d81aa003c00a80c11bda0abc9ea46d981aa003c00a80c11bda16d42d685bf03321b641578e0320de0b4236cc0950b6a16b42df819920de215204ac01901aa003c0cb8199002a0a0c152809501821b641dd83a68db3035414182a505a2380a04acd4329260b4200cc01901aa0054069401990e6024c2d68195001e065c00c8193012a211414e8fdb1fe2054c7fa83c30dae1b640a08da71079025604a887310b616ec2d6865927161b5c7ed485b83263f0ca38483f8a2a12f204ac09510e51026410836710cd02561a18c9b032a066418f8153068220fc0c9809501260354007840900f610fc461885b04aa32cc41a8059117d216e1a185b5032a064c6f28df9198a416c39d903f22e639647d594831ca2113c42d4409832e066420483a6908b20746f2824f1c0d207612a82531bb110262218097012603540ca8193002a2074422884d07820eec443840f0882230c71382551bae37748818fb10c821dd42044fb19072225c1ad88b49c4f06540c980151bca37e471391030eea45d2443c00f003215dc7d84845908a20ac1e083bb110e0d6c450483f82a616ec2d686591fb620761e183c9077a20f440e835b107d521644b868311dd519633f888aa787196472c4c9ba786326a6f6c3bb1fb5326e43982af1c0621cc06a8ded02a6326a6f6c1df032a003c0c98dec9937326ca49948e99370abc049946506d6326ca42883ea9270f8c7ed548f83be0e226f6cded2985521e0ca81931bb637bc0f08dfea787077c06a8195001e064c9e18ded82a601e24abc1950326255c6f64c9b87a60acca3281df01aa003c03c8c9aa90b077c06a83c123b24dd464d5465812606540c9805100ae4f0ca61836f103a20841e08183012e15dc4154c9b85b632da41dc015001e065c58c80d5018206540c98d451a7e35041b6836f00f2326c0f2883aa72b01ac0d6822aa2c31a448b05393931a4dce26d84cf13314d960e6904ea5f3134c5ad52cda99e2542962c55f15b9462648c84d3147145be2c19189146540363c5875a8e4303bc390858c98332694606c4cb13312cf609b8fa495ff195497f44ab848a45ba249cb3d1816124c60a8c0d12f612ac5fd818d15fe22e42af9484967b2bfc3d88fa1167a47645dc8ff5248e4d9259ec7bb0e1a1ec47d092c5170212ac5fd8493182a30344bd818d1426403460c855f287218dc9668c0d12f62bfc2558bfb053e0ac459e83c51fb140363dd870d258a2e042558bfb09263054606897b031a2bfc44e83c9201a4be4a498367180a0e2ca43829f05623f6459e52c59816124c60a8c0d12f6134c2558bfb15fe0f3c1559373290930362498c15181615fc57f889d258a284c8ec8ff5248e2ee460c8c0d0abe474c3f7878b019a44aca1e94c6a58b124c60a9393079230642af8aff258a303498b8bb909562fec0c59111022a4c029c9caff258a397460652c589562fec2498c150316302c2bf93090f623e849629464a6cb4d9460c5373892630542558bfb075e0634a5683dca58b2bfc7fa504b89b6163a57fc493182a12ac5fd889d15fe062c0c68a1312f602b4050912a95ff412c5c080cf15fe124c60a809312f6302c2698f3e95ff412c5c08c0b0126124c60a84ab17f6227414f937312f60ac41598b3d15fe0f147cd823d180a157445c83a70f621e147d0927f0c6e4b145dc93931832474ca6453938af249848aa86e2a6e7412c0678b80a09712ac5fd904b05560a8c4bd80b31679412e9b98c05209625ec2498c15181603d407984cb1c01412e9b98c0509562fec1e780930926305444e84d9266203b4930871f18321db48255373850602d405480d2892712ac936849312f62fec44e94b117720d749ca8a13029a4dcc6069247010e0074a1e939318094e560af818726a14d968e98c0c9e430a8c6b044938926284c8fc8b3d0ada12ac5fd920b1832165c1b384e1180a197491b86451e421fb41c18789238e4d946064493a3f22cf49ca8c0d07c2491c96883c90126301460c8c0b0aca48dc32284750fda1e24249943f898e1a729cad26717724dcc9365151a3a6304e800906c93930b0c7cf450d82961baa255c50d12f648f46028c0b113a272460a94db181a0eec9ca87b10f0a3e846098c191fea1bcc04984ab2471304e44e91d3246e2ee459e80b327c20a040be450da2a21bcca6d8c0d113a272460a93950f623e8460c91d31772143406a855b077619fc78986c9167a18dc87093e1180a13642418c1302b23ed478e80a7266e0e9c85794cb02f9454644e89c9182a523c72749c9877615b48cc93310301143660594db181a0eec4e48c1327921bd43798c1518321434269848302ba301408491509393302c1dd889d01a23ed44e487a7183230148d98b3d057e08f405c943f02f9536e1dd889d1fe54e561dd889d272a53267f98c0ca98f531c2c353958a1a284c1dd889d0a064e5460287a7247a19844bd8fb50312))))) (q (q (q (ReplayFast.packedGroup 6 0x16b40c981950c3a208a41ac3b5246e19148694823917a4ee473581f31d21204e2af88b888130efc84f424d8ada003c00a818108121e020ccc8131a860a7c2d685bf1202066443188af031a061c47b884d106a15b493381531126208c34b889d10fa0f34594921511d21594923813111a6147c25385968333350c4808199075e237a0cccd431202204c14f887b11ee218c457884d0ada09340c0811503323e6c46985652602224c93391c7106a23a41b38adf2581066614f8d431026218c457824d03320b5a126c84d12021b142dd85ad0b7e064c1e083c51126208c34b8659003221cc6468de71cb222741268d3f079a36b243dc87b11bf218c457487b9a8624042af8813053e21ec1ee876f0f1622e446f487b87a6160c1e7938f10f51c061ae83af1f7e1c041ca8fee833316d42d685bf033241ba64dc3c1193545961ae9214a2bf157c9074dad85be36b2801d0df0086147a31ad0030c6943ae2ba86e2a0e306cc8ff4cb58da643aa388ccb50e223ec282dc08b093641923ecc55f0d021f643b950058792526a7f2c30b22c91d36151874c9f874b4c8fb45b989aa16e2689c03122ed17562288d12835317540d44fb180964cea3e6c03725611b863e686e09f57159c8e54fa78786538a72ac17322f5394611392a49c6f15d4a5445d78bae5302713c5db21852a762498a9c894312847d34ddf8bbe377a705c64d26090a2e1e8828a9c0b4cb49d3474d879e1d3264ed46b1939336e1e08cda9bf70eac9fa4aeb86ae2baa6fcc35702d51d961da8764850f0f441434de9878e46326ecc37b1fc9375e37784ab293936dea4e86ea9b6b0ef4286c6f30a1a10026d3c3c9191e195405f934f23164ba26cdc35d294136662698b0a9b2b1be483e4d53a16e491a454c4fb0a352096a90858a8eff1bc43bf4805878e19548ea47f58fea201441288a881c30f147ed40b181c202c2401c8731aa621323fdc7fb06ea200a64dc37b1935354e14f8d51832e064c1e28277017e52442dd85ad1a86195a201c3c508050696015929d0349353e2da85ad032a064c038822f29f2165a6a2c5d7252507e60f081f91d9121162da85ad282a2114a3a40c18b7616d40604d438f9a21326a0c34505be0bda69fc38b10fb0d741a8887c99930db49b24c9b8332064c64d4cb38ac619fca594ca98b7616d4067951499370c4c09b93e29493400473349578c6e50e2447c57f20e5211603a861a8fff223c0c687fe907322741a78834903b211440e8d508eef064c6ff8ddb04a216eca0a87771c2d207640e8d3f04a2350a407c839031623f23fac7f5030e062c4074095812a0e54a0b483185be505a3fac7f5031a20c2477c2f3199d238e2af93ac918b157c2c548c38b6a16b40ca800f032601ec45fc61b045d225e2af90549117457c6da48878af2545a0cfc8af033e204a442c87b10e60a8c457485b90b621ca43bc4e30d39218e7ed83bb109921860fa81df10b1216e480864511a521662da85ad0c39215ea42868128c91bfe22886fe849f39e476b824f1ae121564718ceb03ca3a5241ecefb1047224c3408900903f206434087fe8f5b1eb467e816319591eb63d681611b6d09663f687f10e821c3412c839707b110261e280c4862b4fcc5248df703ca378a0cfc2b110e5030606786690dd902568e98faf0035006606a85bb0b5a003c0cc8193002a006404a819f103e19e4411883d062a489c18c83c3076e03040b88d3f1a8a19646a8840904a2350c11386bd1a9d20f64498193033e540440f483b89ba4302411c0191a9a035404a819f103e19e400780150182489c4498193032a08ac007801501821f3441d8ded104520ee34085b50b5a16fc0cc8193058622d41ae8ddb20de0bcc0bd8d98904706540c982d70455207e00c80d5001e005440f882301823532411c195033e06641a085ad001e065c0cc801516320e9c1e490c2903f0054007819f01aa00646a980c1002a003c9138ded0326379c70d81970332054c1d3817b1b4a0bbc44083671045067e04a81df003216b40ca85bf063e0db46a6819f103e1a5c6fd815b107608941118e55199217c402581cb0ee21f040ca8dfb0b7616d42d690190cb238dc72c844f255120ee0c98de701aa003c00a80c1032e06641d3817b1b4a00bc70481951bf6064c6f385bb0b6a16b480c8e3720b61cec81f85d12785207e06a800f002a00646a687cd0181067e06a800f002a00646a680c1033e1f361e48fda866741c41c5419f812a0db41ba82d101aa003c00a801906e2353406080c50686065c36c819f1102225c158838b0ed61cac3e6817b1c0608941998fd51c991f3633f888b0cf24c749f48884833f0db41ba82d106e2077c0c9831f0d021a0c45a88ef05621f3440f82251fb605ec0cf8de30d6e0ce46f4419f88fe06540cf82f3195236546d0804b00b217c446281cb081e1cec8028d9a903f064c6ec82f31b2e05ec7ed47cd86ea065c0c987cd0452376470282f30d6e365c705817b06651b66431868110ed0b464118681107102564398019032e066436c809505a221641d383bd076e20f2168c019012a03541e9885a812b1b6404a80d50b6a16b40ca800f032e16fc0cc8193002a030440f8ddb107637b4168906f06822c640bd83c910ae366417990c31c3520ee6ff82b10b82216240fc0d5001e005406086d91bda21640078197002a) (ReplayFast.packedGroup 6 0x14941fa83fb07ee4b0c3ce879f0f2e1ecc28585090b0e04540b081170cf221046a383f5299a43542bb88951007021ca8393c5244e200c1bb91870a1a342a420c8410de6214a6d6c78907f60fdc6da8dad109536d64db8de71b69351e45284d30996201c78088a28a4f1bb433186eb0d3e1e241fd83f707f223742c08d470a4d379e2b186c507f60fe46eb8c890afa450a6ebc78911f136de3c488d3115536d63c483fb07ee23fc6d6c57d26121ebc6a8c7930a5133c60e2832a936f3fd442b926085f70fd41fd83f905f523f62b3924c902b159440a42fb8ac2124417d850a91ab236491e881a90a7214c465c3f507f6232a45ec47701811e26427856d0b321e244db481587f60fdc45e4789902a1e2446a4875a52e186a424d12728f120564278f9b10ea4884270881505620f4c42483f711fa380c717940528f123f691084e1109e33c4a1e8819216e1b8492388fc9a9f03341408f009a9315a493585969a8f3d542624d3f824a007420d851a91831a446474789909e1e2486084c707ea0fe48fc920b10ea240c91b86450aca48323c4c84f2182131c42488c107ea0fe440a920b1206159469f883724ce22543b987ed0f12123c24886450126409443a4d3f82be34fa6a1c3f507f6474c34290949a7f03541fa8059030e330466d8e229a0f1a041ae8565242933c641b81871029336e01d807a8f471e8c3b748fd9206234c4754849909223f426e88d5109e23843708cd9120646cc43a4cd98ada0f148128ca990ae0602646c415250121264248c8c99370e3457543d7a4660f5a646d1fd1205212634e884891630aac6b0484991624304469884898830d445a848bd917a2ad63ce8528951748dc32284958fda1e2424a48b19162493c4274a5987ee0fe426684c0936f1bd4458490186ce2d4247ec4e3102923de33f905491d3238446a84cd1029237e2b4902691af159446a48d387ea0fec33f8563212a4b02461c5631185232e33f85630a11230e1fa83fb07f21b1433f854fa37a153a45fc3b7213d02561ae8094821b125c086904c85130f440e282a9051122f61fc83fb0e2d22d68e98d490fde150c3c59308915f394466048a186a20d5c1a589f891270ebc98193ac90fb21f4449488b894a51aa442c6c705da1a0434c8e1a91030f3c155907490db1be47214765879233c23a1c2a504724c1c3a18764801f0ef42ba800e90cf219c67e81e51ce9219e0f181ef19a1218e00e8141028e029c72e4861951626dc08b8ab48a1b03c49f2400f801e143242ec00f1b69216e0078db690b3003c6eb4857801e4cc2428c00f268921360079312908b003ca4e414b801e052a3bfc00f0efd210e0078850907b003c42140a5801e0292174c00f05d1004600780109073003c94c481f801e4a0a40cc00f24f9203e0078cda9007003c90f4707801e1c1a3ffc00f211d1fee00791e48feb003c99047b9801e29623d4c00f22551dde007916c8e27003c89f46d9801e438232fc00f212d170e00790328b7f003c81045bb801e4e7a2dac00f1fe516b60078fce85a3003c7da4125801e0492162c00f1f650a060078f9684c7003c7c6424d801e3dea0cfc00f1fd5065e0078280832b003c3dc4193801e3a9a070c00f0f51030600785c2803b003c00e405f84c606f200ac5f51881003e007805f002a077c43183890182065c84f805f002a003c0ef886307120f0442640c180be218c00a800f03be0e1a00ac01500bf03040ca800f0326218200ac86300be0054457405f801e077c0608195032605d442c8ccc802b003c1568802801f03040cb8193109a37b40078403019e221400a40198abe15fc26791d0802b09342c18d43109a37b437c85ad1a8616fc42e884d049a003c00a8c9b0d2e01c40af80d5018206540c98e731d4233d477f80250096017c42b8713026240fc44540158b0637b406081970326100c2dd85ad002a038400c83c1257e197c77e82c510cd006606085ad0b7e1a5c00c8efe81c3160c6f686f880330b440c5886d116900562c18ded01824ec2007c24d0b06350c42e884d1bda03042d685bf033e003c07080150fea3f6c1e086971c12207c36c8019070620e43bb4015909a350c126819f1bda160c06093b10b5a350c2df885d109a326c34b800f049a067c2c180c1031a1ffc40c881f06ba157c90a8ed9079a1fea007c84d049a350c0cf85831bda22d406085ad001e065c2df801516321a5c43686f91dfd0936126884d0b6a37b406081970326100c06788848b6b21340cfcded1006092c0cf424d91ee2174426856d018216d42d681950326203c6a7945302e609340ba883b117d203e42e884d1bda03047ed83c1107a21146548339101d20f66a1885d109a03047ed83c1118643042d685bf0d2e16ec0608d510cb2137442d883c90e71c3497a486d8d022202415c6a71c9920860b88318901f030406785bb0b6a16fc42286691ce20e0a162c2c50316203c41086451055219e43388b50c8a2282162c8fd10da1914465419987824afa060c2c5117a066406082cf10e6217245ec0f703310b1606083e71fb503066a181990b7616d42d685bf058a03049ab884d23f2227606782d28183160c06042c58b7616d40cc82c50cd21bb437c8199113a2132060c1990df2030244ec0fb2181224e42f8d4690fb205c42f88d690f733647578e7d03ca341a439c5b503be)) (q (ReplayFast.packedGroup 6 0x4f448189b7109d0fde3da858e827b04f447a43f58afe540a09ecdd7027a0fec2af83f507f20fdc049808705a202ec05c880915161ff21fbc50b07f60fdc888880c8a170fec42b83f7101a13dc24ad28905010fde1fd88d31196201c3ca8ffd2012202c47483f687f705540ad8159107a03346d688030abe0feca66817d07820e0c24a882f111a229c1b0818b110912564698d4311050fee36383f5022a011409c869907f619fc7a643fb905e226c4468361240d04f66eb84950abe055409e8de70ee61fbc3c583fb104e062440988a487f70eec2da8853105e06242c7413d8a1604f41dd85b511d504f6362855f02aa0fec1fc88271106229c0c484f7027a4c5c45280930afe22e48a188950f620e444518fa126fe507a285c8cb0f2e1e643d887eb22260e44461857f02aa214c2c78189105912562858dd711a6153c24a835102b621fc8e3889a892b234c47c857f0b121da43b78fa10f16238c24a867909b2136c46388db158222ea2c4c3af07a61b1c9e985890d6622622c4c7892709153e2af85a10b3e167434085f906ba1dcc44986a90fd61fbc3f887610e121e2c38687c50d8612541ff84db0c29149e85b8ffc8a171e240c6818711e605544194495831a163a248d237054651221fbc3f707f215fc26042fb8dd614dc7b54185909e149c3c48d470a9e124417d8811030a48d436841858f1223340c2900911ba160452c41858af21e241fa83f90f061e5424a8185102912563c483f507f60454098850b11cd0bee2938d470a9e124424a926105f615f41fa83fb022a04c436888c90a161e5c3d888890b0d12562938d470a9e0bec2be849107ea0fe426c855d1fea024c42342fb8922202443c9261022a04c4406944105f512462c488d710021e1c24a857d1036202443c83f507f2161c3d587b109221ff240dc57d11ae0fd41fc881b114613642c387ab0f6221a4248c785078a495c248481b8afa0fec1fb818d118a23543d787b10f263e84a0e86b911c512563c388010b12235c3c48811119a1e244558db711ce15cc0c284950c8a408c437449587ea0fe424a9438830b1e240498097030a0f1443747879002162446b878907ea0fe4a668093103620444668787102b205424847878f124af43c388e690372004a6692bd0b12235c432881b1012120c43cc4cb1015206e46b881b10f2222626988c690f30fdc1fc9277118d206e2be94cd01260fd41fc881a90cb15f404983f507f60fdc1fc880d1192136455a481b89b2211a40ac4cd11b9200609781310b12200440a88c91bce2222400c12f026220044064815825e04c43c4881510ca239a40ac57d09b21e2440a84e9192116263c483f507f60fdc40d88d911fe15f42ae8589022a04c4478850b1aa21e522c4c78911fe15742be84d907ea0fe473594cd116e06342c487b10f0a124404b88791cfb0f140be4e6b8f1223fc2ae857d09b20fd41fd83f707f2024c55ac4911aa21e0a2a7c5270a9e239673892469123053c41e486b829a36b22a7c5271a8e26dc2a746d18f1239ac47385611199153e3c486d10ab214ec2a094431f76153c47f46d18da204840968dac90cb379c44846d18f120fec1fb86d111ce23c4464857d1ce205f41e2886b0a523ffc91b46d18f12219447f88cd1ce21e241fa83fb23b205f444883c50d0a21bc28490910da1219643288d907ee0fe447284cb24ed21962be83fb07ee39c48ec817d078a2ad41fa83fb0f2e3e842848685111248dc4324e71815a02843d447878f0e1e644654e6b8ab61574464454f8f12239c2a788909a8f149c6a38ded9e0250f46dac1211b5b033400e4d478a4e351c6d68837a87a20dc9234dad9b5a15f46da8ded101a454c400cde7100137b66d6857d1b6a15dc73591531f3650f4446886b076639c46f688a69ce3157c36283fb07f206341589143073241ca735cdad0afa36d42be85771f36454ca1e8e6b1bce37b44414e6b8abe1b141fd83f9031a23146a191430f7621941cc870d07f936d62bb88f11b6a206a72ed43d0aee37b641b8ffa9b6b156c1fa83fb07ee0fe447284d309821e3c38587970f6a142c2c48115031a435445b4dad8f1223fc6d6878922a650f46da88909bcf158c6a14db58f120fec1fb8819216e14a4923879d29fa239a6d6c7890b0223722a7c6c507ea0fec1fc85630d0a153a6a3c5271fea4a1c41bc0a90f51149e293883691ab0fec1fc858b11aa1ebc1c98a4987221c6247cc55f075e2352470c55f14921dca46ac3fb07f220941cc839b2285211e4238586912b0fd41fc855d09b2162c423d5230921149e2938dd7109e0fdc1fd857d0a521e7c3d9879d1f42211c0c4818b136e225445388b7100e468443492371a9e228a44ac57d112a161c41c880d247a232426588da912b15742af88d490a7134c47048479bae0fdc1fd857d0a521e7c3d9858f0b16157c2ae8527109e211c4db88d91a9e206c26988e4908f26dc47848418ae2217240ac6c51029200e14091108a4f36b4420880307ee0fec375869f0a5a1e8438586ed0cc6211c293484b822a3c02423c3f707f215f40c584c51149200e1fb83fb0dd61a7c29687a10e161e743cb86ed0cc6140c29283f507f2212c2be855b098a142c284811502c219e442390ff299a1b64401484b8f12212c9c4885290831e2442088f890a7232c47f48419b5a156c0c5857d0a06) (ReplayFast.packedGroup 6 0x20c44b190b726f626040be82ff0afe132c23a90af0b0e18dc3d787b10f0a3e8424789070d9e14145244831869220c23fbca9b031a05540c48f9b142e157426c83c5136e16d45118a1b0cfe2ad485b937b143205f417f857f215e41b431b87f70f612ad651189f922a215fc50c493d868a24f2545ca8b12652a6e4998155151706244e1410ba2aa464c80285a92451004e009810b230529663118f168f83103c23446fd8dfa1f02520c4d30b1d28de05c801c943b182c56a49cf8ce20444280490380ae0d7c0b648ff8ca2192c06048f991f229040c38c3491f306340c48a1c91eb0db40d582e1213e17349e7823f024e00723a1c683022e0bda305c9b701d703ac642454f86fa3f72075cad50a9e1d0c56a80eb11e6182a45dc57f22a1182e45d854e86770cec339860a8a9f153c4d188f916ce23d456a48f9856230da47ac0eb1346153c4798bab055630da2a7c54f190923ce4788818910315a42ab45c3a0d64ff49cc454f8b86153c9278ad48a9f170c07588810a9d23ae20d851e9103268c61b8819110250f456a488198be054c63791b311020f3454d8cd91675220656a926719b223e4596454f95aa03ac2e189a311d623cc16b8c3724ce054c440814d11ea16742a787810d3222ac0b88d6901ae33ca47ac8f5108e159462f48f99a0e2d4a47acb7117aa494459648f38ada42dc7cc48eb81d6170c93388eb05ae354c34c88ab1c1123ae2e180eb24ce408c34c8e4b11571a0433f8be28b87170c1e988ab01d623ac56a8743934603ac72e8c6f16ce46cc62f45c38b861d0c07589a310322b4c63688f1287a2d948d98c5c8b871d0c4d185c3031a273a2e1c7430b8603aa432c57f18dd1d0e432874301d6268c5698ba9079e054c0a68c1111e62d949288c5d22a6153c1a88beb165231e2479c1531822408c4138c7928962faa452c411097121963a189a3031a21945824881879e2292432c74315aa268c0c6855f075e3e6c432888091e30f1489448eb9032190456a45c3934630d45548c2909a6170c5a391b31842239ea1e88188b8730a42bf85c32046239c5e048ab8e86320c56a88bb01d6053445588dd8b3a3ff2455c14d02a6268c1dd908711ba1ea485a808d299a476445583a691d31bfc17548dda57a04b4a66809311ba2e8c5c88b1f0cfe1eac2a2927491bb317c9288b668e8703ac4d18c35170e2aa446e8b470e8630848a98bc1185215fc26980d30026153c473d151185d23764d18c35155203ac7cd9023184230bc26c8c290afe45444138bc08e070afc7ef45a38e06168a46dcf07117123662af858d200248da463d4ff118e0be21fbc0ef0e3e0fda46bc25b04ce0e9a466c3b50ff91d0e3a18c2891770ee445d80ea918f177c95948bb829a054c32088271e3a42dc1d394cd1157464ca2686ff8b6216dca8a4641825a02e4a6640eb81d632122facf9b264d03ae0758a4282d30efc43c40eb90a6231c46688ab11762b544d18b67056215a40c380eb02ae16743c0811506ce0e2c3b5872b02d201646a440eb8db2268c158847f030e0f4c9b0815d278a0d9c1c18109071637fc863876d0ed6501416d829101261284831849f0e3e1c243778e1903be37bc0758e171c22383c34f85f500a6190437f86c0918f233445d89a3030e231a46ac15d1c0a04243c048d3847a4bfc15e934f017e0f14469827f0b524cdc02181be91a70f1405f934f074e532c13f48cd90a6336456a48ab917622ac42989a3030e2b5406990b70cc24a2486390e30a222aac42494f31a91232e02c93b6919316fc3754811a51e4d9a09ec8110849002609e80088b4704f42d146fd827a1bf2381c13d0e0522ae45d89a3030e214c45588c798be4bdc5b348ab9346061c4638ad518be2eac2b282ab06ce211c5a888ab17d9231e1e783cd14fe2df4461c3c5106522ee45d8ad490fb0ee411e91051fc5205e43e88169177214c9278c36916f176443a48a7a2d2419c3c04509880a1422446c3c11065214e429888d0b42268a429c853148522961e68b7c90a7268c84388a7134606244528c85114e268c0c4855f15aa22dc6378b6710261ec43dd8fa10e1a5414249823d0812214a45bc9a30abe06241d7888198de2eac2bf88809157471c63d48a7911a30da3a6c0970e992296158880891474e1c7e4815c91374f14573488d911a320a44cc6991c9522364468a42912b15fc51b488d9346062456a83bb210e38e427488899ffa15dc654488589b21eaa441c0d30cc213a243fc3610fb121e699b92aa90df0d4ca2e48698ee62f52432c4d918bd214e3b98bec909f0ef420086f325be2d2488386ea908f1a048b248338ada46640c0803d105f021c3dc482d8d0a0b7c1a291f3022a42dc0be4827a7c2476440dc0870f5120561b885c0902300342804257878618dc3698256901b24e43f7480b8ca21c4a404c3672941201e379938890030d9c41247c58abe1f123fed11320024c223e2d2372002547a3cac23d1b4e0af457f42578636066c12b478989f24f9a1cec7550e8a0f3415381c507391e1e2b780a5083642623c1c60920311d863798e4e8da3179c20f46a98d5a1bba27ec4fd26b9168637c833c8b3f0eac9e9459d815202ec00e414b8dca052a2c4c5db0bb240122a7d2d1248e50f432f90b68a1715cc168828119190fee1a2889287f30f148f1418585de384a09ec185109e))) (q (q (ReplayFast.packedGroup 6 0x160c7cd84e91f36123c62e4c8d9fee323413c4e159da63bbc0f88e9a9bef39146fa81ed1c05337e7508ef903ce39ca5e0cbc119f607947514bc183f6337a433c867178207ec0f78e6490cf219c7524de39c2a378c0f893d09bc7378c0f18df69c330c041d34e099c7638440f88df29bd7105c6c64db18b4a44f2283cd9f1c96141c7114da79c8a07c46fa4d8da35a09ea64ec55f0aba28d25e0c86719c113fe27f83a684ff157c2ae8b96805700ac077c48f1c9d00ae015898701de00ac6d3848f0b061be472e827e81df00ac077898696f715c48b040ef8b061be46d380ef0056160c247827f956a06d62748e3880572f043768b7b1b4e00ac83c823d077e06d43298beb04fe02ac5734beb877e3f125e0cb7b1b4e160c37c8e5d00552dee2478e4f0056369c2c186f901df19540778c8e92ab0f341e789549183123c460402b891e00ac460c58309d2292471c486d8c1217f42374311883e179c64e40ed8dca3822015c0ed1b4e00ac460847f09ee140c6d382ed091e092c2c186f910da2b042078e2b1b5241a41888dea805703b46d3802b17d61a44303864b0ca2211437784fd0e251e5615582b315d900ae07684f7005615c488f8557011e0b42015c5830056369c1df86f90dd61bb4357911f21e619a485182411f6e1e524d5c3cd079e2dea077c3bf26f60c0485740ed81da369c2c180ef047a0efc844938701a2197c83880bd04ee09fc14a8655259d03be6c6857f0056123c70c8acf26121eec386838b06a236c2076cd8d091e00ac65088b91b4e0efc3dd870d1cd608f499b858309a613a47e387b50e3e15fc015848f01a241c474280ed17823a9c1c580ef1c0207ec15e8809135503b62748fc701a241c474293870cbe0efc11e93370f5e40240998e7d0df203b4753c29f274223fc9c040ed8f761c343da871f077e0e2c076834301264e6a73ec6ed0cc60a6c14a941303623afc77681e114a939ae6d383bf0056123c70c838b1cbe4cbc84f4e5f86a22a7272ecc8f0d1e1a246db4e1985562a0a705c4d915851c1e2ba87069c13382c4224def8afe11d426584c09b4f00ac499802b1b4e2ab26f3c4d3159520a615588289baf134c5ef4db78e2621626d3cda7005636dc1e3857102aa13dc2ab808f02b6034c0ac929b0cde42226dbc583091e1be40aa8c7a9b4f36346d3802b091e2b3c2ad88b90f761c342cf8db182b62a726d3c02b152136360158aca9b0b156c5674d698ab62a9a6a8c41b017a12e26a3c5552911350e8bc827a9a3f36c42838ede99e7177c30d486d9886160c275886c995308f4a164c4389a64dcc6214c8d807e428a63dc15b18f30e0c5e38e1c90c338b471d8447089e388401d8cbe89b705146cf8e3909b6218261ac41508d9304601d903096a7064c37144ed8b0613b249ec93d16a6111ca884b539c62115465e493d9c3e38942278cba92774ae4497402b82aa00aa405c46f08d217742134795a55e43cc2c4c24104f910a62c184eb272638e2181c303127a24ea181c359069a258217dd0410bba22b2015c02b09ee15cc2ab848f1f36471c7cc9185275630d20d4cbc707063c8a05fc6ab18da0bac9c68844813309f413d80431e3900ae63c815b014e056405f83c5091e160c1258c1105f610a435586af0b1204e43fd8f1d01060c1c1d393db04fe0c0c47f86f91b1a3c9c7468f8f0056026484981a88b130f14921814707062f1c5b3938d1e4e21142c486f88853029c3758ff50df10bee0ac84290a6614dc21b82fb0dde1be42bc8557251619a43ca880b16a611f2636c5a518d931e60538e7c98db16a42d382eb211530462c18f9b09db13b4a5d8e38817f30442478ff5017e160c2748c5d8baa38e261acbc726a130be8bf900497c70aac4f9480b814e0f1411e93371f8e15e44438be31746202c3774c198c5e304e047847c97c71aac35788ff0e0e2e8c9c64bc797c622845e34be391422f8a608cf9b17d7123c2c185d517812f8e1b3835d13ed2f1e504836117652efe8688bc70cfe2efa5e0c6f925c92eae1ab8afa9753457448948b5922a266c4b388b5132d2e8e1d292ea9723194c32680c0970f157c2ad89a096fb12dc90d84ba96e30c04a1645d589a6136462840b99a3e1754a938f32814f029c05c4b67a09a00dc23648b5822e22d25b2ce5f0aad2ceea128b3a96a7002c0a34b51883252e205cc0b905a12c7e11e82bd163d2cee88f8146963f0f149dd4b0585664b2a51bc0a7146d2bfe173942c95a7056432f4ab589a6136460e4a9ba26a4fea524cc0d1325241e78e83a6910715fc265906c905b15fc26591508a0b132c4c0448f82b62a6c1e28f9b091e08f406889b705a202e49f0817d008609fc1d391a52325123e54d848f105a1412437c22f0fef09dc13d85d9235514160aa8839123205647cd815b0b061fdc28285c105921f4c44189930b0625744bd8c1910de2502416c189153626dc0aa8a4b1536123c7cd8839031205640aa83c50b061fdc28290b70b82533416490cd11064dd49bd83031b0a19fc51e47f7878a034c85b800b10c65332282c15927c23c7485b83072999123e3fb815515363e6c1e2815b091e062c489890f0aba26dc2da891b122e1414486891526f642dc2bf84cb02fa0bfc8578637182650e2282c5b5122e26dc416891a891f3e6c1e2815b122225c44bf855d136e16d44c489830d8a) (ReplayFast.packedGroup 6 0x4c2c4e98d99121100ae45d81a90e3200ac1ed4b6f80362dbca828b76962f541458b4873879e15742bf88732a3d0f6e1ed8b9f14720f3c5668f7b875e3c9e1b394ae9a7752b469d43db8aba15fca8f87af20123a343dd870d07b626bc542950514e90f6e2ae857f2a3e1eec38683db13853c8615392ee87b70f3c1b383db075e2b72467c3cf0546233a439c8730f751c6638c89b715951c6638c8b79936e2b0a52fc3cd0ecb056c5bc47198aba15fc45d951f0f5e402474687650aba22ec2bf951f0f5e402474687bb0e1a26dc0d487191e4229d452f83ad27a53c864db8719138622ec0d489b710123c1e1518a6e8e3326dc54188bb035226dc2bf855d2a3e1eec38687af138611d41e7801b15220f3c051880906ce0a7c153882507260e4438c8a5b09de53ac3a8862d0ca208fc325885a98f7366463d4ef782b636643b24ec9812e0a948fd402b8b0600aa60ecc1d13013b166ba848d1e19028e05780a305a13a369d58663102100ae05f802a9ce70eb479048bb835206340c58e7302b626dc45d8e8c9d4f13dc94480f510053a4634c8f2f0d0219fc5004e8d81de242c48789091226246c1a88490917705640d4818b1ce626dc0ad85831b32033441e8bc70706200c74680bf1d2228b451788bb13f93a46748923709221fbc4f789ed0f16220a05fc1591b32056c1e286f9017d3a464ee8da513bd3a3634c8583140e28fc341925c9ce706a40c589c289230ebc2484da5a58240044414d9982b220f40ac8c8d92aa36b20d4c15b0b0606a44a4c6f90f1b26dc55641a994421d944a481a915462fd461283570dd6056434f8dad107a1f644aa8bbc83534d5437686eb0cc6306406681590a6a0b442ab878d107a15cc4aa8bbf0d3206a24aac3c1027205f23c6caa50afe1e3440849498eca25244db8aa2929315744a48aa50dda11d42bf86630f1a130a4a4d2390af23fd494384a1214e36b23b2c76514921d94077911f216a25548f78ff51b3225fc4c08949191a26226cccff501de062c48d89151212244c646c57f0f5525564c38955254232342bf8d990aba547c83a87bb075a1c344848f93128d366640489128ecb03bc3b285d51b311d968f78189031a1d944eb8a1713d249445114d9981de36946cc8e0997160a945a54da5891e36662c182d726dd32364048914983b30b460e9251168522d64048a3a8a0b14144bf447b8afe2362123c47b048d18be21b85330a6e155c377862f0cd1123e94282b1164509f6995861c846708b4119803900f503be01580ef23d6055401580ef116a4e1c15f8f9d06ee0dac11e827d0772123c2c18f2727423f1c98d84e914920bf47839133191a393435b8e3a916b22d4015887d01dd22d645a802b01de36642b784f7057e08f41dc855708f20b44a048ea09b3303bc01583b90de64224569800d1b3122d601580ef057e22d47ce837706d608f413e83b9091e160c5698f2727424efc0ed84e914923a9c4a048b584fa00ac24786f3170e22d42bf858b08531ec47d08428991b0afc1dc8f272a3524ee7928f8483db3bdc76281e11d1903be0aa80ee828338241f481ec81df0504077490783fe39ca314ccdd1dcd05060a0862903aa1fcc9d541eb9c0637d40f58cc083db38ec6f981ed1c0118a624786290282136c01586290282123c1f49121118d18a60a0827d1281136e6fa8e031bee078494b91711bc110a64b6877313510c36a268906828300ac80a8629085200ac1bb837d1f36056488f84db0282195434c830c885309f42478428861b3e6c13e848f158224ec0a2830c9183323433447e3a0824b6c13c462984fa2302186c7e31b49009e01390f484fb00ac13e91eb0c51081610281eb1d9107de10281f71d2105065609181061a050205fc6eb017e1bb27aac41108d518a613e86290dd920462bf91de8c5300aca12827d07724ca483e86eb0d5e18a405f83b907de42dc4084da78bc20c6a646c24126d909f60aa827c8dab0afc11e83b91919192e36a864b235d09f60ad8da7005609f415f83b91fc63c9e11e8ad3281202f499c83849b4f056c015827d0baa160c274848f1b4d3c1e35586e50d5e38349a54da79fc60ee484486f3057e08f49d081591b323e7c98d82fd292e1b947208e4d22663f52205c40b1c41366615f823d07723a8417591a5108509f60aa827d00560ee46cc9425223e42dc7508f1d26720faa6ccc27d0056123c1f48d992242056c0ea88c69b3336642c184e904fa3e6c52d48af9c2637d46d381ef115d3bfe27b950c9b3309f4015848f02aa448485b815b01ce07541f488c71b3238e277ec5d927ed162687985889ddb1954647918b04f53abe23784690bba4232753ccbf1c0207ac6f94ea182aa056c1c283ea9cfb4e5ca5c427d80560ee4164827d07d504a60948a369cd717343a84e6589ee01ec715c03b006e146a2c4c5890cd129ce542877314e533ce03b917898bb11a423780410c32109a27fc23319e608aa26dc2c90772056488f8f1d108512a65e9877318b509f662e802b06ee0df42c1827d09ee12a427584e920d2447c86b44a9805638ac015837d0592447c85b807b01cd09f626d802b06ee0dc416483b90b0613a406990b7047e023c27f827d0952155a72ec6f30dde15ec83044db891e00ac1be837718ba136c715c2c907720564715806f043a3c74168808704ed38ae16494d698bb)) (q (ReplayFast.packedGroup 6 0x201c07786310056005413a84d5100e06244d4801504ea03bc0c4895107ea266226ac0ef0e8e18fc26a89ae8c7f03bc31f89ad0d4627123a3c159077a1bcc929924908021bac5a486ab074e383416a46a3a4a2241231fc15b01de0624492891f07a20d5c31f83bd0de6494c20086eb053e198c5a4869f21960e9c3a382dd1fd918fe077891f126a0fd449642758056056c13a81591b5a1f4c35183bb1b3220f431f885d1496278c1fa8a3890bb00ac0ad82750fa605646d686a30776366441e863f299a045441c885d09262db46408c7717e60d5c341888307620b7ca1887b090bb00ac0ad82750fa605646d686a30776366441e863f10722c5c2bf84cb07ea20365b09151166118fe166863f1d4109d61de86f324a6492420092c70dd60b3c88e8b49070a09d436e46a38056160c3518add15960fd453746a382b236b40ad87d307720b3485580a30c7e3a840d982771b1a09ec1d285450b4a178418d8589027e397231fc067035a21ba31ccb7918c918c6525891924a2278a317d261077622fc39b942e89ab0624490445b92a6251c4a28831129d100e033822e871f0eec059840323ea5332192c4d917510c3e4db8839288509561c7857918c9005600a8a330056005419280ef0baa160c274845b158626dc41c8b570cba42dc069815b1a9638f4a66808d180e095459d830f060e0d5c6ed445b8056005419280ef0baa160c27486c70cba2b0c41c90b701a6056c6a58e3d299a023459d830f060e3a14708825506ae2cda192c01500560c942ac855f071f217463243258056005419283d318ca403c727432598a215fc2c587b11f4249545ec8d99158500563188325002a092c32e84cb18ee19147234325802a1364265832501de2532192c0150056132c26384d516b60b3406680a305a201a408240158c620c941c78015012e2ec41edc55d07b500561c78325002a18c4317895e871f0c9400a80ef16450c960158631002a116c1928097054a3cfa192c45b01de2db4537855d0b1e1ebc3d887b30e8a1d547d0872b0e1220e40ad887113c62d8424991130cfe0f441ab838f071a1b2436193e90d460a24192863f0c7217c437e861488b7116c4d4862f901a48da22dc0ef12a110d64d4923712a1009e85c817c802b00ac01383bb0c6203346cc85b505a2056405694cd209a005416680fb0cba205a00ac02b004e0eec06682d1015a533402181830aa2056c50687d3167e01a46cc84431d420414117845b0a721b947018e39198237d472480f5002a3532013cb3f005618c401380cd05a201a40ad844301aa18bc3e9801f0a4a163c5398e03198237d40f587af1f3e10d457490091bdd009e013862f81f638e2013cb3f0056056c01383bb019a50d46cc85b50b820b447508069015a1f4c0c194cd020a154472a822f08b614e43728b5c804f056c59f844301aa18c42928583019a1f4c168801f00d2009c2bd862f1c0637d466084351c5d009e03480d50a0613dc20a8e391c06393c6fa8cc11c462d7437280270a72116c7224ba3a38e27ba5c1cc77246e2d6a539c58f0f623e842ae8a729493292423e4b779c0238fc1428df296df278c91b8a4a96bb380c6fa82851c912cfe2c184e51c712ad61678f9e94bf031c6a54a498c660e9a516c6f3258d18c601586f30dd61aac376860310820ef499490f30b4e18c436e869b074e0bf49244a0da38a390a4eec4d91231141655a850491eb0efc47a474386ce1d0a1cec34d0739274e0f28d4480bf179402f48118aba547a247ce0901aa123a3d6c4cb1021005e3d6801682530f14094498f98864e4a2eac5d514910c3e18793da91770efc5d1480983162022450c0ef1439174e15f8f9c84b3174c689409f875a0962010c021013d1fd61ab9426817f0f243fa402b805602fc2dc47198abe274a2c2c55f075e209205fc8bb00561c64450898f0b0a06340c589b913d6244c6cc89fd079e28d42c18847054602fc4ed498f91421c644ee802b13a222ec5068b8f18a6263c1e7855f0556211c55d8ef717a1283607784d30afe51fca1d8a0d1001277638c8c5111421c6445d802b0b0615fc8b78a0d13ba366405f8b33019a142ca21880093bb2774506c3cf14bd2776a40857f158a274e1d7880093a328b4269891291432de438cc8bb0056160c26c84cb13a61c640c5815b13da28ec48a89bb141a366405f88a10922277238cc9d30056132c26c88bb13a203bc4ad899b0e32253258bc49318ee2f7c4188c6893a3274c2c189d10df231ea4e9c9b713a300ac4abc4cb159522ee01588b59846132c61548738aba156c62c47658aba29e238cc3cf16ed151611f824108f911ee7d0895687b7236491b86450a8a468a13fc55d0ab628ba0d4c2a313c500ae0158719035222ec1ed8b9704fe27ac5c7857f0b1a1eec38695050ec90f6e0158719035222ec51983cf1ef63192015c02b117606a438c83db10e611ec45a8b1b17424bdc91b895b0fe23664386815b13562dba45ac55d0afe547c3d787bb20121c3474688b511b22c5a45acb2517060eb49da447b93a227b423d89f490e700ac45d81a90e320f6c1e789d310e63dec5ae82a3116921ce2ae857f10e6547c1d783ad16661ebc3dd8d9920121c344a98e8d05563e4c59f49d3879e274c4ee8a3b16ef0a8c322915e93a715742bf951f0f5e1eec804870d1d1a233c4ea89e50b3e) (q (ReplayFast.packedGroup 6 0x51b2064c169136e03223c6c48f25411a8e1e78f210556006c4a088f512d918c68e38b1c8ba70f1459b40c98192062c1e984db8b064d7a0b4c16901920c9456a818b0aba15f42c587bb0e1a29bc4678957150620241588481819e24ca214c3c7085110d61e68c9b27a505a619280c902d2062c56a84350aba15f42c587af0eaa12045418fc71f920b7448f8a9c890315740c5857d0b161ec43cb8a83152224c4567857112ae0f1c844855d0316162c3dd870d1522167c54e82e7047a414c00d839b07322b2c23a8809053e4e848a184ef0aae23fc7ec8279230a00fc508443592ae15740c5857d0b161eec38683cf00362a440c5855d0afa162c3dd870d1e420f3c3d78755078e296c793838d15d62a74214c2e1271a282a0b4c0c9064a2b741e985830df210d437686eb0c061204541823d02d215742be818b085112062ae83af0ba510d607580cf09b6062c21a857f18e22e6c1d78d3a886b062c21a871915ad10d61e78a7e871f034c13ac23f08124cb20dac36b22810326064818901aa13642c181b4819309d4064838f0f1a0c9413a80c9071e10d42be855d0b0622d42c387af0f6240247d088710f5a198c9674435968e30e41fa8c28871f15741928483071e15f431888390cba1a8c9668c99192e203421a89a9133e19fc3f287eb09e21202406c58309d23dc2351c483019e033435187fb299a02b43dc8b190b9644e2351c8390d46132c6348bdf11f631da351c57d0aba161c3d887970d461eac5f9893119011a8e2be880d16d918c61c7857d064a120c4ab8a6f0f562b721c7c325134603341928483071e20e432e84db0c621feca6680f501e2371c0b08d1c8c63136c2ae86990d46161c2bf8b5918e23e2463344db899631ba1c7c88715ad032613a8325071e032455689b70782157426d857d0b161ec47d0863110e2132c06687fb02fa03d471c44db96762aa2064c38f04ea0c9424184db0192471c32e8c8b1c8e322459640c9864a24cc1db80cf019a03249e28ae7261e172e5a48a728193033432e80cf076e0b841b5909f23361ee4064930f169203ec9e586ef0b4e18cc40b8513200d136e19289a3019e2ad40668ad50ff6533405680f3161e1ee43e984da871f09d419285cb128e2cec4db855d0afa162c3d88fa110e2132c1c74b3b968e26dc6148c390afe1f121c7c38f187d251e19288071072197434c8c8b1c8e32247258947165b15742be858b0f623e845c18475228613c44ebd4bd1901220e27485d51ef11a8e3d88fa10d4632122e5c275155a1574192848315aa15f4214c4290b15120e1de840124922d242e5427584ea220c55691c713ae260c4db8989064a120c50e49d7955a4f841df80b31659220e13a8325155a0f144418a1d12c626dc2da898911f6260a441c583234247a45df86990df23e3a13ac32504ea2cec44193e1119a4cb44518b190fa61fec8ff94cd04ba09847cf93df04022502441cb3b12660ee42ae82cd156a0fac1a180cf15aa15f44eb87af0eaa2a0c54e888314b52cee1dc8b3b119a0574087908926f52cee499855d059a494c56a857d0852275e4ab858688531ec47d08add24aa2a4213ac27523360b3449993e113ae102213ac55d064a2cec8f88275134615f460684290b0d09d68f883b9059a09d4059894f2342533419c8e550dde23042d28d8c967724cc1dc8583059a494c1f58371019e03340ab87b90672098c37785890b4a4a5c3028d8d22b600e4082846d09c92cde05993c5165b065c0be4b1784b61732574d03d0ddd29ce95186ee84fb07a494b827c804f02cc1e291a1278a009a241c5050905282e170836d1415297e09f87b8941b0efc84f823f03661ee2505d14f058a1ac40e8904e93af08fc3dc495384c60b9c844494f859a17024a3c8ab190924c634194369243090c84f491f879a2baa484c75515d50c4e170836d03560c4c8c7914e8df72c7c32f45d38afa062c1e7880087ff0d8c1ff4485812612142e9423b84761bea46cc6a70a55233605982cd299a41142e0488795920fd453548838d4e33c2438cc2d246e2d0a351d23724aa2cb2192c6a3064a28ca408c18b1e4d0fde02b82af07ed18fe1e68718802b0c945198015064a062431f899284ab015c1a9816c802b005419280cf01de2d54628857f158620e412a88cd18b10f6e0c4892a864b1a8c31f83250c7e1a8c00a83db102228e443891b3110626dc52548838b0624c440a89c490e31a8c31f8918902303bc4f143db90e218fc2c184e901de1a8c1ed857f10221ec47d08883018e241404b8d4a87b721c431f858309d203bc3518915012e0f6c51d89b714bd220e4db8b6e90e318fc07786a313c5217642e8a1890df24240c689d690bb24448d98a228d471a8c31f85d48d47160c31f81b50c7e00542c186a3136e24c440ac401052a494a351c1890c7e160c07784e90cba4b347b84417882e01bc30c846c89ab306426a847c8c7f033c00a46398f56246a1f6c37707d918c667c89888ba748c444344d5848a0a721c7c8d916950c3e2de835f21b109d6163919b102a08f41c7402b86d6174a00ac01504ea00ac5198189132500ae13a802b09aa201c0ad8d99061e056441e94cd022a18c451a8a0b13fa1a049124631805613540ad8d99107209d431c8c0517b220c462c44d5958609d600a827509aa25740c489f289ab00ac00a827509aa) (ReplayFast.packedGroup 6 0xdd40e8912e91570b348a4489f8cd22ba2441c35b15e913f605284fc90e70dac1708ce30c3a43f42fe87f88e1f0e3438748598aea33241b688730296528a383c5750d2204fc20d90768d5315d4a5187070d1e199c40f414b87861a3c0a54689a3221aa227ec4b90976106c23c801c895712ac324864f1b6e211434484fc895715d4a5192fb0e0e1a3c333885883a71a345a8414b8d12052c389904f0956074c16245bf9c6e15d433286670e26064c27c90eb065a14820a5c575029612ac2df48738c92193c2df48698c9e1c1a42ec9b715b1194623a8650869b0d341ce885c8fdb0dbc3f6465b987608ec32d880690bb1d9c6b0484182a63052403c0cf0fe71be49ff47ed85c2442a32dc65b23d22b623f3d04f0fe61bba32dc23b019e2eb45b4815502a6320c06687a9182a1a9c1a887e717de0f0c32d83cf0eaa0e741948b1105ba37623f3c1c70eb21dac7394123824604cc00e477f8af23eec91a923924561b7a254c2cb03560dec7354261a52e12a430e423b948e098411d476189e23f4a3a3c1b30039046e27b856701a22b4c140811b100518fe9608fff1f9508ee523823b0c7d1d062ab869f0e47306437746518b0249ba31fca470c7e1944519891913c646cc51c4651948e18fc0678a2113e606a406789f3079e28cc4f186450aca19444e1467d936e270a32dc7671ce519464239439140a1fb41e0874126d646620d4c1a9144118fe9058a4a8b970f0c3bf45b98e8e120a2d0c9b70b410d661ac834d20750d664e5835913ed14762b3851c8b470e8c121934283070f049738127107a060a2a5c2c11fb113b67268e450d6e392a254c3c70ca2176c37144358712427c1c343db847a2bfa132cbe31215098692789c284bb36341d28da684ab0f142da423b99b2270a0b6c85d142d002600489b70b4504e6353857d1f260ccc3b3853d1f71014e004880701920c9400486f3116a0f6c3b040098272032419285830046214c12e863f04c2124c0048995184a314c269858f0f5e1eec3aa870d086900262c183250046214c0648139004e097413084930c7e157c73387bb0e1a54144bf855f1cce1ecc39582550f761c34a82889f0e121ebc3c987550afa0bb435383571bf21fd433f852b0a5e1b04195816d183e152c27a804d0be2014c98b811d01261c8c3b8800904760722130c0c90046097431f8583064a214c09c94811cce1eec3868a97158a18fca828aa284bb160c192802310a615f40138139019209740c483db238e25cc4ca84a91321097601383b7064a008c09c80c90b4613b499693c50022110c58c91ff299a381412e826127820994701831b1bc24f7c72390a929ca1f9c7114023804e04e406483250046062c2dc8aa3184a30845fa91c70ba61a9c1ab8c1f27ae2d022dcc02702720c942d185d3019e4cb49e291ff0ff6196a254c6a706ae3f2c3ee922c8047009c09c83250046174c067932d278a2c640b4c5cb0491008e06a80c9064a12a455f85b906ae520473387bb0e1a1ecc384872b0f5e1e4c3aa857d02d605b401187f5086a1a9c612852f0d820cac33e81688b73032409c8a968953009c09c80c9064a317c55a8c0506ae032409c8c052902399c3d987090e561ebc3aa816d0d4e0cac36081f31611009e2dc89b70192009c420863f064a16e43058139095118fe0c5818912fd12a62be8b0f09522ed431f8bda8953250416f84a890830c9401385b90c1604e40648839115606244b98965132a0d5c35145b98272032419285b91082032401383db064a160c48f88528fb34a340e34027804e26dc09c80c9064a21042dcc5b903162a8a2dccabf151a2a5c16f8aa309530f342cf89090ecd009e09c80c9064a168c01380cf265a4f140ae8197021e12a40c585b901920c9432d8bc7177a2fd461286a38d4e1f6232dc3bb299a0e9c2f2c249227629ca2dccc6118062f54610883110723152254c139064a22ac2b9826da6c23064539847c82d3113c0f9804f04d904e606485a30272062c0c4816907820b8484f86fb011a25fc3dc836b12a905a62d18139136e06240c580c9064a160c0b4885312ca25fc4ca88fb107226420b4c13902ae36b42d1883d064a03240c589b710e205a4a668037209a0454a2184a90f62317c2be8587098e49e42dc44a9a8861e5c7d085e5095213c44988a1125c517964348c6082d330846128bbd11f6307a09cc5a301920c945548aeb0782471c170909f0df6287444188730f761c346118169268e3f1c3e88243200a196c2f2831b02721ee20b4c6fb05da0c7c1b3838b0f1a05a4351408981120312441c5a315d62aa437d858311051bee0ab883d19190b9e84482e70df52bae2d189b715d52c762af943895d72aa42c18aeb11071be44414b0f977a23846124aeb8b4621c44554aa98b46201c1dd883911560b841b588bf011a1ee44aac1d712a922ae19280c928861a6472588ab1cce1ec47d084a90d06284633f8bda915722ac630487390e6399a420c0c90de621040a28dd1151a045c55e45a381922b0a218c4310866168a199c3670665282e2c3879b1f9518be2bc8ff523d221c406780a10c5e451c89c880f185d251e2698c4e92832384603491f958a238454648b5a58e120a443c879074a4d9a2a6c54d0a5121c60668803015a1ee2406c34f06551eb615589a88d47062c4ae83ff15da23d45ba41698d46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec5648acd031615f438c464980ce041211fcc8f0d2202dc32a94eb0c92056c1c3823e8c93195405b89b71dda03ec48f9162847f02dc32a8c8f25da24c40d98805047e0b4231fca8108ee4ca2318c9c515ae062c2be887b1a9e2b722d6d47728ce0f3c28489c5031641cc2bf8acc8b2315f4432450985462db2259c4df1b5a029445244858afa22521c7ca8108f20b440ac813f0f0d082673891d8811302245ba820901122572104c089041212144ad838f090b4994541438f87a61e341c7880913e50e3e2698b9e841306340448485114215f41c7938317620ebc3fe88c50f761c3425993d30a1208221c7c485031a22842be83bf01de2a141d787fd118a1ec43dd8fa10e1a238c9e98679071e29f48ee8a74890b06345419383090a0ebc2c88b1b0afe1ff43184591875e0634158859109a615fc40487fd174516464f6836707161da47d092c1238e2e62242cb25056227d42428ba08a1300249798ba48413271c47a89e6811308240448391936e2a42104c089041225bc1c8865b1246259c0aa80eb011215fc0a990b712c2491c353863f12d10f763538cb287230224104896f075e259c2bf83cf0abe2004486882506a2054c4b042098112063415582090f761c3483d838b07ba0d440a98bba8413022410482ab079e0e44284855f0ab6354c5f44509872206344a04391831a0f742af8e67072228721eeca07090a2f821c8c325031a22e45f0889711ee412c33c8bdd15822f22104c18d07a608244508b2710521dbc3c583910abe2a4a1c8c18d11722a3a104c57d055606341e782091525022604483dd0722256c1e98509136e47ba284c3d308531e345af4391a4ca24ca044c18d01120aac1ee839124ca379ca50836506a2296c2148a9c8723256c044c3dd011249941c88509055606347d38e0b2942163c1a887b515322a5c531871f1d910e461ee808924ca0aac1c885099b0a29bc155818d079e0eb483983938afe2b2a1c8c18d1f4e4e744c78e5f294102261ee8391055606341e7808907ba0e4415591c70726156c51e880909a631a21c9c3dd0722471c155818d07860f3c1c989e314720eb444743938af20aac0c683cf06ce0ccc404838b0a86151c2a4857d0afe131c97c87670ed231a450e83ad04721d7c3cb82dd074e4d2404682490b5e19242c885090b590e461c88009031a0e4c3038637135a1d344dc439187220e4e155818d0e360e4c3dd870d0d951c6e2ad89bd158e121626988088727063445c8aca87230f0c9bc80d3213e023c540932c811300248e3827f064a0f4c50e857d00120f0c73390730f621eec1c98391075a1e5c38689db13be0e2c278834306a2450c24289d505ae0b8484f8d6303ae0222365c8cf07160d9c4d645098cf214221eec3dd10821b2c9c180ef01d615f41e788530e36062c8e38f9b122a245c6d289128e370f4c38d485381de03ac2be891b031600249798b870f5a0cca365d38310a61b2c0c591c7122a245c6d286d912251b2e1e7899705461b2c4c8894c932f157c47b91c7132e245c4c8c57f0e31214ea1d83cf1336246c2bf818b10a6200238dc7190b0a0d9438d835111ea243a429d1c7170d210649983dd90824e0c155818d079e0f74450857d04122b721eec841031a0aac1e7946707ba1dbc3c588530abe250673381551439214e5208acc908325040c68853114215f415583cf04120aac4208a4a90a70aac0c683cf0b06285c429857d041215f4155818d079e471c4208a3b13ca28fc2698990908315f40c688090666134c2ad8840942f0c948e38a1693230eb44c84a178cc2034a4c8c55b20e9250615583cf1282256e077838e9283519c2c1818d07ba1dbc3c5894110a615f452089bb0e322b324a0c18d064a034c0478a8128ee22e44dd8acd12022b1a45ec3f512b522768a992d923b121eea33947720e5210663591c715991b2e15591588cb7062c0c6890c82d305e40b483a6897f0cc419c83e5074e2d24377439f85be0f441cf84be89731a0435f87d50fae1e4c7d0933e85270b7c1d8876905263f44a0d44198ade34fa149c6c50ece1da43af8fa10d9506ee14981bb247a2b621b1d0f30b4a3fc2149c29318750d7e886862085272fbc149885d190d0a4e06781bb053e0a4c1a2835b1082291a149cad9175a0f3c5948d4f18f907ee25c9051083222f20f7cd191a62111c68741bb90ba25040dd82cf05960d8c32d934d02be26420eecd011c2e05846dc41bb928203dc42e81dd059a033c32e934d162206ec8ce90571cd106ee0f781fb03b216940dd41dd90ba0774967889d05824a5c0ec8b11270a03dc4a08a1f0dca235c43d41dd913a0b041af81dd05250d7e07b89410cb622745888a1702b60d7c07d88ad22b6235c50f86ef223233dc2358c4a942f0b0407b87d3115a235c0878a03943e23a24a0ca03059a0b2c4a04a03940621749c2865b02be502a508c3cb074d280e1f483e313ef1bac3768b491aed07be4fb81ef03e2081c67241ef9d8e07bc69741fb940628440fd81fd1a5d284668081ff1e51280e73c8e8f040e33524fbcf291a0207cc75449cba8d23472441c04508450d7e1af88831601264637c8a031e5925064a0865a92ab01a400e494182be0e221b1c2cb0cb90d7e1af8363178524c69768b1716e1247e084909a921752949b04909815e4c7a2a2c5450aad22d60a7826283a3) (ReplayFast.packedGroup 6 0x439421c932b046103268a98a82804f005401180c916ea095c013805313e5032600a8b75019200541918a82819300540118b8a804f27a40648b84802b008c2c18015004e0e340aa8153034203340a687a900ca05a45e293ff0de60ed416683b9202e098c08281fb09ca11b40238dea876b2f7c5f98b3107ea2f621cec0a509be12cc208846b020a176416792b2871b00540b4836c838b02dc1dc82cd019a056c1688ea10fa6504403381ad0ca6041411784df10e905a60b48027247a0712180c5b127dd09262b7890a804f0924013801500462f141dc82fd82a60a2e0a69379223e0e9c18688e8851323c41e2814d02a642dc78e830d02fa0e9c37791912325092600a824915210a1e99a86ee8493009c00a802302a605345e283bb01da280c1d3423f8cea0baa013c027038b00545484027802a281400a80270a4e05a600a80231789022688f807a802b008c00a8089019a1ea4091806502d20de40bb41a18f0644643774169819a1ea40328123029a054c3e9815502d2098c0d984a903f606820b4c0cd0f5201940a987d302aa03b40b4837b03f64c640d0d461160505a606687a9024601940bb40eda61e2d241ef86ee811300540aa808901da209c499815306f249249e08a1d104e4b142be8de714b6161c3d78a9d0d4e0a1a044c01502aa03b450e8fdf05aa213c0a9938302d2500c54e86a70afa2b745658ab70abe02243cd91ba82d351dc2be89331bce2a742c387af0f261a9c7e58ace81db0054011938315590056011801502d20efc07681a1156a0b348cd83eb0ba607144e141fb8e960e3437741c582ba044482293c50ba64b1c3798053016e07142b78557294a3f94999832d093242720e2cacb15ba15fc56a8acf051213c43ea8793071d06860b480ed077e0a2c2c1894881db03346cc832502b61094051823f05a2003c3e98ab5059a242432980ed25661bbc8c88909064a194c42681b3077e09dc1d281c5150204fc24c81a10635071634a831b123e00dc08284df291a51845294169819a0c040e282fd076e2ad4241816905c20dac45f919b0d1221cc3dc93cb0fce08dc1248633053e03cc07b80fb22021ac43c185a7200e297c0fd8513228211bca53819b144a28ac41a89d8860303340e2800905fa0edc55a800f02d20b841b588bf23361ee498893cb0fce092407d91010b4e03cc828900682d303349e28169032e47fc56d42fd838a2ab44db80cd0e990716066832502b20b44052839d076e07142b78a8109ee04fc20d93110a420c0417e804901ee0faa0e2c325001e2ad40ad8d9915ba29bc54e8acf14b608e41da83d10542071492c9112873b3664556423f8b060c9411f86f908490e3e46c8a9c85132b3c54e867f0fe909d61da9113159d005613a895b064616e49bc80d3117e023c9968015150224cc4e1818915ba29bc1528a6f076a08e454e8289159d0e3694b910e86470edc1539379284a22fc0ae427584ea47bc9bc83c10db2509484f832502b909d6069827508510a2e37686eb255e180c120887884eb03bc13a428987a21b141ab87fd2422444c2a4869f0fca1fc43b186ef0e8a0c8c97842878eaa1d14154835505160a1c14442dda19629ba153c889002902262bf84cf0b0d008e0118b7500460f4c2c1808907221fca044c02306da0f3c011808907a6160c1c6857f1522498c7808d4f0aee1be415381090dda1bac3019191279a19a2153c3d30b061be416e82a6871b008c5ef436d804e2812199c35107b90cae20d82d085bb0f4c6a7815b178e0e0c63c818b1d22281a153c9b11526062c38c426187f223c46da40238112008c12b82610412054c3b28a7914ea0f341a8815514fe29ec2be86a70996161c3d787b30f7640243aa879322621c243868def06560ca48dd86bf0d8210cc1c685c90fc20f62130c257001227ac4d791c713de26dc4fa8da513d9095e0cc8a8280bf464460c93dc8047022401181550412054c066814d0246095c02f826309522a74561859114b615744ab839d2a49095e01180cd0f520194091814d0b060f4c3f981530fa608242ba80a504ae06cc254826128c2296a12bc02302aa08240a9805f9e0e0f3c5658a9d14de2b542c883510d4e0eb41ec87670f260e7494f91bb14b62b3ca018ab68047017c004867d00be0c941e985830df21bb437586030e36017c19283cf0045017e0cc85ad04ae270c0cc818b06ce017c05b8655191e181ca758679027220241c584c7159e1da48b1855b0f2e10148e7833282730a9c52d405f86ce062c1e1857503323c1c404838b098e1dac395813905c2427c344934902ae155c0b580a50a02045425d87070d220c6c90e836d00bd04e60c58a9d02722b5212bc199138606641e985ad047e3c1c1e18b7f0aea0f3c0c5836710121b2c26387670ed21dac3b7873f0e561e2c1c78acf2612151c2a4857f14ce0eb411c875f05ba0e9c9a4815902d6029408a8257097516b60cc85ad138606641e985830df21bb437586030c621c6e1df88868c63062c1e78f070c621c6431fc57d15a916b61e985830df21bac34f86ed0332109431f94670b5a270c1b39211159d109605b83bf0dd61bb4301863f0d562e44994858929d6169c12080f701f62fac29b8eaf084a458a011c0cd00461c6c3a6c6fb0ff61d3238dc71b137227141fa89ac8e9b4f148ff83c1238e51540b493768e37)) (q (ReplayFast.packedGroup 6 0x3284a40907f154504ce08e85591f76157c09f813306f2272419b8adc826704742ac8fbb07ba04ca09fc063023a15647dd83dd12660634a3b800f1ad10476031813f023a0f748f782b900120c9443780b9090a26dc0b6818d0c72244a15cc6d923dd04761ee811c84fb063455341f9831a14120f5c47d26f906de54a818d124904761768015027e160c08e813380c6160c0aa881902a6082416d947b086604cc37c93850dda4cd484681eb007207e2099c153041210cca3d82db103204cc0aa827d02ea08041e181a10b060c2c86f81b725660e34a46947c84fb10cc16d82b904f9082640c806b06f605a209fc2ed002a033c03182ed027e00541db80d115160a9c36c87fb020e05f48cd8e04827f0edc1768379041200547f08fdf24760bb400a815302aa1b1c40c829503421bbc1ef933521f6196409f91c7200e227209fc287266a04cc36380eb0afa29bc19185870f561ec47d08f130cf204fc561432385da00548038319232e05a2143c3230ba908261bc83b705da0cec93291c7025e533400a81551fc2170410481530eae451444e828708710cee1bc924915b90cde09b869126e1018e1768063002907de1bd83c105c2053c4908ae30039052e6c2858a828324840914063819e00a40a0817500c603440a5812302a607dc15c42c59ee23cf47b78f731dce3d4c6c084470b9d0ae61e180d108664e9416d91ff058a00e43478318829700a40aa8141005203440a581f780d61ea20a5c063028200a406881230b064e140ba814b266a465c18c85cd0cd60cda0a5c1530051050603180290b06050408ed2650782055437c811c828300a40aa802901a2048c0a98063067605a41bd843305b60f0c2c181a102821bbc14c81f726320e9c16282b9018e13a42ea80491d5e1a2c2ee947314a505060148063067605a40d080d10246054c1bd843305b60f0c34f93350e96052c16d85830282263c27594730c52294a0a0c46f08da131c86f831b0cf21f0c2c787b30e1205021c6c46f08da13a42ba936321d6125c3f4430b8616400a19dc02906760dec2c18063270a054c967829926320e340aa874a871b0cec031858300520dec16d86f903da296a19dc02902d303440b443378d6a0b6c9d041418d7e293c1a88a5080c700a40a980292476055450e83b706f227247ef82831032213c14a828f052206843778879266a4a8c2fe85ed0cb2018c1f090071711018e00f857d00523f7c14f837902be160c0a085d509d2520470888611c7a37cc96680630e410506006800b0052492c1bc85830646296c0a088c710a213aa191c4c7131e01b47aa43179462291491b89e085cb157c2ad8a3e857316942d3886884eb4cd432c41f999be22cc0fc8cde849315744dc413f883604fc3ed93b28467183480c4205889a3d820fbc0d105322b9a0f6c1ed03ee0cda0f6cef9120e33d20f5cce9040a511c77c414b874a0cec162411d823a1bb2014c0291c9d047637582990cce21e2083c0d1051e427c44d40cb8e2613e413a40b993ba2742014c02905da0054067858309d200248b78e388053160c05c852505da00540f586f9078600a4065885901a20a3c44d40cb8df20f0c1478435019500a62c181eb0df202e429282ed002a052c42c81ed00521a44822824880530bb400a858303d602e40f686f9029621640ef83c305da005429281a1019e0a0c0bc93c502ba228c82283a70db238bc6cf810705320a5c86282330dde39246fa8d4d0f5e1a7c2f9804f039200a43c9929f0e761c9408e4233a93e2b3a0f6c2ed002a160c0f586f9029621641e180b90a4a06849e2932d019e197c00888a323fe2b9c15c831703da0a6414b8e0321da4a5c7248df51c5e391c1198e45009e171c22187e08297160c0f586f9078602e429282ed002a032c1c38435048a0a64354864f103d032e06883c311461b640a593c502ba5254065414b8aea0b840a5935a819747fc06542c5874a0b94389829c83d702e429282ed002a07ac068828f058907ae1768015019e27240f542c5876e2b9c45f93c483d71b6405c852523364f7c0f542b98ade1a44a5290a683d702e4292919b278a0bb400a80d1076e0f4c7018cc115ce228c14c8297218a39246fa81eb1a9a012c06c82b884eb1b9433b871283db1f44162831681730bb400a80cf01720c9450e40b9943a228419182ed002a10940f680d104ea0e344c78e4301a20e340ad832b109227240408623086602e40a08b0684eb0bb400a83b7054e0fb44e1893307ee272413a43ed9bce24ca0f6c42506460edc15388a105da00542c180d109d60e3420283ed0dda056c3328299229a0a5442d8ae7036e131c0f6827487ef0fdc537438da3020e34214440585da00544e483b7054e0bb400a858302b613ac2638275086610141f484111bed10ce14d902f03b509d62c787b11f42297413a8a4c885304ac00e4425801e0c8a208c4650f8e07aa202cf9d052222ba1f6c3b707d90c8e19183dd85da0ed60678014864728742c1832326bd0e3627b93c686470bb400a84ab06490a862af89c484af019400e423184720a8491f40c9810e0072013c9571585008e4ac88bd1285005601380c9004600545ba8b8b1fbe0de407b80cd02d3048c0bb40c9804600540138b7501922e2c0b48827150505a67ef8379076e054c07692490fa60e9c16a8a83238e04bc8ec889d29aa) (ReplayFast.packedGroup 6 0x2a141cf8a70842f053c0a6813302aa090c00f92bd018e054c42780630b06206427485d5026a09d449980e702ea01b410b806b14b109d69c583e7052a0a3c85986ee829f053c12181330baa160c27482d70f1a3b9a0a7c01f00c6160c0a7923502aa15cc09881531032491c020851f0a3613e48239384842f054c40c93350076430c28f414f87da007c10b814f082a20620a7c155003e090c2b8821704ea1bbc0d082c50076197c211814f26690b1609982430b0613a42ea86ef02a64cd47f4947328fa38e213acc190aae13ec27c865f083a1c4a10bc1330486160c274801f0ae2085c06881251dfe146c1cb9278842f007c09982430b0613a42ea8571018e018c06881251dfe147c28d81a10d1a1a1c27d87130cbe1bb437794df1fd2085c03582db0589085e37786ed1fd2018c00f851f29be05dc02482170589090e121814d02a6213c0aa801f02660fdc031858303420ec42aa83f510324314a1183630dde0f7c13a43f589f2155409a841b0a3e4f9c80f939707ea332a121c01f02660fdc0aa824287ef491c47390b6872f13ec428430ba72e4072121c243072e018c18583cb0266287c9bd4243872e018c18583cb003e054c50f9335074e430c121812511d61ea21fac03528ad0fb603183cb0b061be44fb439786160e5a1e1c15327d90e5e84286ea861704cc1cb8783003e018c2c18153143e4a8c99a83c30ade4da406987ff0c060c2c37643c3829a160c40c813508360ec428f855509f2064c38992970dda1b4ca119489006a30d42754397803e04cc0318583072d0ec62b7855708f210621cbc6eb0dde054c0a6839701a64644175830a872f1bac377856f1032199c33281350836064c2df931d0a421b5c2758d46868b375c4b6430b88f242dc04690e928450b7678c82511da104ce00f813302aa239456a42b98afa474454f41f9898e4742099c153153a033c00a8323003e2394067801502662ab44278adc826729bc1a28a831ce6021690c87668047475c3ad401f861604cc0aa83ed0c16160c1e1802302a6007c04281f905b902164db82b8803f0c2c099815507da182c2be89b70b060f0ca21802302a6206400f80850baa4742042c57d288626844768b6318d6316c60783b1012e11d416f86a70696161c3d787b120121d543c987851bde0ca4295927f072e13cc27a863d0c860214218430b87da008c2c18133078626dc031830a87db04cc0a68dad025a20f4a6680cf0b0626dc3f941f9864607e216ec32318010ae6a21841118b507e660483f5167106de2488b608047160c09983c302a605540db80ed0572182c4db8063216e008c1dd94cd074e464c50f86fe804707e401142b98b0606dc09989b7029a36b4096883d299a1fca0fcc57d002a156c03182b903f23074599818d055626ac83941f98afa156c269811f03f10ae62be82b9171e2c6c4428ba0857315f400a855b09a6047c8a88b96804715f400a855b07ee008c15c811f1336253416e8974857326544b9894b2895008e011895e83f3156c2c391510f762d5c6128c070e1a0ae20dbc58302660f0c0aa89b700c6033c40c860b025a1a640db81f907763f8432e84e90baa4d647428dc71ee223bc7ba41f98afa156c2c193850d3e4a7c3cf87b3293e07e42c341b78b0606dc341865d09d217549668f7e878705340aa89b71bda15dc47393690b3a155c7fd924527090ec626c8946866f46cc613430b92d22cac5ee8bd323662fa20dbc063128a259c4b283f512dd04ce5678155036e2ab42ad8133109e054c1f642318d060cda0dbc1b702662874a4f87bb0e1a0c2c1d88a6f036e08c21d8c1b702662874a4f87bb0e1a0c2c0318a6107fa0f340a98a86861704cc4994231856250aa099cacf0ab6055406781b70c7e04cc4278231076229ac5648ad70f8a2afa118c133109e156c06687a900ca0534067801502aa054c0528231150506de1e181b714d20c2c55e892f158e09f48d9884f15a10fde2be897f023e26020dbc15502a60f0c1858ca1036e213c075802707ed06de0aa863f02a606dc50e86a7004e282a212c5050b0d10462be8c6b181e2e9c26582df07a20d2c35384058b0e403419443c3959e033c0aa830b19422b541d8c63f002a054c1d883c3023e2a9454c884f06462b321e1c15315462a5c427832315890ec61d88acb023f132c23a85870f5e40243c984c3023e4a7a1d8c01507a629941d8876f0f16009c2c343b1876229e45518a9705460d146b0430b9b0a2b3c185815502a60f0c1f6c0eb07da0fde2be80630b0e1ebc3c9929f152245443538a9e8787018c007838d143a06dc353929f0f4a1d740e38aac874b2b342698934871b248c0c68a8886772abc0c68934866f0d2ca13432386961a8a185c133019e00540aa830b02a6213c066814d0f5202940328acf046329bc31f8add23a61f943f787450f16161c2638105059e2a741e8823114b50c2e0678a8285bb0a8ca2542b9868a39ca09fd191280104ce0678aad002a2a0c78383ab079e0d741ec876b0e121d9c3a28acf23ce1a7c377866305b904767838a8280c704742ad855d0266018c00489b9238e28ba031c063026604742af813f238e0ae41ee89330312003c4e242b985da04cc00a8063019e0ae209fc13300c6047436c82ed002a156c4de8189090104ce176801500c604742ac8fbb07ba24cc0c6855d0266))) (q (q (ReplayFast.packedGroup 6 0x1c340908e7313c5048604c8013135e27c4780815b022a35044f34019803e00ac029855f001e160c00c93850d3e17e200cc02b001e007c43791ef00a6160c488816d24aa1fbc3c5817f08f228642bf84d3003241b40908a151436142c47c417fa4aa1fac3cc85770d02157c0078557214e13bc2ce817f022a4b8c50d84f70a2a287425b857d03f1014e0078583144627140c6891b019e004c04c85770df2291437586ed264614d4945402b80a6004c186855f005602f44259300817b007c0078a2080a70c342af802b003e003c2c188e10d02495430587f10e1a014c1ae83fb071636544ea82b1121d014e18692550fde1e2c00f800f1222204c50c402b803e003c2c182a1136a07ac4e289bf0d020d749c286b3112626ca007c00f019e003c02980ef017a00ac3819387278a197a05ec05301de02f400783b921123f8c0bc88f31521014e05e82cf00a610440318a90817b003c176881501a207141dc80ef1fc6422443e81a10226287c08781790dde19bc32f8c6d29ce405c4798665256602f432b86d4817b0a1c2c18419017a3fdc9b1832d09d652346238f74838b071410d805303120b9210dc00f003e462440a831707760a9c2da8411098603aa0e2c00f102a086c0298411043607141fc8adc8437086c450800f05da238415f823d27420ee45258153202e2c540ed8a9b1bed086e00f836301d60a9c10d41c5801e20541c7800f073a0ee484488a105da09fc0a981c5143e20aa1cec01f12310d8e00f88e114950b1e0e682e8838b23844be400f802a071437983bd05da100400786eb0026180c924925313ee0ce450f80ef207a50b488086dc838b00541ce840f07d60b1c029923d07ea2b54565887f038a056400c869f156e1bbc1b184b2881f0b1c029839d247a2b721f5c39d058e014c91e801a8243157c090439d858e014c00a839d0a4e0fac1fcc18924aa1fbc6f3893887d70b1c029852715b90e76163838f80a60b962088932858f0b1c172838f00263e6c4e1438f85ca005416380ef01d60e3c7cd80b907ee15f4254438f93860b9600a82ed058e0ee401182fc84ff09fc48642c7803e005418b82c7054e20e430582e50afa0c341d986810d9a1fbc3c591890b0d0c5e00f89c2861b007c52542cf803e018c50242c7a47a004a13fc8e11235086e1508905138a236c4dd41eb91c227120dcc38507e506161e288f1029a0c320b5d0dd037205fa085cc190aad04066f081851b3d02964e1818b1559006e04c80150afa14940098a8300362b7456580a5155a0684066832300322a7455b815704fe1ee2052c35b03160f3c2c2401b81320054541857d0a4a004c0078aad06b60eac0c583cf003620943b3876b0ede14f46c287930e561e2c964838f1596131c2678ab70342103c00780cd02ae1ee40b580a50966255408a81010caa3d54024821b05a502661da8013004607ac0858d4f01323c0213fc955073907ae00980230216498c525410b8046270a080c10500d21ee204cc11504fd004e0098099058e005424c82cd00c6008c1928009083a040407d81eb0d32292c3408f74820310741dd82c7059e0b347fa92610c5e040408583a72272169c2d792a3070a187478b4099819e126400a84a300460c9400489b7090a107426f8023001226dc192809909ea008c192800907f20454521827f9b1228f20f5c0f3019a200a04cc3250012121413f84cb1489004e25584f103d6033c0118009083a0c94242827f07ea005400985870f623e8404c84f3062d02662e083f9119a042419c80990ddd004e1dd926123d250bc39b80130c5a30ba0f5c4f109560ed40678023064a00242c19253019a07ac27a83b9271a05e41f541eb8af611f40f59361214e1a2428044f1819e12ac01183250012160c00a8499136e13c427aca4309e7002420e83250987121413f84df0986132a278c9b707f2042404c92ce89bf002451791511469026641e83f9078a16246d88098899728ec08f8a3e898745443d589de8933008c24c44ab819e005425188390946494c0118249064a0024242841d0953474452544a380460c942c180cd093215cc4db887110064d848c292ce893300244e143fd870205da1eec64b0dc504862be91d0804f501c7d792548047007c01182cd0772048400f802307fa2a7401382cd15ba3f7c548832302aa2b52090c0b302fa190409090171e3a3f0a013c01f145a008e00f8261155a0f7400f8261004e0ed40aa81530c7e2b0c56a8a9d0aba1a9c01181c687bb11fc00f8f9b07ba1b1c2c18806890715bc27e42e7878a0b9a240c5630ec110d62b19212886709842e944318d021c02121c3ab048510a621981d4854f0eec15343ff830e0ffa05cc0b9047510768b7823a84ff09fc11d424980120922208c3bb11110ff61dc88aa80a7057c02943f7993a08ea11fc01516e5044e089823e87eb0bb400a400982be0022086c4a30219051e5b3814687bb0f745618add003e195405b83c70a96323c1fa80cd0f52049420d830a87eb45fc93d815502a6227a1f6c4f90d2d0e7e1cf945904a635621cfce8929ea3bc21cbc85702ed0b163418c80833b067474942b98c8a30fa13ac13111224442121c3cd2955085e1588932829f157456141338c4607d200fc14f0266085c00a8243003e4af4427948102aa28740a9858309d217542be82b923a21a9c1a58c911926) (ReplayFast.packedGroup 6 0x4849ac88e700121b1c76d86990cba4d34a228e9280270484013802b07763f84473800907764d6495e801316262dac32e934d1db61a640ce412191e6009a08fc00916d103be0048c8681db0ecc1ec92150a820a4a04fc2b10c8a025c04f9236805703b4004802a81db002401388f30eee30f44d3938516d6054c34f82b1182e02e63ec8242804f02e401340bfa1221202013c027017e4e0c11f408580122614042899c817f03b4363802702a61f4c07783bb257a1044031812f23b23f7c1bc882721ca42d416a889d017e075a077d383001203b4013815312d62edc1448bf917861a9c5978cb324a22f9441b8bd681db002401389b727062fc205fcfa3265610e205ec009187a49945e1408580120ccc4bc406380122fba029d0b70f01009e292808500c6014c00480630d8e0bb40a9814d004e029420883bb09260bf4076934d0cba0e9ca2686a71f15009e0048153130a25e43538411257a0d2c01391b71339018e03189b71761018e03180b98a4a02160a6856d216e034c923808f0aae491437f850080c7018c042800907560f4c1768153136e305c5fc86a7038e1d643b588b0814b00242d040858012054c4db8c3d182e20e41e882df06961a9c1948c7f0eaa1f54118406380c626dc4af406380c6054c4db897d0f5a0214121406380c6493c4db898880c700244db89a680a700241e9802b8d8e1be419e89a48053002460a402780121dcc8e9856518ad008e00489a4803f1584917401b80122eb200cc6f11fea48d436f92390bc215e48fe927b22fe1a6c05f908320b61b9a009d1f1002500560048c3a80271bcc3bf400f875620a2004c0190012018c0098015270e033c007865f27c2006c556400980260ed40118013001e0e34004801f0cb6008c009800f071a002400f8963031227e2004c013002a3e6c07783c511e6002450e84850b6a0fdc4fe89ff023e2802011c013001e005406789b70719006600785830032009c031938700520efc11e802301de00ac0528019004e018c9c380290056003c01188a1047a0efc47980b9266e02f402987bb0e1a2a745568933160a296a05ec14f1ccd029699b80a4817308f49c385750caa2fac2dd40a58df24e1498a86ec80a70efc0d592dd11fe37f2015c3bf06de24840a087472281009e01380cf0031009e013801312da00ac00f8b31140a0ac41a288088057004c54888a10afa004c4b6802b17e6157c0138019068a16343d887bb1f421c344798b1d06da281431b83ff11a60b9c57b402b80260e42013c013001e2f1200cc0150027014c009800f0032008c052401980a6004c00c801b831a24ca00cc00f0026014c8f78155143a15f40a68019003e0f1c0a982ed152a0b7c353834b0036009c2b88de90056323c3378ca9051500ae54a91ef003e0f1c01580d1195219bc08983dc8057249c5518a7709b215741e88404804f09f4497401b8d4e3f2c3ee8230802700640158027002626dc00d80b915a9006e00c8027136e033c00d40b989ee2a040e9847708f2211419586ef21ee52fc3028192804f00ac00c8053004e02e405e893314de085c6f38808817b24cc1d5857105da379c4088809079e0f3414f80bc804f014c01580190172009c18b83c70caa323c71b86790d0e24cc09084c72312263c6a8932508f21ea2090c35d075652842c7829f05560acc3d887b30f763f44384870d0d7e167ca03869f072a1bbc17a8713033609945768b8104f20744460402781720d740298027143a048400f82491cce1eec38680990715048605c8053003200ac2b881210baa0d7417694a10b1e0a7c15587bb0e1a167c05ec0bd150504860298932817b2a7411e93a1078e0f6c82988ff0dc6210c8f6402b803204844db80bd159e26dc1b081170d060e4c01540bd936e02f20a5c99f05622d82090c0190242008c33e412180a605b42be8053029602e41ae87af0f621eec7e8870d02420e2a0b6c8a1062d048614f80b900a60c5ca0383cf072a0d741d58019078e048432a8c8f0cf20bd40cd8279047a2a0a090d40707360e646508acf1596194456140bd801e2ab205cc00f00a62ab204cc9190562278a029c9b7003100ae2ad83ab261220943d883951fa20bda013c32501de007a00cc0270032003c2c1887f0d3e4e12013c019004e06240c5800902be0bb40078583155e26241b08d4f0d322efc37c86eb28163cba013c00f09b5006600c802b0abe0ecc05e802700a63e6c0098325143a15f434086cd0fde1e2c05c858680a7003c05240278032009c0298f9b0025009e029802b017a048404c8019002602dc1d9855f001e160c3409255004e0d741fd87eb0fe20e543a9870d05ea0e2c0cd829f04f61be4329864d10b623245074121801e26d205ec00f00460064077802b143a02f409083c507c20bb41d9816d031a3e6c191815312ee25cc416897482db3e6c1e283e1004603bc50e857d0abe2efc36687ef0f161092090c00f0046054c090818d06462492090c323152902f60118053803203bc50e88e100570064525802b001e008c02988f30675014e015800f00460bb40a98053067500ae01588f315b900ae01182ed051200aa029c3c5051500ae011802b12662a1415583a51b3500ae007802301de2874176802b02a606144158bfc8057003c5574019803e00ac0298019017a033c00f868124aa0d743f587f10ea6)) (q (ReplayFast.packedGroup 6 0x35c6c1412d81a2087412982652366086a093c7fb011a0c1a06fc037006a533206dccc5194a037c690403d825a182c00980db007a4cb4069403d81b60eec01e8fe3047a0a541458a36807b00f406d812d0c16004c147828b02b900f606d83bb0b820a540ee803d028e049c32f4147828e077606d812d0c16004c86a85771c09051e096860b002600f441c90b881b704b4305801302ae237411d924f136e20e406d94cd146e43940a3416583ba05946628163195d05960b281671b45051e00b836b052609e434c8d2d02c2373a06dc839136e04b4305801302ae237411d924f0776215c15380db028e09543fd40db86d60cd472a8371209a09e434c8ec30a463a2c6968f4d1b163dd402581e501b5051e85c829304f21a6401b8146854f04b40ab88dd249e13a2150ce591a6a059c79541479a5a059c791412da49e0eec13f923d025a21c415082a702fa054c06680fb032e055c3fd85c1286a010c0d084bf09ca1fdc0a3412d825a233406780ad014236b42f2828a825b0eec0be80cd002204b49e242a7a49e0eec150817d019a065c3fd803700120412150c0ad01421ee214ad04502f90a4e13c889885170eec80d423f847e13340fb428786ce005212ac08d213d073613f86f882ff09cc32e8ee8820702bc74c409f82062aaa031c063013e05fa0ddc09f136e2fca04fc1bb17da073450280631522493c5e283af06ce09545f38563066619fc8898bb90fd620cc3cc83c51f9a055c59881150f0220f42ce809e84ab073450280631522493c5e2836704aa2cc414390e30d3a138c04fcbd9013e25b2143cbdf00c62a444248bcd039a28149278bc506ce06ec5f6842b1c5e3c440c3838310e225b20e9c4e1090506ee03181d303762a440ad850303a607343638063249e1a645e383830cfe3cba0e9c1cd140a018c37a8bc5075e0d9c0e98be722261fc43868a9102b62ee466c92d71662061c739896d019e2dd20e9c0630dea056c0e6838309ee159c2ab8a0502b2023c00e8e2b002e0a0454841cd83a60a1c0e68be6850f0a1c5e28153177205541998bec851305540a5428780c6033c2e141bba3722f9a004c009037509fe004885c8477002411d427d8012536213cc0091db509ce004934c80b7002402d42718012402a132c0091641094e0048bae849f002464142498012291a121c00915f908fe0048c72843b00245c9421b80122e720fbc00918c507ae0048c7c839b074c47281cc83a7055450e8013152107360048bef0ace165c0aa805d02962f120e2cf1f03ce3a92058d41903d60af40e680b1046206b403781d681630af40f59419047e07aca0c82bd03a602c40e681c504e608bc1168375019e01ea0e2c1eb28320af40e6827b035e086c15e81eb04f64104a0c81c5048602c40fb810528320af40f5827b035e08720fbc07b224e24f440b80e7131502c61219419038a07ac15e81d3078a06b413d81cd224a17642f185e1224e0a0c1178067006e077c05881f710c23a142058e4083af075c13d4243819e139a11fc5fb1dfa186a10bd0d7002d07160f59419057a085c77e81c504f6087c1634217842e06b4118c0d10f7108760e6821d05d1086e1ba82e8842f07aca0c82bd03a60f141dc80cf0012073411683750476429449941f7842e24a40fb892a842f085c55884d11575085e26b84cd156502c669c8d971b2636740588da083d70b9c0f583b9077e09c415e81cd03f208bc1158aad0686184456e8a910d022b0c2b291b1275907e604380f1281d07de26b84c9125907ae15e9419039a08f44a980870186428ca078843035a075e89285d9045d074e11e94291fb107461658648838b1764892419f949a025c52a419d81aa007a0cdc0091621064e14f824f04a2094c6ab418d8ada4b9a0c5c0cf001221743f941898a224e5a0c2c00915b105fe9058bf282db01cc311414b95aa052c0a08adc82972a440048ad902a6052c0a7cacf06662a720a5c1530d3a13845618a9d0aca1a9c2fc41418012482c42e412f8dca091c4224121927619e43db8f251f0d02f64e580bd1ede114c7a340bd88ae522a042c085161a1a0457940858cfe1a0c57c402b9de6038c69640278d7a3b4a00fc01302aa182a00cc0090679004e009802700320de47ef8703003e499495e8525113a0a54a2f8ae88033004c93380270242007c1e083e10032029404240198012004c0138121003e0f041f0801924ce0bb405e89a7182e2dac63a8c7f0d4e0f341a883ad056216047e587a307b1007e0fb87ec80334994009c013249e0064473802680330064009856d09ce165a00cc01f002600ac00c926d199e1974013856d0b4614940a98819034204b4036878102ee01041c0846d0f8e089414e86e51f161a9c249402b833e004a00fc01f249e004a00fc0130ada007c2cb8013248e408c0988019004e1494473881909ce43940d08041186a147c3c49268803f004c00c8153003e00ac1ae8681025e33640a58a9d16c203b61e680ec825f0ccc249402b8026054c00c801f004e00ac4c188f311ce2d1419b8c1e80570ecc2b680271b12444c08a87eb03021c241e28231166a25c44738bf523662fda00fc01f1902009c54e89a9005623cc1588b6c805708c43ef8242803f009c5fe8989186608c43eb878511e6239c5a68c25185a025c15c801e802700245f7801300564af401383bb1fc2) (q (ReplayFast.packedGroup 6 0x2d7a0e9c1f715861b8463281d318be15b40db823b03a2008c0c388d106ce33645aa80d118a20ac440785810716018c25c87690eda1dac34086a10d4a3e8438f872b0e121b0c64a88cb1206171c30a863b0df9074e56181d103ee074c08dc4f702364a2406941d383a6316456181b704760744011818725ae3194138938883a7056c60241d183a207dc0e9869d18b107460e881d318b23a9c56141d383a206dc11d81f702b6301490580cd18ca2b0c418856d101e018a0e8cc5f01aa06dc077823a836f06dc0e3cc23007a2b0a0dbc1b70272055462f41b7803e2b0a09cc12301aa03bc09c81b71a9e08ea09cc123027223940c241398246239409185250296054c0678877153a2a0c55b8351038e0dec09c8242836f03bc4e1412383a608fc0db852502960744067814127fe06840a680cd0246095c12a922300bd09560a987d30b2605dc1bd81fb08de2e345838ab917fe33741a641d183a6033c11f8153036e0f4c292814b08864ffc3e981d1244605340668dad053e017c12b81b10b2607ec05e9169020908fe0e980d501de0876911823a83a706140dbc1b701aa03bc10e8a3c836f035407783d3036e062c12441b781aa03bc0db80630d06482c91186990476074c19981531539087629281eb218209840678c69098e138c5b0843b174a3114151842b04a9074e640856d0b2e49b491184e304e2313445384071e99071e29281372a1e2adc565843b1f7906de93381990475053e945847c823b018c08b8ace81df008c077920b01de04740af8525029e320456e887104c9053e1b380ef019e0474066814f02ae1ee40e391f910e2488c5d281b718b1071e1d780cf15062b3c56581c70ace16040e9855709de14a43ce823f1f4214fc23a86cf043a2b0a0e9cacb0b02033c54183af08e608fc294852f0a7a1a7c3778663183213140e9847b0f1d08fe3d087a50e161c342608e731ac2131c537823f0271053e07783af06ce033c08e815f0a4a2a743538265029e2a0c56581c70ace160429793610f421e94239870b0e1a1d742628d61050a2032132d3c5032e03342b68f0104d9071e5658acf085621dc55b40ef823a057c29283d3030a07ac13f82870df2471c43880ef00c62a741c18681038d04761e9811d04fe0a1c37c80ef0dd61a7c659411d819e0994905811d0df6018c1ad8272823b2a0c1e7836715ba158c33f92c111f648543f58063023a04e43cc83bf062509ce0ab85030a4a033c34485011b5a15b48fc89b70df620f4911855700c61a643c0865d18321a0c02280370dde0ce447d82a11aea3c342468c6484cb149454e8333019e140c0af920b019a4f1456e8bb1002215b48fc81830a121e04031869901e6045c3418db2812709fc07740238046024c90589a8838f1a9c79892fd1e5d024e049897b0516071c1328062838f264c2b28279130e008c1398773133e1f942b38755242e071c4d1869f09ee1c8c2ab428b84f2261c049897b06a2099403186810516268c35384b90a7652ca145c2790d8e008c049897b04ca018c139899f21c621244c686810ad2261c1a8815509ee1a742ab8e65225a0e0c24b8cf71c4e3c8a139c279130e0ccc41882731345024e01180930d02018c44689328127054c48c815b134609e44c3836702ae008c499856d111a3364031895111f6267c049895d0f1a0f3c2488fbf132618dc2ce9369107e014a049c02319b2254411880d11332200c04980bb132611d4a1f927484f300f4499427382aa2462132c023126606361e0919910ae063212acf5301f63b8a129c749051907be0f78253089e11247a842539eda115479c41dd8aa2165a0e8d223019a053412b81551092033c121805f03a215b40a5812302ee0dec31182d303b9090e066814d04ae033c3d481530fa6055442488e50d3a052c07d81b10c4607766778ee3089e3bba0e8c14d04c6033412b80cf0f520554424815327fe077402f8593291a0744022831107f9017e0a6824300be1bba121c3df248a46ba11fc26303a1088e3118f1e843b18dc0e941b9a38206e210dd46b1a85079683590f12731077631192970c360b2c77e417fa4221c3c3ea414781e20e5a09fc115086904b601e8184824f0a3c9ec865e81bf169453640db964619145ca4079842a1802021ca6f23862b0a01ec0db00f200f40ac8839136e10440ad924f077609cc32e8127019e36646d6883d0012037c0be81050086139409f84430fa609e434c8e931df63e4469a87111d95049e03c924f0045036e03c924f0046036c01e815502b636641c2894e81b7036c1dd803d014e05f441c89b70822056c0aa82c90b8242ec72a8b1f0fee1f4c11740db877600f4053817d02b2055406f8dad10c64f049ba4079807a20e40aa83bb01aa01e4053817d01b64dd406f82c92175036e01e815b01b61f4c1dd8079014e05f406a815902aa104411d924f223e4dec274823f10c60bfc742805b2782049c5e08c9f06ae090a06dc03d00f2029c06a8411249e2b4c15f84e901be039a03cc3bb007a104406a89b702b60554927812d050609cc32e814709d208fc85b911f26f605fc0be80db00f2455411182270f95051e152811e825b051c01e924f082226dc09682d101be03540aa823b04e61974274823f1c7a37240b08d20828f00f49278411136e04b416880df10ae09cc32e80db81aa13a411f80db1c7a) (ReplayFast.packedGroup 6 0x3a0bfc17f019e061455b80d1189a03bc1258fd7001e063400f89fb07161da47d087670f2648dc96080630ee606dc622853b0a7a046c4018c49017620bc46c8bfe830b003c0bf824b019e3f5c077818482ff05fc55b41858de250320bfc00f19b22d3a0bec83306fe32e2096ccd905b503be0968a29027205f450e818701dd05f609c800f07a604b45508cd91fae06344fd89b7109214940ad811b07061a645138f151db20b5c16d82910506077c39e8eac827304b400780cf156e06344db8cd9179a31345c68139169e056c09182a317fe512c6224139801e0994438823f189104b6007812d156e017e06680cf02aa15b44728ded00bd04b600f8ab682473a9c34e411f82aa23940a541139246025c546409386a62eca048c1131421016e1ab867f02fe1afa016c26f20561ba2014c3b70369006e93887808033048c031401581220e9a007c12d001e006c0c981f2801f047c00a800f0556008c01680290272092402d83490125003e08f802d005204e4124805b0692003c0498022801f005408f817d050600b4014805b05be0bb409c824901aa00640cd9425001e1d9c3b487451fa2061437786f90d5e1aaca268743078e23fc0f5938d0ae22d4a0c2c283005a00a41e6805b05da198c8c8828d05d608dc1d383c5030905f602d802d005204e4127817d0046066c3538dfa82fb00b42198184823f0054016802900b604e4124811f069239cc3b38745002a00b4014811f05460f348658663039a1bb202dc12d00c605f4127818500b63664011417d80c6016c00a813901de092202dc1390336016a049c093030904fe06787d2827304b409c818b004504e606a81fe8127024c0168029016646841e2817d027e07aa016c02d0272008c0a9819a8273061401e801502b604e4127419b8492061c0cd41ff803e06120f7c1ef03e7033c01141ef825a064e0528184805b064c13f802c83670d84031419b825a00520c9c153049100b609686f9050e387419c86ea804351cc010802d1a29051e11a91150455050e306903482471a0416240fd87464722023c147008d03de0c98d5e81e706dc5728645162902de6be8f63091a3cd2057c187177d01e611480791d45025e04b8a6e80ff0efc03f827a81370efc0048909036601fe12e827680c340ac8a586ee808f01cc2718104805b112c693402188ae0812004c02100120b2c16082cd019a02dc0cd80f7039a1bb496a914b211a208a010c2cb23f2011c010866301f603dc377844108d22adc31194a68043011c16582c100424b54846802d09c607ca016c0fb23f22adc165802105824b54846804701ee2124a5340218042011c8fc802d156e03dc42481ee805b008402384e301ee1bbc220846a804300b4023812323f2008416582cd00c201fc7858fc1070d0186165862309c63dcc165862310ee110c016812323f2008416082cd01ee1bbc3009109015d00b602382cb058200b403080fd0136392401082cb05820b3496a908d01e503f622180fd1c520d7c71240fd8886114c22280fd25aa050c3108cc282871efc8938e3081fb394c663843d1c69026e0168e4905960b042638b07008e4b5484681f280c300b40308e4908a20b2c04d8b07098e1844228809b01fa0b0496a91fd028644940db885f090e09a466281ff1bc9050e165914b028503f616092d523fa011c16580fd1f52095458381b70287011c01082cb059a458c12f826b03aa378a04dc2c125aa184426391fd008e050c10380fd04aa119c02391f905960b04953809a840f011c23841f381ee11c20a1c61100420b2c16680f3a29603dc18a821d05f1018601680471c52018407b8cba8137458c52a4061898e0184308804700a211c2030c04705960b0404d80f719760184583409b8896449c70f402d808e00b4711406183fe081c0f98ddd1c1e090c6f8402d808e0b2c160814325aa03ec8fe8061088600b48468e3a80c30b0496a82cb00c2188471d4061805a111c8938e2c805b0b0496a82cb049603540798d4b229600b46f98255256e1de43be90110e2a026c00180f7197e07cc030425588fe449440b424384b6099c1979202828703ec71f407f82c6059c6e18d0f021200dc03f8877028502be06a824302c2059c6dd8eab0212050c0a280af036635cc73d848913a5090e1258ce71a06058c65881090286051405781b3194e335c2449352838b071473a421d84b607520fbc3671755011e07d81f72446011c01082cb059a03341c383890f720efc1708045271a0c6c23e85e723fa207c9b3851328bd07de01091f9024603dc34e891f002d011e2f58047215907561c384090711074e1ac90db13f1048e010821c82073c2478c84891ae102de83888d6804302dc01080f705960b04271815502a607ec0d0846e8043008407b82cb059a02dc91181b70206306c6188b03080e188c6ae8f4722f2419c20f946102ee169419a92908207008409180f7016e488c1888155059610ec311948d0205048e05b91f90511040e0918c48816f0b340c54021804204dc0e980088043008443580f7082a040c43b8008804305040e9800905da140c07b82cb05820b340bb836f0c461be413e81d51a66395c6e980210612208c0cd4021849611fc05b80211b1d074e07d869c83a3154c2cb41c7955a04e456a41b7838e07dc56181d3172a074401181b704760aac0c383d319b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8de078824e8353393c2c982cf1c89062e0ff818a831339f442b851e822b0cfc09040ed9a4a0a2c7af40bf8476003c2b4924d13862884007823b136e06347cd8a4b00c62ccc4f1835d0d0206a404c80ed1426056c0ab8a430b3a431c08a80bf086228f431b8189092906a6510800f031a018c1ae89b7149608ec7cd80cf1a9e27cc51e83cf03522ca2116c4970a29087e677821185163b7a0f7ceef1dbe0a2477141d38a264cf2048c0eb04220acc0e981ef0121084604881ef01d6336452d41d399b22ab2049c1d301262bec1a48af08127436c04940538c46014a0ebc6230595073e6c381b19af20a246be41ada8be048207ec8fd001d004e009860a8117022c17b405380a603f20cecd1b050e348a07eccbb19860a2465e403f9f0e0a247a7402d805a035485b803f02e2036201fc0d5005a42dc01f817501b303a466080d91a9903a607180dd194500fe016803f01aa0a7c007878d012203a4069808f0ace155c27c9379216e1d4412681530fa605dc7ca819d1bbe17a431280dd217903a6016800f007e035414f878d012242dc0a987d301d23e5407e819d845a22dc13d40fd805a00fc048800f053e03543c6815501d23e540bb9379216e1d440d0824d1bbe097c16580dd00321a646c540e981aa034c0478155034242dc0a6817501ce03a40d7821f29a611b411f888109cd03a60ba824d02a61f4c117827b0bb222dc89b88df0dde4a8c32b409181aa1e54124403f801e00b414f803f0a9e024459182af15d9024615282a915c900fe007829f23b500b6007829f02aa00fc11e8233103200b40688091082e0824074824d01fa1a6400c8e4a81fb159c09284150a360fb428f40e9805a0244104829f02aa00fc11e82331032105c46f81ad00d603440a980e325ba093407492a3218611f432b87ff04f6159c62e80190b2634da074c24d082e06b414f86eb0dde45340eb91850e26010423485930aae420c27c80190055024614f8155007e08f41198819005a06b4035815301aa4b7404893351fd21ad40a3822f0ce219ac0b982110a3a08dc273888b2821024601f824d053e055411e8233103200b40d6806b02a60354377914d272a06c41178173116e3f9c336851f2822139c00c82c4807f00b414f854f007e2064016806b001a05540a9819d01aa0a7c0d081cf036203a446f8417241609b406383cb01ce27dc2c9855701220a6412286ef0ffe491430b8c3481d3073c0aa81a1103203a407e41cf82aa20640a981cf05360a5c37686ef207a1ad49398673074e1bc41e540fd80d608bc0d881c1059503a60aa881902a64a5c30d85a9266a176c37586ef24e61bc414c80e881d703ac15982af169503ae57282b1160500b617e829f005a476c01f402d853e206400680d102aa054c0ce80d501d6237c42891db018e039c12e802d01fa08ca12ecfdf233a117c02481731fb900b606a80c7296a197423690df008a207412191c907ca00b42d58ae481d703540aa829f296a03ac40c843b0c460b3411e8fe3077205d416580210fc6010420d84a5092e0972166c62305fe0b3458542ff855e2d6c13c81ff1c61014e0298e25051638c2029c29500a6387a074c3c3142100fe40c82ff05fa01ac0748569033a165c06e80e3194600fc2568cd11a52094453742ffa9d203a60ce80d5018e03a406e8d8101c603740ce80d5018e034440c800d09ce214465142fd85fe067417e42ff833a2ab217ec2b314b50be61bd862285ef126c23e41d183a212d217ac4dd001d0ba646f800e84af169481a4047808e095a173c3b700c50b9645680f285bf478400742118422084c01040bf817e444a16cc5b7261d0b4ea7f91b51cb50656873851d0c060652085c6ed0dd609cc08542cb85963912167ce23054638e2166c1ff1c5d0b2e71782891c450b1e01d82c108410b167b38f75050e3d32160c56724090afe911800e84932c0c124802283cf19746ad8d551ace35940f380f283c33b9475a81e11d05014e22a805280ab015402942bd89ae014a155c4c900a50a9e2298052854711440294295889e014a149c44d00a50a362258052851711240294289888e014a143c44500a509fe217805284fb10b402942798c26014a052c03d0149086e8b4821a84ef057c187413f82a604fa139c535139d09c62e5800e84db023c26a426b86b60d3c57741d386b2074c4e6426983ba41a2133c2d300120b62132c0632a122d2a130c4f702a20ec212fccf322b509762b4827b29a612ea12dca490aad016602c805284af410474e93a90a1e1a4c2118e2b1f5909562b4800e81330264510424f90ae005a124c2b305522e2a033c0670039090e0bb8017047508fea27823780a6186c18e948c843b07347e4830e817b02f42388052840f122c9c842058ad6003a0ffc42b00a507de6de8e1b02c234120f9c357152907ae853801c80f74f1403d41cd839a0da41b28355141107360fb8cd2804311bc01080528377040c6b584871ad906d623594a700a5066ea4680528327101c029418b8a5e150c296405380a6062c60d40e181c2003a0c5c00f1a921bd42cd805d09cd05fe8dc800e82731bd400740ef89ee446a029c00f02722adc0c5817f01de0ea42b4805326d242dc5be40ef87a604e455b817f093a062c07785f483172adc09c817f001e0f4c24e8b8d036e0f3c370818d189a341c0dd4185a3fa) (ReplayFast.packedGroup 6 0x1764154820f01160944012800f0dea09941ea82371c4100ce30c85a5206a06740e880030bb2013478c85db1efe177c74281df0bba3d0401991730e5a1dc475c861905523d5c113804f232a3b9c87780aa809b013400186190b4a40d40e885dd0c323b9c11382cc809b00942ef81d100063a140ce85dd0bb2176c30c85a50b8a077c14f8251045640d4026872d0ee2015406a8079016e0a0c0168088816f077c14f8251009a1cb43b880b71d46465478740b781aa077c14f8251009a1cc43e4872d0ee23adc8ca8f331eb63d6417891170c8e018c6bd847f2a124b6203cc5a5206a4b543728283016e3a8c75d86b91d7901560ef85c50bb617642ee81d1033a000c2ef8e85053e094402687310e9e1cb43b885a50c3208ac81a802501c60adc1418b770576015403c40e3a5aa1b9414182b5016e3a8c1ea8df2816f46547ae8f0f0d723d6a026c04d0346531478140ab85064b547be4055850a3c6a012c1d10006177430c8025042a40b402a408b85663b7202ac0ed1e890096001819d03a218640ef8024809b00cc7fc82dd22e63bac1288f7e80973c0c787828b19f500962ef8e850bba176c2d285c51e8a3afc7c08033034e1cb43b886ed25aa0a0c8ca90351ebd000e00180550045000e07c800f0c3200948168055004618642ee82f7041e06742ef85d90b8a077c27080f5058a000c6858d29194612340db4003873e02ac11c816700960a2c7408d7d016e087c00181a480973cd473f804d043d009681c85a5033a186427f800909d6139c02a85df0bba176c0ef82f7004a16940ce861909fe00242ef85dd0bb2176c0ef808a804b0094026804b1d65009611482c502ce009473f828b1d010096012872f22e5022e2b482cf1a1608a40c8808b058902ae1088ee280ab015430c80d509d6139c2b4847f033a177c2ee85d90bb616942e281df206a0b3c0c480ab04520b140dd82f7032246fc10780e319a234546778d2b031e0bc412894f70c4e36a4396867b1cd9038e07182b883233acc1458ce081570154728821501563a6a0c4c0550bba06247118d0b1d62038c1078ede831301542ee8e51042a02ac74b40558c3206742ee85db0b4a077c10981eb05be40d402a82291ca23bca02ac5d90bba035427384eb0ad20b3c2d29035038611fc2ef85db0b8a01547288e6f1da6034c14182af1556062418c8bbf06a23b7c7718d1f009e064202ac5dd01aa13ac2d2903505ee17642738569059e177c16280551a16022e6688d15006645cc881872c80ab035427584e708fe177c2ee85d90bb6169c02a804b01ae09646bc8e7f011645cca77872d0ee20c847a7818904e509662d290350bbe0a2c7408d7d22e61cd43bd825910ae371217bccc11c460a2c71742df8c32035427586f503d50b3e0478087097907ae30c81ea858b33f4782828b1e2108a67a68f67051634b2109c1c3015507ae06a84eb29a2139a055c0d50c3206742ef829f04561764273802d08ba2f3c86380ab073e29ba055c61909d6139c2b485d90b4e3bf4a0880ab011607aa0cec19d2072084a10fc0250e5e1742109c2130bba0b3c79a42138bba0b3c1148d0b059e17742ec8f490bba177c10f82cf0426077c7118e7f01c6009412887390ba23d2c39687710589084e1098eb0859f1864167828b043e084c11485df0bb2077c0dd8eb31d0253dc025872d0ee23ec47b28f6b25aa1b9414185f71ed10b3e1148d15042608a416f82cf19c10b7e396821f0452177c2ec81df05be53dc69442df84523342167c1df043e013c3b8919521de0a0c11492d51a5506762ef81d1045217740ce8e85043e084c2ec861903be34741668eb71ee2174439687711f62449c7b942cd9e7a34741458f5285530aa47a042c5a32a0a0c96a421f844a08a430c85dd04ae087a0c8c033081a1dd43be87710e0a06440d38e9f05e636aa10fc21f1dc50ae61458ee2856733b41458ee085533d5c1458d20846f32fc1458e2c837706ec69441d18bba176430c85a503a206dc15e8023046e121c1438489206a0aa40788d7e846f18640e881b7057a008c2ee82b9046e02fc0388d0b05263cd211bc6190bba07440db82bd00460ae400484c7046e08a408282b31a160a4c0b088571b7d08de30c81d1036e131c2ef82cd057a08dc10a82c4859b17742ec85b2846f0af40118009098e08dc08242c580460024078822a8573186412b41d18bb21774263800f0ad20742159ccbb0526387a157c6f10db50aa6154828705263432154cf37054e345a150cec50541060e2b68182854b066c818825c833306647ad8d2305163d0a14dc43b0c46066a14bd0c1001d082e105863484bf222c36991a884bb3e0c7b182951a51094e34e800e849f165c007424d8de2003a00ac0150aad08e67a481bb85163d8a0cece8525c200cc684419983323cec1498d1083330a9c0ce40fb88760082004c009037629bc07d800f019e0b7c14f8b4b16460f3c0cc81b723fa2d2c5b68565031a211c031419983760b7c0048b4b019e2c8c1e78a6f053e37b40cc92631a9e02fc0318b6d2a522d820ddc1bb040f003c02f815505be071a0ddc0fb001e43040dd8663019e0b7c14f80bf155a0d9c1d68a8304720f3c12941bb801e03ec8fe82df0dde1a7c05f90c1155a2b741b3869d19662b3a081c103040e06ea124c045032d09165a582b9036d08fe8b48cff0209)) (q (ReplayFast.packedGroup 6 0x65c1224051808e02b4094817d02624af413a83fc808f01c403980651c6601cc02380a9049e0814129817500a1024630481ac80a340d421f81ac808f02440bf813900ca01cc15f8091036a073407f924700e205d4004804703763b4c0a5862303de3bbc94a904104f639bc1cf81fd15c1011e0328073057e02440da81cd01fe491c07180b500e2011c0548050808f03fc038817500e600240e892952082011c07b827b02962d2a028c3d518562c0c61b820300a10246038807302ea0afc0e68cff03a2024409c94b683a33c4478282890445024603982bf19fe02d40388009015207bc1ea81d101223d1a0e8c0b500e60afc67f8009015207bc1ea81d11861073615f807100e6094c004823f039907460c981b6839b188c0e1c1c31e7a3cd41468f468387070c7a982891edd070e14382a31ec106ee071807102ea01cc00480470c4607ba0dac4f702e206720d4c1410cb902461018b02801f024400741a7855e003a01bc037001d0696a77800e834723540074195832a003a0cec2c1001d066e163800e8333439c0074197a49a003a0c8d4d1001d011e023800e831f09a4007401b8036003a08dc11b001d06360ee800e831721dc007418983ca003a0c1c18d001d0606858800e82fb229c007417b9102003a0b6d221001d05ae59e800e82cf4e6400741659076003a0a7cfab001d050e8ed800e82673e94007412da33e003a094d267001d048e92d800e822346640074103a392003a02ec05d001d03b63c0800e81d7438c00740e5a0d6003a071c567001d037e37b800e81b7166c00740d58b32003a062c595001d02ee2c9800e816f15b400740b5801e02d4911807102ea01cc0048e2f016e1a7471c823f050e388a05bc00901fe075c94a846320822074a6e827b15c902d621e800f244601cc0328071001238cc34e8597047e06a2033c1411b61017e3158c1280b7003c004805b02ae033402f84e312aa041441e8aac80bf003c02d815b186e30ac2c08141187e1b140ab8dad019a068404281ff00ce02d426384e1036e11d42b29277098230c43c885670f3e153402f40b5811606d2033c00900ce00e4581806104f2078202fc1ff0b0206dc23a82ab09821e3c3c887170f3e13bc3a0818a80b7003c5fd80cf17160f440a08c3f00be055405f80b70dde1a7c02d8c3102462ab202fc00f185630dc2c08bfb01761bbc34f805f017e0d5c25c80b480bf017c00740bb801e02ec02fc05f155902ee00780cd278a065c0ae8111155a15b4780814f214d02de00780cd17f6050461f80b70ace1a7482184e120c902de0078c31106202d60318183155902ce72381611a5102be00783c5240102b6236819a8157409400740a980e205b2045c0090076022a052c00b006a200a050c803006a04a406240998096008a049c0eb0045024688e939904cd022e0208104810b21d4001862280af0eac394872b1fa21dac1eb405183fe3d8201bc6f507dd005600a825a8023003c0288037003e01442bb805703021e9c8cc80a90021015e0288037016e3e6c2bb803d07460f241e0816b00ae02ec2ce816702f620bca128159214e127c042837f08fe08cc0da9059053a0734311908d27f21f042e2808b013200640fb408b9da23a5442a8dff1d9a33ac072929280af0f041e48051006e3e6c2bb803d218e042406d805709ba0214045866101a2023c16789371502037c30f80e281170f0401e838900a200dc01e808b0122008a045c03d00a200dc05b83a30782015c26e80d30286018431180ed03d216f202bc0510aee165a01bc00909c202d46a78ded1e0204143308037002101460288053801e017c00f4051801e0634045823b007a014406a809100a6015c1bf808504ee37fa042c03d0259015e11d80510116014c06a80b7007a024446186e100ad014e0528051804602140288053011600f405980ad21ba003c2b6882f06fe024c056882f019e0b4c050856d016608ec1e4817b05a24d8425080f302c9024e0cb8180810b014c045823b010a02cc86e80ad019e00f4417850d06fe32e4169826b01250216045823b007a003c05b8085078a230c0be93bd0125021600780b701161b8432e92cd1989014e042800f204a014c7fa808b047600f432e92cd071209dc70b4085801e409402980b71fea022c11d803d0122015e16d865d196e381c02b80f280a7003c8fc808b047600f4029815b06fe0212029c0090f0203340088037020a138c022843b00a5022e04580cf0112003c2b6816b047600f44db865d071203340308085015a143442b882f05a205940fd82e4810b0184066803d04ee26dc2b6865d001205ac3c088030492065c0db8699006e040c15084e302660212045c089001e15b40b5823b007a02dc4db82db0cba0e2413b934100c2022c0bd80f7015e24dc05540af807a06dc2b6934102f60e844db865d0476034413690a70aae0a0406d869904e60d0415080af08b5022e32e82db0116059407592cc82cf15b405d859d093620bc0ac936081db3b3c67582951da9038e21d81ee81b741342888494816f1f349f28780815721540798ed68117022c0b381631955022e67581611b5d022666c800e80f3061c55140558c46000c30d404f89c2003a026c4e3001d012e15e81b68067036c5924025a8a239ba001c5df03a2000c74285db0bba1864019902d042a06640ce804b05e2) (ReplayFast.packedGroup 6 0xee01d8180808f05b4033403b80b600ec0238175032e00dc12a83b909ce011c03b806d10320b5202dc03b02ea01f201dc03b00b6023404980e1024604e401e80e5032e06040a183f3217e095401981c1018e0df41378023005a333407f40998066022c6d6409386e6016c03e408d8272055401d80ad00b60fcc1b9810303120e8c119405b80b600ec0aa843b0012008409a84e680b704e4925800902a605fc0a6807f00b64e2c88f405b8076016c01082f5015a05540048013084e05242d4817727d645f202dc08d00b502462db9420811b0f8c1b9837902aa40642d893eb074e01fe004808d051e034a02dc05b02aa00ec80c80e102fe024202dc2e902aa0fa480c85af0b6211040bb810907ce037c809803b00b602f405d807f1826155c280800b024a464ca4c407f80761fe4180812080b70fa40048067088200ec22c8f168077059c0aa803b00b64cd409c943321f5016e1b9807c8077054c0aa933503120b0c87d400b8246038c02681370152147c349805b028200ec0058147280604a40a981a1256610a4236817500da2144013804f011a024c1df8e1900fd024e04981bd03ea0262065cdb124121972054c0e3049e05040058137028e500c230841508be05dc0a6836f0252007440c842921460234133931900fe024c66680998132079a01dc1370016051c07180d502d6093c27b80a902a22dec349841508b2007429c809b025d009e40c82668017032c0bd800b0836003409b813102ea00ec1298497094e129428993a9261a08647ef88190f1a3bbc0138ef2826304dc0bb837b06f2032c0bd800b08360034071824f094a098421d881926f2099c98d809303a104560d68e4481970be4005817b026e038c7d6803b04420c642878131049d002e042817d026e02a40bd843b001a287423f850302520bb4005806b024620640ce824b0356032c08a8f35031b07fc56541159b520452065ce871b523d1a005c1370a3e1a44071819901aa05ec0be818d255a0c2c31b800d0152002c2638a1d0d2619e4277812901a6032c377869f159607fc2c085310f3a1e847d0870b098214fc3648adc82fb04dc054817706f60a6a0bdc00d0351051e17a818e82572a940c3892c80372aac00d40ef817a03bc01040f980660a5a07ac307028900ee006817700760c9a078c0a9001a2aac05640dd860625c449f834712c502660cf891c80cf131c14b81b715961334011405d80820114076405b81c604ac45440598022071a02ac03309cd014600680590045013e01a90a3015e439201fc03f1ed1003600682bf0066094c0bd404d8066093a006c033009a013c019800c809f40dc0a5404d806602f4006c0f101b60afc00685b3036d00ce07c800900aa013c026809920820144019822f046a0cd48a6403380aa014402d8067009a097407a80090132013c820827b229600cc36881a728c203ca019c0f5001201448a5805500b6019c026825d013200cc027904104f6017406e824328c20e2430380f281bb01440278c190a2a026604c814680cf01440278067019e43ca02dc04d224d0146027804d01ba4104028805500ba0024067805b01f205f400881d914b651bc541417d845e08d419a902881bb014406e814780aa03e405640dd809a40d2028d02f01f2013c2d78c1300aa01442d2804d0132183c056841f1106108c039824306724f1204cc04d109101ce071904280a3013c026805080ab4a5c02680548067013c026803280bf0374011400d827205f40da8cb5028e017c04c800d037610fc03941bb80be139a0dac05f0353139c129414780be003427381c280bf0034033817d028e017c0d44147a06a070a006d04128d640c40dd800d039a075c0da800902fa019c2019035066a051c01989c083af139c0e641d19dde33bc14a8ee2839b094ca3541bba34e3044121419d8f1a0b5c0f7413f827e3c420a3c0bb1116097c88d405f81f20024033817d036a017c0d29035006602b495a888b234e178c258850f028e08bc19a819c836b188c0da84e700ce40d401941b5836a06ec0da888b234e40c4121800d09ce019c067805f21e6069427b8fc102b906ee31180ad00ce40d20dac0f909cd06b666082951c5d06761c393af070501ce0398f770d6e3dba0bec06700a903be0bd843b09ee095c44180ee82f7417420f8cff0b4a40d4010417381c639920a5c2cd0296342c1438d1482970b3414982a71e6904fe78f82891e0904d612a81968263125c0bd407d82720fca005c00b00f9047e6e28dc10512372a08ac2891d0103fe079819f1acd03de945824681df038c0ce800b16c902d61e68c40815313dc0cc409b81c603ba039cf751e9a0a8c7c240718012448a032c00905b501460198155087500ce02380ad00124104019822f046a0dd41be837b019e40a402d85a5023e107a019c141008e02b482080330486220c28b91a70b4a097402880f305f604540ed4051808e090c084800904c609ea019c051008e02b401080090066086c071806500e20a9412e81350082446c04d84f70296016a038c009208218dc13d87cf0bce002431b827b02e622d48e6838080cb04e40048047015a00cc0bf821a8067011c05690410012197412e80f303da0144023865d04ba03cc0aa8047004202ec32e825d015a4104004806506f20914067813f199a51bc156803280cb011c32e825d0296))) (q (q (ReplayFast.packedGroup 6 0x7c126804300f2391a02bd0d70122147a015c015001a007c126815f0cba195c89280b104821bbc06484090672085a00ac01d01d60022006c01d001203ac00e80e302be00349b08c1325461c8a006c01f003a00240af800d00e6093402f80911825003600e801f049a026c015800902be005402180791c2e057c00e8009003e093400a809d070e093404d80730e46304c04781590c660b4400680c526320c1c024402b86ce07ca00fc17f00390026556815f003a007c028809319820214004843b0101007e028801d01c6057c0678aad0126330200ec07b003e015c034801102be007403790e500e90076034818300f6015c0af801d01861bbca0581b300f9007600e8699003200ac725407d8486215c67e8e13013235ba00fc01f00d101ee034815f00f60a5c0038849002501ee0b2806980ae29bc00e8aad159e2b740498367013e2b7c9d1405780ae024c00e8089159e2b744808095016a0f3c0318a9d1f922a0a02bc0891559007600e8205049a042a00ec24d01422ab4257801d014229bc04f83670126057c138806300fa1a0c02b807b00d100764db8ace802b0efc07184f702b6026c0398545002a4cdc17180b701da105420980c5003903b627b819922aa053a062c415082604bc16840b7877e038c00a86ed0dd6461494588bb03290006042843b0001028605b925f018901a6028816e806301a4701401da25a13dc0718031018203dc00e40098012336a00dc0090035019e00480668097002405040238096008a074c0090345036606c802281cf03a4011402d805a008a072c19f0045025e04b802281bf002408940dd8012046a015c02b0045035e004937881ab123c01140d380121b52067c0091cc9033600491208193002488f40c780122872061c009280902f60738022815f0024a2d40ab8012034a054c00922ad029e00490ae8147002485a409f8562008a04ec009018d026606b80228127061c011408d80120b52012c02503a101e60048023030e04ac03c8aaf236629ba036c009047601dc045806d15a6029c16b408b801201d440180ab01a20b5a03bd0a5004501b6004882f1c0a057495d80af0185009e011802d00ee01b4013802481071c8c1ef8c1280d3008c67780d71ac500de1748849010a0452007c00902721bb41db8065238201a401b937b05aa43e4007928e8063002421b85ff02e600c2040c0f1000101ee17a818480eb02dc867406b8c22070a034c1392791019609c9240807700ec0dc405f8266053c20a90d680b32b745678685022e0bb434c803b028a04e46ea404d8cba010c69e40418a32147c27d803f82e24fc201cc45f20b900d6038838880470024011403380820322018c00909ce03ba006c06f0039002615f803303020034066800900ea01a41688058801300340268205040e08ec07c80cf031600cc0048031020a068429b885702b2028c37780990cba4b548c88695006a00e402181611b9900e60268205001a0024019810500620684051865d031600e47234035809a081432e8207047603e402180348073141c4eb4035816632ba018c033009e00340c582bf0116202a017c03b017d007e00680b709ce093a009c00d003e006c04280ac800f129c08880ed078208b40864005a106179c2ab8513027900061658001015a070c0198005017e05d409f83d5002600ec0168926800b02b400081c30066057c938805f039d00060e181ef015a001409f8001015a05c4019845c800b05d438e4001817a070c019809f143a02b40f78343000a372c7b08f4704fe09f40178e8705de001c39687310e661dc480887270062077c1068ec103960c7c03d806b0596000440d8d8680631dc404f81ef04ce0a0c1488f6101524654760402f815a0864a31400785de459c2eb81df04960192002c0bd013e02b40f781c301ba00bc79a80391d02420417781fd0e5a1cc4399877120221c9c0408eb30be20b2c0008f6b03622f3c01a86bb007e018c3d486e500160232000c0310066000408c8193000a001c0e4809d05064122040c1ef015a0834049808080730d0c05681ef038600cc10c8039064e0202017c1c30066287405681ff005e02040098289068602b419380391cfe07f452b402f851203740e18033143a02b40f781df0432083473f80d51d624204017831f0e5a1cc43b89011232a0a0c03d806b015a070c019807b03de027c16b824b0f52139c87c808308fe02740e740bd838602b40f7815f0e3a02f409f40dd9b820a246e240d5851217bc13f8e7f1d621ef40e5409f815a07bc0e1803b017e1c7409f809f017b0b2c0b1811e813f07bc0e1809f015902060068080815304fc05481fd03e2398c1448e6081533a1c0f18ec0812700ec148826680fb047405f405b87d20352027c4690295011e1648142804b081c01284c7008d00960a9820702aa004c02d807d02ea3b9c17a806d00ee024c70a88190f520094005804f011b1bbc3768273011e0692027c20725aa05049bc91251de24e04079402580fa01b41038155002600ec0b8805b011a01dc0ba80931c2a206477382f501ba009496a8141037e4494027827b01fd009603e8077011a00ec036815502e2016c0ba80931c2a1bbc0a093351796430c0df80248127016c03e817500ee40ac82f408d82ea3b4a03ec1550876081c0098a1d031a3b8a02dc08508ca3b9c10382e900cd) (ReplayFast.packedGroup 5 0x22002c053001100060b682f50012014c4248155010a0004253800f000a00440098099052a35f2009c16d05ea031c0c68d148023361c04c8d26800b05b417a825502aa000424b8005018e21240168085004a054c0ba81710152086409088210d3e05b417a8063002207fc6e28e8105e63d9a008c007181602e4615400f82da0bd40aa800104aa125c0028085006e05d4312400d800e000c127802705d2038c3779119029a00840278eaf101600cc02280bd044a3e52001c085000605b401140039ede000c05f8155049e09542a8884901f601ac0b8819a8013000c05f4007805e000e003800d0026000c096815f00120954174824f002a01446608cad19de039c24d84a7010e155c9b08533003602b4008811c8013000c070800d025a002402c82e700060384009801f00fe0e9c0878017234a003c1754017803e000c003800d002e004c096815f003a0b24069838522d6029a00ec007001a005c009801f002a1544001815f003a01fc1d3817904160384096800900b2027403183772632023409380490072518407280f30166013200fc103000500760c080028037038c009815f0aaa13dc9b04015801a001c001805b002d004e004801300060034070812d00b2018a009c00302b60384006815f076e0dac01482e1233622fc0838a0d05b24dda006c00302720032008c623139202aa006c00d02be00440bf8144802300f4001400d800600f40bf8003076e0fbc0af8003076e0fc403f80f4801303f40014007800604e4070803d0322065c0fc80e300b2001c02380650cba333c06f8d90800f000c0b3813902be03349c583f3067200ea001c15f003a002404489b70006006c05280eb0146012c32e808b01a203547018ef101260912001c089052e000c4248013000e01740064003936e022400880dd238e03ac07481a102ae00542368003001a04ec02b851e801b028c0064015882a00cc006c08b01b200c2004c01d001200ac006846104a5003600e80090056105400a800d003e093412982310f72117c344808f0a2a074c121833900ee13b2015c00d02b60684004815f005600fc23680030bbe296c030886704020cc401a403f802a007c126803f0cba010a01fc009003a007c006802b04a6119400a824d02be00fc058823d14b6087403081d5015e071201fc25308ca035c06480cd25aa102486b81af0dde502c864806d0202018a015c02b002a003400f824d003a055c01f82e10082032c0218fc701ae1022020c6ad214100fe0718041007e015e34b84f9033100ae00e800d02b6068400a801f049a00240af846d252e187401580430162035c06486890812015c0604043802a)) (q (ReplayFast.packedGroup 2 0x8240b48305013a025c84681e68007000c0098062800700440078001000e00240a0800b002a02ec001800d004e21b473b86b50ce6019c0d08ee7101649cc0384015801200040078007001605340418557248a14043778ef50b52464483c80c28027001c0028011001e2ab405c8a9c8023054c004400f805a) (q (ReplayFast.packedGroup 1 0x1c0a081b70006036c0bf86ed0dd639dc30193352546015435a9323004e19cc9c58299074e001400c8ef2800b004400480050002003c8a6814120f2) (ReplayFast.packedGroup 0 0x102aa0022000c001018e1a9c0088a9c800300040088009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30795 : (runProg 6 (evenMask 217) (s30795,get4 s30795 0) p30795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h44 h56 h60 h64 h79 h80 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s30795 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3999,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5673,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7426 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u67 67),Z4426,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1147,(R Z5110 u14 14),Z1147,Z1147⟩,⟨Z1925,(R (R Z5848 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u60 Z2959 60),(R (R Z7532 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z395,(R (R Z4714 u56 56) u120 120),Z395,Z395⟩,⟨Z1342,Z5368,Z1342,Z1342⟩,⟨Z2133,Z6834,Z2133,Z2133⟩,⟨Z3322,Z7688,Z3322,Z3322⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4851 u103 103),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5528 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2393 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3651,(R Z7816 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4062,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R (R Z5008 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1760,Z5719,Z1760,Z1760⟩,⟨(R Z2678 u124 124),(R Z7445 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z275,Z4518,Z275,Z275⟩,⟨Z1202,(R Z5138 u14 14),Z1202,Z1202⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨(R u60 Z3002 60),(R Z7577 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z486,(R Z4754 u14 14),Z486,Z486⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2187,Z6858,Z2187,Z2187⟩,⟨Z3399,(R (R Z7713 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z904,Z4887,Z904,Z904⟩,⟨(R u93 Z1485 93),(R Z5564 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),(R Z7196 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5042,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5757 u56 56) u120 120),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2752,(R Z7465 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z294,(R (R Z4575 u56 56) u120 120),Z294,Z294⟩,⟨Z1230,(R Z5160 u14 14),Z1230,Z1230⟩,⟨(R Z1999 u7 7),(R (R (R Z6786 u44 44) u80 80) u108 108),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7612 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z506,(R (R Z4795 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1408 u95 95),Z5455,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2301 45),(R Z6933 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3531,Z7743,Z3531,Z3531⟩⟩,⟨⟨Z934,(R Z4916 u14 14),Z934,Z934⟩,⟨(R u93 Z1532 93),Z5602,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2520 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3793⟩⟩,⟨⟨⟨Z164,Z4306,Z164,Z164⟩,⟨Z1127,(R Z5089 u14 14),Z1127,Z1127⟩,⟨Z1857,Z5805,Z1857,Z1857⟩,⟨(R Z2786 u120 120),Z7491,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z369,(R (R (R Z4635 u56 56) u103 103) u120 120),Z369,Z369⟩,⟨(R u93 Z1281 93),Z5316,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2071,(R (R Z6811 u44 44) u108 108),Z2071,Z2071⟩,⟨(R Z3208 u125 125),Z7652,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z576,Z4826,Z576,Z576⟩,⟨(R u60 Z1429 60),(R (R Z5490 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6974,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3591,(R (R Z7776 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z990,Z4960,Z990,Z990⟩,⟨(R Z1632 u64 64),(R Z5630 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4015,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z4991,Z1018,Z1018⟩,⟨Z1735,(R Z5680 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R Z7431 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4435,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u7 7),(R Z5116 u14 14),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1937,(R (R (R Z6321 u44 44) u80 80) u108 108),Z1937,Z1937⟩,⟨Z2979,(R (R Z7547 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4736,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1347,(R (R Z5386 u56 56) u120 120),Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z6840,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩,⟨⟨Z795,Z4857,Z795,Z795⟩,⟨(R Z1465 u124 124),Z5537,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2457 u44 44),(R (R Z7017 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3675,(R (R Z7824 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R (R Z5017 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1765,(R Z5726 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R Z7449 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z4534,Z282,Z282⟩,⟨Z1207,(R Z5142 u14 14),Z1207,Z1207⟩,⟨Z1964,(R Z6749 u80 80),Z1964,Z1964⟩,⟨(R Z3025 u63 63),Z7583,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z492,(R Z4758 u14 14),Z492,Z492⟩,⟨(R Z1383 u11 11),Z5433,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z2211 u11 11) u44 44),(R (R Z6864 u44 44) u108 108),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,⟨Z3433,Z7718,Z3433,Z3433⟩⟩,⟨⟨Z908,(R (R Z4899 u56 56) u120 120),Z908,Z908⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3735⟩⟩,⟨⟨⟨Z87,(R Z4163 u14 14),Z87,Z87⟩,⟨Z1091,Z5049,Z1091,Z1091⟩,⟨Z1822,(R (R Z5775 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2768,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z298,Z4595,Z298,Z298⟩,⟨Z1238,(R (R Z5166 u14 14) u103 103),Z1238,Z1238⟩,⟨Z2031,(R Z6790 u80 80),Z2031,Z2031⟩,⟨(R Z3179 u64 64),(R Z7622 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z510,Z4802,Z510,Z510⟩,⟨Z1416,Z5459,Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R Z6937 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3540,(R (R Z7749 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z959,Z4939,Z959,Z959⟩,⟨(R u93 Z1536 93),(R Z5609 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z7267,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3813⟩⟩,⟨⟨⟨Z180,Z4327,Z180,Z180⟩,⟨Z1133,(R Z5095 u14 14),Z1133,Z1133⟩,⟨(R Z1866 u108 108),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7496,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z373,(R (R Z4658 u56 56) u120 120),Z373,Z373⟩,⟨(R u93 Z1293 93),(R Z5332 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6817 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7662,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨(R Z586 u11 11),Z4831,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u60 Z1433 60),(R (R Z5499 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z6979,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3615,(R (R Z7780 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z994,Z4968,Z994,Z994⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨(R u113 Z2557 113),(R Z7409 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨Z2628,(R Z7436 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z4451,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u71 Z1180 71),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1946,(R (R Z6601 u44 44) u108 108),Z1946,Z1946⟩,⟨Z2991,(R Z7556 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4740,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1353,(R (R Z5408 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2171,Z6845,Z2171,Z2171⟩,⟨Z3351,(R (R Z7698 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1471 29),Z5553,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7030 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3683,Z7843,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,Z5023,Z1039,Z1039⟩,⟨Z1782,(R (R Z5734 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2720 113),(R Z7455 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,(R (R Z4539 u56 56) u120 120),Z286,Z286⟩,⟨Z1215,(R Z5148 u14 14),Z1215,Z1215⟩,⟨Z1969,Z6760,Z1969,Z1969⟩,⟨(R u127 Z3043 127),(R (R Z7590 u44 44) u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z498,(R Z4763 u14 14),Z498,Z498⟩,⟨(R u75 Z1389 75),(R (R Z5439 u56 56) u120 120),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2215 u11 11),Z6870,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3491,(R Z7732 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z923,(R Z4908 u14 14),Z923,Z923⟩,⟨(R u29 Z1505 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R (R (R Z4176 u14 14) u56 56) u120 120),Z141,Z141⟩,⟨Z1108,(R Z5077 u14 14),Z1108,Z1108⟩,⟨Z1830,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1830,Z1830⟩,⟨Z2778,(R Z7474 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R (R Z4605 u56 56) u120 120),(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1248,(R Z5176 u14 14),Z1248,Z1248⟩,⟨Z2037,(R (R Z6799 u44 44) u108 108),Z2037,Z2037⟩,⟨Z3183,Z7635,Z3183,Z3183⟩⟩,⟨⟨(R u75 Z542 75),(R (R Z4809 u56 56) u120 120),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u60 Z1420 60),Z5471,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R Z6941 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3564,Z7755,Z3564,Z3564⟩⟩,⟨⟨Z971,Z4952,Z971,Z971⟩,⟨(R u29 Z1564 29),(R Z5617 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3854⟩⟩,⟨⟨⟨Z184,(R (R Z4353 u56 56) u120 120),Z184,Z184⟩,⟨Z1138,(R Z5100 u14 14),Z1138,Z1138⟩,⟨(R Z1870 u108 108),(R Z5826 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2933 113),Z7506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u71 Z380 71),Z4667,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1322,Z5341,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6823,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3293 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u75 Z593 75),Z4838,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1444,Z5515,Z1444,Z1444⟩,⟨(R u109 Z2361 109),Z6987,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3619,(R (R Z7798 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z998,Z4973,Z998,Z998⟩,⟨(R (R Z1656 u80 80) u95 95),Z5645,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u49 Z2579 49),(R Z7413 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5004 u103 103),Z1027,Z1027⟩,⟨Z1755,(R (R Z5703 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2670,(R Z7440 u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z268 u14 14),(R Z4483 u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1190 71),(R (R Z5130 u14 14) u103 103),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1953,(R (R Z6635 u44 44) u108 108),Z1953,Z1953⟩,⟨(R Z2995 u124 124),Z7570,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4747 u56 56) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z6852,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3370,Z7707,Z3370,Z3370⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1475 29),(R Z5559 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z7191 u80 80),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),Z5741,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2742,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z290,Z4556,Z290,Z290⟩,⟨(R Z1226 u56 56),(R Z5155 u14 14),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1973,(R Z6782 u80 80),Z1973,Z1973⟩,⟨(R u60 Z3056 60),Z7607,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z502,Z4785,Z502,Z502⟩,⟨(R u75 Z1396 75),Z5447,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6902 u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3498,Z7737,Z3498,Z3498⟩⟩,⟨⟨Z930,(R Z4912 u14 14),Z930,Z930⟩,⟨(R u93 Z1528 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z7243,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩⟩,⟨⟨⟨Z159,Z4270,Z159,Z159⟩,⟨Z1119,(R Z5083 u14 14),Z1119,Z1119⟩,⟨Z1845,(R (R Z5798 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2782 u120 120),(R Z7480 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z365,Z4615,Z365,Z365⟩,⟨(R Z1252 u120 120),(R (R (R Z5183 u14 14) u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2045,(R Z6805 u64 64),Z2045,Z2045⟩,⟨Z3202,Z7640,Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4817,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1424,(R Z5482 u103 103),Z1424,Z1424⟩,⟨Z2329,(R (R Z6952 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3575,Z7772,Z3575,Z3575⟩⟩,⟨⟨(R Z985 u67 67),Z4956,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R Z1628 u64 64),(R (R Z5621 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),(R Z7399 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4363,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1143,(R Z5106 u14 14),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z5838,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩,⟨⟨(R u71 Z386 71),(R (R Z4695 u56 56) u120 120),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1335,Z5350,Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6830,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7677 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4844,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1451,Z5523,Z1451,Z1451⟩,⟨(R u109 Z2365 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3635,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z1002,Z4980,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7418 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3980 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1007,Z4986,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z4427,Z194,Z194⟩,⟨Z1148,(R (R (R Z5111 u14 14) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1930,(R (R Z5853 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u60 Z2962 60),Z7533,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z398,(R (R Z4715 u56 56) u120 120),Z398,Z398⟩,⟨Z1343,(R (R Z5369 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2136,Z6835,Z2136,Z2136⟩,⟨Z3325,Z7689,Z3325,Z3325⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4852,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1462 u124 124),Z5530,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2435,Z7011,Z2435,Z2435⟩,⟨Z3671,(R (R Z7818 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4070,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨Z1761,(R (R Z5721 u56 56) u120 120),Z1761,Z1761⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z276,Z4519,Z276,Z276⟩,⟨Z1203,(R Z5139 u14 14),Z1203,Z1203⟩,⟨Z1961,(R (R Z6724 u44 44) u108 108),Z1961,Z1961⟩,⟨(R u60 Z3003 60),Z7580,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z488,(R Z4755 u14 14),Z488,Z488⟩,⟨Z1375,(R (R Z5427 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6860,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3412,(R (R Z7715 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z905,(R (R Z4890 u56 56) u120 120),Z905,Z905⟩,⟨(R u93 Z1486 93),Z5566,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z7197 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1818,Z1818⟩,⟨Z2753,(R (R Z7467 u64 64) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z295,(R (R Z4576 u56 56) u120 120),Z295,Z295⟩,⟨Z1232,(R (R (R Z5161 u14 14) u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z2001 u7 7),(R Z6787 u80 80),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7615 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z507,Z4799,Z507,Z507⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z6934 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3533,Z7745,Z3533,Z3533⟩⟩,⟨⟨Z936,(R (R (R Z4917 u14 14) u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z7253,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩⟩,⟨⟨⟨Z165,Z4318,Z165,Z165⟩,⟨Z1128,(R Z5090 u14 14),Z1128,Z1128⟩,⟨Z1860,(R (R Z5807 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2787,Z7492,Z2787,Z2787⟩⟩,⟨⟨Z370,(R (R (R Z4636 u56 56) u103 103) u120 120),Z370,Z370⟩,⟨(R u93 Z1286 93),Z5322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,Z6812,Z2074,Z2074⟩,⟨(R Z3209 u125 125),(R (R Z7653 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z577,Z4827,Z577,Z577⟩,⟨Z1430,Z5492,Z1430,Z1430⟩,⟨(R u45 Z2335 45),(R (R Z6975 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3596,(R (R Z7777 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z991,(R (R Z4962 u56 56) u120 120),Z991,Z991⟩,⟨Z1643,Z5632,Z1643,Z1643⟩,⟨(R u113 Z2554 113),(R Z7405 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4019 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1020,Z4993,Z1020,Z1020⟩,⟨Z1736,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R Z7432 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,(R Z5117 u14 14),Z1170,Z1170⟩,⟨Z1940,(R (R (R Z6323 u44 44) u80 80) u108 108),Z1940,Z1940⟩,⟨Z2982,(R (R Z7549 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3335,Z7693,Z3335,Z3335⟩⟩,⟨⟨Z796,Z4859,Z796,Z796⟩,⟨(R u29 Z1468 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7019 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3677,(R (R Z7825 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1036,Z5019,Z1036,Z1036⟩,⟨Z1770,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2713 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z4535,Z283,Z283⟩,⟨Z1209,(R Z5143 u14 14),Z1209,Z1209⟩,⟨Z1965,Z6752,Z1965,Z1965⟩,⟨(R u127 Z3037 127),Z7584,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z495,(R Z4759 u14 14),Z495,Z495⟩,⟨(R Z1384 u11 11),Z5436,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R (R Z2212 u11 11) u44 44),(R (R Z6865 u44 44) u108 108),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨Z3434,Z7724,Z3434,Z3434⟩⟩,⟨⟨Z920,(R Z4905 u14 14),Z920,Z920⟩,⟨(R u29 Z1501 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4171 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5052 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1824,(R (R Z5779 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2769,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z299,Z4602,Z299,Z299⟩,⟨Z1239,(R (R (R (R Z5168 u14 14) u56 56) u103 103) u120 120),Z1239,Z1239⟩,⟨Z2032,Z6793,Z2032,Z2032⟩,⟨(R Z3180 u64 64),Z7624,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z511,Z4804,Z511,Z511⟩,⟨(R u60 Z1417 60),(R (R Z5460 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R Z6938 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3545,(R (R Z7750 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z960,Z4940,Z960,Z960⟩,⟨Z1552,Z5610,Z1552,Z1552⟩,⟨(R u49 Z2525 49),(R (R Z7272 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3816⟩⟩,⟨⟨⟨Z181,Z4343,Z181,Z181⟩,⟨Z1134,(R Z5096 u14 14),Z1134,Z1134⟩,⟨Z1867,(R Z5821 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2921 113),(R Z7500 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z374 u7 7),(R (R Z4659 u56 56) u120 120),(R Z374 u7 7),(R Z374 u7 7)⟩,⟨Z1304,Z5335,Z1304,Z1304⟩,⟨(R (R Z2081 u103 103) u120 120),Z6818,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z7664,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z588 u11 11) u44 44),Z4833,(R (R Z588 u11 11) u44 44),(R (R Z588 u11 11) u44 44)⟩,⟨Z1440,Z5501,Z1440,Z1440⟩,⟨(R u109 Z2358 109),Z6982,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3616,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z995,Z4970,Z995,Z995⟩,⟨(R (R Z1653 u80 80) u95 95),Z5638,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u113 Z2558 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4034 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R (R Z4998 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1752,(R (R Z5694 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u60 Z2648 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z247,(R (R Z4454 u56 56) u120 120),Z247,Z247⟩,⟨Z1181,(R Z5125 u14 14),Z1181,Z1181⟩,⟨Z1948,(R (R Z6603 u44 44) u108 108),Z1948,Z1948⟩,⟨Z2992,Z7558,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4742,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,Z5410,Z1354,Z1354⟩,⟨Z2179,Z6848,Z2179,Z2179⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4872 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1472 29),Z5554,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2475,(R Z7188 u80 80),Z2475,Z2475⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1040,(R (R Z5025 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1783,Z5736,Z1783,Z1783⟩,⟨(R u113 Z2726 113),(R Z7456 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z287,(R (R Z4540 u56 56) u120 120),Z287,Z287⟩,⟨Z1218,(R (R Z5149 u14 14) u103 103),Z1218,Z1218⟩,⟨Z1970,(R Z6779 u80 80),Z1970,Z1970⟩,⟨(R u127 Z3044 127),(R (R Z7598 u44 44) u108 108),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z499,(R (R (R Z4764 u14 14) u56 56) u120 120),Z499,Z499⟩,⟨Z1390,Z5441,Z1390,Z1390⟩,⟨(R u75 Z2230 75),(R Z6873 u64 64),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3493,Z7733,Z3493,Z3493⟩⟩,⟨⟨Z926,(R Z4909 u14 14),Z926,Z926⟩,⟨(R u29 Z1507 29),Z5587,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z7235,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩⟩,⟨⟨⟨Z152,(R Z4183 u14 14),Z152,Z152⟩,⟨Z1111,(R Z5078 u14 14),Z1111,Z1111⟩,⟨Z1831,(R Z5794 u103 103),Z1831,Z1831⟩,⟨Z2779,(R Z7475 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R Z4606 u56 56) u120 120),(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R Z1249 u120 120),(R Z5178 u14 14),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2039,Z6800,Z2039,Z2039⟩,⟨Z3195,(R (R Z7636 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4811,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨Z1421,Z5475,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z6943 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3566,(R (R Z7769 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z980,Z4953,Z980,Z980⟩,⟨Z1606,Z5618,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z7282 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3855⟩⟩,⟨⟨⟨Z185,(R (R Z4354 u56 56) u120 120),Z185,Z185⟩,⟨Z1139,(R Z5102 u14 14),Z1139,Z1139⟩,⟨Z1871,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2934 113),(R Z7511 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u71 Z382 71),Z4675,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1327,Z5345,Z1327,Z1327⟩,⟨(R u45 Z2095 45),Z6826,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3294 127),(R (R Z7670 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u75 Z594 75),Z4840,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1445,Z5516,Z1445,Z1445⟩,⟨(R u109 Z2362 109),Z6988,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3620,(R (R Z7799 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z999,(R (R Z4975 u56 56) u120 120),Z999,Z999⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z5648 u56 56) u120 120),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u49 Z2587 49),(R Z7415 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z5005,Z1028,Z1028⟩,⟨Z1756,(R (R Z5713 u56 56) u120 120),Z1756,Z1756⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7441 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4487,Z270,Z270⟩,⟨(R u71 Z1193 71),(R Z5132 u14 14),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1954,(R Z6716 u80 80),Z1954,Z1954⟩,⟨(R Z2996 u124 124),(R (R Z7571 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z482 u14 14),Z4749,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1358,(R Z5423 u103 103),Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z6853,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3375,Z7708,Z3375,Z3375⟩⟩,⟨⟨Z883,(R Z4881 u103 103),Z883,Z883⟩,⟨(R u29 Z1476 29),(R Z5560 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z7192 u80 80),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4126 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),(R Z5034 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5743 u56 56) u120 120),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2743,(R Z7462 u80 80),Z2743,Z2743⟩⟩,⟨⟨Z291,(R Z4559 u103 103),Z291,Z291⟩,⟨(R Z1227 u56 56),(R (R Z5157 u14 14) u103 103),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1974,(R Z6783 u80 80),Z1974,Z1974⟩,⟨(R u60 Z3061 60),Z7609,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨(R u45 Z2297 45),(R (R Z6910 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3500,Z7738,Z3500,Z3500⟩⟩,⟨⟨Z931,(R (R Z4913 u14 14) u103 103),Z931,Z931⟩,⟨(R u93 Z1529 93),Z5596,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z7244,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3764⟩⟩,⟨⟨⟨Z160,Z4274,Z160,Z160⟩,⟨Z1122,(R (R (R Z5084 u14 14) u56 56) u120 120),Z1122,Z1122⟩,⟨Z1850,Z5800,Z1850,Z1850⟩,⟨(R Z2783 u120 120),(R (R Z7487 u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z366,(R Z4623 u103 103),Z366,Z366⟩,⟨(R Z1253 u120 120),(R Z5185 u14 14),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2048,Z6806,Z2048,Z2048⟩,⟨(R Z3205 u125 125),(R Z7642 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z4818 u103 103),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1425,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z6959,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3578,Z7773,Z3578,Z3578⟩⟩,⟨⟨(R Z986 u67 67),Z4957,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R Z1629 u64 64),Z5623,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7400 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4406 u56 56) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1144,(R (R Z5107 u14 14) u103 103),Z1144,Z1144⟩,⟨(R u109 Z1917 109),(R (R Z5839 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2949 60),Z7518,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u71 Z389 71),(R (R Z4696 u56 56) u120 120),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1336,Z5352,Z1336,Z1336⟩,⟨(R u109 Z2116 109),Z6831,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R Z4845 u56 56) u120 120),Z714,Z714⟩,⟨Z1453,(R Z5524 u103 103),Z1453,Z1453⟩,⟨Z2381,Z7001,Z2381,Z2381⟩,⟨Z3639,Z7803,Z3639,Z3639⟩⟩,⟨⟨Z1003,Z4981,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5659 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7420 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,(R (R Z4987 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1712,(R (R Z5676 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7428 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z218 u7 7),Z4430,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1155,(R Z5113 u14 14),Z1155,Z1155⟩,⟨Z1931,(R (R Z5858 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2965,(R (R Z7539 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z405 u80 80),(R Z4733 u14 14),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1344,Z5377,Z1344,Z1344⟩,⟨Z2144,Z6836,Z2144,Z2144⟩,⟨Z3328,(R (R Z7690 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z722 u77 77),Z4854,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1463 u124 124),Z5533,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2450,Z7013,Z2450,Z2450⟩,⟨Z3672,(R (R Z7820 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,Z5012,Z1033,Z1033⟩,⟨Z1762,Z5723,Z1762,Z1762⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7447 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z277,(R Z4523 u103 103),Z277,Z277⟩,⟨Z1204,(R (R Z5140 u14 14) u103 103),Z1204,Z1204⟩,⟨Z1962,Z6726,Z1962,Z1962⟩,⟨(R u60 Z3007 60),(R (R Z7581 u44 44) u108 108),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z489,(R Z4756 u14 14),Z489,Z489⟩,⟨(R Z1381 u11 11),Z5429,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2189,(R Z6862 u64 64),Z2189,Z2189⟩,⟨Z3413,(R (R Z7716 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z906,(R (R Z4894 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1493 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7199 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5045,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,(R (R Z5770 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2754,(R (R (R Z7468 u44 44) u80 80) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z296,Z4582,Z296,Z296⟩,⟨Z1233,(R Z5163 u14 14),Z1233,Z1233⟩,⟨(R Z2003 u7 7),(R Z6788 u80 80),(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z508,Z4800,Z508,Z508⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R u45 Z2303 45),(R Z6935 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3536,(R Z7747 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z941,(R Z4919 u14 14),Z941,Z941⟩,⟨(R u93 Z1534 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,(R (R Z7258 u44 44) u108 108),Z2522,Z2522⟩,Z3797⟩⟩,⟨⟨⟨Z178,Z4319,Z178,Z178⟩,⟨Z1131,(R Z5093 u14 14),Z1131,Z1131⟩,⟨Z1863,(R (R Z5812 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u127 Z2828 127),(R (R Z7494 u44 44) u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z371,(R Z4643 u103 103),Z371,Z371⟩,⟨(R u93 Z1287 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6813,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3242 127),Z7654,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z579,Z4829,Z579,Z579⟩,⟨(R u60 Z1431 60),Z5494,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),Z6976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3613,(R (R Z7778 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z992,Z4964,Z992,Z992⟩,⟨Z1645,Z5633,Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R Z7406 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R Z4994 u103 103),Z1021,Z1021⟩,⟨Z1737,(R (R Z5689 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R (R Z7433 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4443,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1172 u7 7),(R Z5118 u14 14),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1943,(R Z6337 u80 80),Z1943,Z1943⟩,⟨Z2989,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4738,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5401,Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z6843,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3339,Z7694,Z3339,Z3339⟩⟩,⟨⟨Z797,(R (R Z4864 u56 56) u120 120),Z797,Z797⟩,⟨(R u29 Z1469 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2459 u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3680,(R (R Z7830 u44 44) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4091 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R Z5021 u103 103),Z1037,Z1037⟩,⟨Z1773,(R Z5730 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2714 113),(R Z7453 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z284,Z4536,Z284,Z284⟩,⟨Z1212,(R (R (R Z5144 u14 14) u56 56) u120 120),Z1212,Z1212⟩,⟨Z1966,(R (R Z6757 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u127 Z3038 127),Z7585,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z496,(R (R Z4760 u14 14) u103 103),Z496,Z496⟩,⟨(R Z1385 u11 11),Z5437,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2213 u11 11) u44 44),(R (R Z6866 u44 44) u108 108),(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,⟨Z3488,(R Z7726 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z921,(R Z4906 u14 14),Z921,Z921⟩,⟨(R u29 Z1502 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z7220 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,(R Z5073 u14 14),Z1102,Z1102⟩,⟨Z1825,(R (R Z5784 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2770,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4603,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1241,(R (R Z5170 u14 14) u103 103),Z1241,Z1241⟩,⟨Z2034,Z6794,Z2034,Z2034⟩,⟨(R Z3181 u64 64),Z7633,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z4805 u103 103),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1418,Z5462,Z1418,Z1418⟩,⟨(R u45 Z2308 45),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3546,(R (R Z7751 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z967,Z4941,Z967,Z967⟩,⟨(R u29 Z1554 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R Z7273 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩⟩,⟨⟨⟨Z182,Z4350,Z182,Z182⟩,⟨Z1135,(R Z5097 u14 14),Z1135,Z1135⟩,⟨(R Z1868 u108 108),(R Z5823 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2927 113),Z7501,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z377 u7 7),Z4665,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1307,(R (R Z5336 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2082 u120 120),Z6821,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z7666 u64 64),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z590 u11 11) u44 44),(R (R Z4834 u56 56) u120 120),(R (R Z590 u11 11) u44 44),(R (R Z590 u11 11) u44 44)⟩,⟨Z1441,(R (R Z5504 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2359 109),Z6984,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3617,Z7783,Z3617,Z3617⟩⟩,⟨⟨Z996,(R Z4971 u103 103),Z996,Z996⟩,⟨(R Z1654 u95 95),(R (R Z5639 u56 56) u120 120),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2575,(R Z7411 u80 80),Z2575,Z2575⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4035 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5002,Z1025,Z1025⟩,⟨Z1753,(R (R Z5698 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2651 u56 56),(R Z7438 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z259,(R (R Z4455 u56 56) u120 120),Z259,Z259⟩,⟨(R u71 Z1184 71),(R Z5127 u14 14),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1949,(R (R Z6631 u44 44) u108 108),Z1949,Z1949⟩,⟨(R Z2993 u124 124),Z7567,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z459,(R Z4743 u103 103),Z459,Z459⟩,⟨Z1355,(R (R Z5413 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2180,(R (R Z6849 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3359,Z7702,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4874,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7189 u80 80),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4106 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,Z5027,Z1041,Z1041⟩,⟨Z1789,Z5738,Z1789,Z1789⟩,⟨(R Z2731 u125 125),(R Z7457 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z288,Z4546,Z288,Z288⟩,⟨Z1222,(R Z5150 u14 14),Z1222,Z1222⟩,⟨Z1971,(R Z6780 u80 80),Z1971,Z1971⟩,⟨(R Z3049 u124 124),Z7599,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z500,(R Z4766 u14 14),Z500,Z500⟩,⟨(R u75 Z1394 75),Z5443,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2231 75),Z6875,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3495,(R (R Z7734 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z927,(R Z4910 u14 14),Z927,Z927⟩,⟨(R u29 Z1509 29),Z5589,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R Z7237 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3761⟩⟩,⟨⟨⟨Z154,Z4258,Z154,Z154⟩,⟨Z1114,(R Z5079 u14 14),Z1114,Z1114⟩,⟨Z1834,Z5796,Z1834,Z1834⟩,⟨Z2780,(R Z7476 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z353,(R (R Z4607 u56 56) u120 120),Z353,Z353⟩,⟨(R Z1250 u120 120),(R (R (R Z5179 u14 14) u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,⟨Z3198,Z7637,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4814,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u60 Z1422 60),(R (R Z5477 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z6947,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩,⟨⟨(R Z983 u67 67),Z4954,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1623,Z5619,Z1623,Z1623⟩,⟨(R u49 Z2531 49),(R Z7291 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3858⟩⟩,⟨⟨⟨Z186,(R (R Z4355 u56 56) u120 120),Z186,Z186⟩,⟨Z1141,(R Z5103 u14 14),Z1141,Z1141⟩,⟨(R u45 Z1873 45),(R Z5830 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2939 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u71 Z383 71),(R (R Z4679 u56 56) u120 120),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1329,Z5347,Z1329,Z1329⟩,⟨(R u45 Z2096 45),(R Z6828 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z3300 127),(R (R Z7671 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u75 Z599 75),(R Z4841 u103 103),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1447,(R (R Z5517 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2363 109),Z6989,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3632,(R (R Z7800 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1000,Z4977,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4050 u14 14),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1029,Z5006,Z1029,Z1029⟩,⟨Z1758,(R Z5717 u103 103),Z1758,Z1758⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7443 u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4498 u56 56) u120 120),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1196 u95 95),(R (R (R Z5134 u14 14) u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1956,Z6719,Z1956,Z1956⟩,⟨(R Z2998 u124 124),Z7572,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4752 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1359,Z5424,Z1359,Z1359⟩,⟨(R Z2185 u108 108),(R (R Z6856 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3376,(R Z7711 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z894,Z4884,Z894,Z894⟩,⟨(R u29 Z1477 29),(R Z5561 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2493 49),(R Z7194 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5745,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2744,(R Z7463 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z292,(R Z4560 u103 103),Z292,Z292⟩,⟨Z1228,(R Z5158 u14 14),Z1228,Z1228⟩,⟨Z1975,(R Z6784 u80 80),Z1975,Z1975⟩,⟨(R u60 Z3067 60),Z7610,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z504,Z4787,Z504,Z504⟩,⟨(R u75 Z1402 75),(R (R Z5450 u56 56) u120 120),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u45 Z2298 45),Z6912,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3506,(R (R Z7741 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z932,(R Z4914 u14 14),Z932,Z932⟩,⟨(R u93 Z1530 93),Z5599,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z7245,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3765⟩⟩,⟨⟨⟨Z161,(R (R Z4298 u56 56) u120 120),Z161,Z161⟩,⟨Z1124,(R Z5086 u14 14),Z1124,Z1124⟩,⟨Z1854,Z5802,Z1854,Z1854⟩,⟨(R Z2784 u120 120),Z7489,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z367,(R Z4631 u103 103),Z367,Z367⟩,⟨Z1254,(R (R (R Z5188 u14 14) u56 56) u120 120),Z1254,Z1254⟩,⟨Z2067,Z6807,Z2067,Z2067⟩,⟨(R Z3206 u125 125),Z7644,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R (R Z4822 u56 56) u120 120),(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u60 Z1426 60),(R Z5486 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),(R (R Z6964 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3579,Z7774,Z3579,Z3579⟩⟩,⟨⟨(R Z988 u67 67),(R Z4958 u103 103),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R Z1630 u64 64),(R Z5625 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7401 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4422,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1145,(R Z5108 u14 14),Z1145,Z1145⟩,⟨(R Z1920 u103 103),(R (R Z5843 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2957 60),(R Z7521 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z391,Z4702,Z391,Z391⟩,⟨Z1337,Z5358,Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3318,(R Z7681 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4847,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1456,Z5526,Z1456,Z1456⟩,⟨(R u45 Z2383 45),(R (R Z7002 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3641,Z7808,Z3641,Z3641⟩⟩,⟨⟨Z1004,Z4982,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5661,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1009,Z4989,Z1009,Z1009⟩,⟨Z1723,Z5678,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R Z7429 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4434,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1161,(R Z5115 u14 14),Z1161,Z1161⟩,⟨Z1936,(R (R Z5864 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2978,(R (R Z7546 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z406,Z4735,Z406,Z406⟩,⟨Z1345,(R (R Z5378 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2156,(R Z6838 u64 64),Z2156,Z2156⟩,⟨Z3331,Z7691,Z3331,Z3331⟩⟩,⟨⟨Z794,(R (R Z4855 u56 56) u120 120),Z794,Z794⟩,⟨(R Z1464 u124 124),Z5536,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7016 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3674,(R (R Z7821 u44 44) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z5016,Z1034,Z1034⟩,⟨Z1763,(R Z5725 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2682 49),(R Z7448 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z4527,Z281,Z281⟩,⟨Z1206,(R Z5141 u14 14),Z1206,Z1206⟩,⟨Z1963,Z6727,Z1963,Z1963⟩,⟨(R u60 Z3009 60),Z7582,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z491,(R Z4757 u14 14),Z491,Z491⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨(R Z2210 u44 44),(R (R Z6863 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3417,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z907,Z4896,Z907,Z907⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5570,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u113 Z2507 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4159 u14 14) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z5772,Z1821,Z1821⟩,⟨(R Z2757 u56 56),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z297,(R Z4591 u103 103),Z297,Z297⟩,⟨Z1235,(R (R Z5165 u14 14) u103 103),Z1235,Z1235⟩,⟨Z2030,(R Z6789 u80 80),Z2030,Z2030⟩,⟨Z3158,Z7618,Z3158,Z3158⟩⟩,⟨⟨Z509,Z4801,Z509,Z509⟩,⟨Z1415,Z5458,Z1415,Z1415⟩,⟨(R u45 Z2304 45),(R Z6936 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3539,(R (R Z7748 u44 44) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z957,Z4938,Z957,Z957⟩,⟨(R u93 Z1535 93),Z5606,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3800⟩⟩,⟨⟨⟨Z179,Z4326,Z179,Z179⟩,⟨Z1132,(R (R Z5094 u14 14) u103 103),Z1132,Z1132⟩,⟨(R Z1865 u108 108),(R Z5817 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2831 127),Z7495,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z372,Z4655,Z372,Z372⟩,⟨(R u93 Z1292 93),Z5329,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6814,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7660 u44 44) u108 108),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z582,(R Z4830 u103 103),Z582,Z582⟩,⟨(R u60 Z1432 60),(R (R Z5495 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2356 109),Z6977,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3614,(R (R Z7779 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z993,Z4967,Z993,Z993⟩,⟨Z1647,(R (R Z5634 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u113 Z2556 113),(R Z7408 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z4996,Z1022,Z1022⟩,⟨Z1749,Z5691,Z1749,Z1749⟩,⟨Z2626,(R Z7434 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1177 71),(R (R Z5119 u14 14) u103 103),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1945,Z6449,Z1945,Z1945⟩,⟨Z2990,Z7552,Z2990,Z2990⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4739,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1350,(R (R Z5404 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2170,Z6844,Z2170,Z2170⟩,⟨Z3341,Z7697,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4868 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5551 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7026 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3682,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,Z5022,Z1038,Z1038⟩,⟨Z1774,Z5732,Z1774,Z1774⟩,⟨(R u113 Z2719 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,(R (R Z4538 u56 56) u120 120),Z285,Z285⟩,⟨Z1213,(R Z5146 u14 14),Z1213,Z1213⟩,⟨Z1967,Z6759,Z1967,Z1967⟩,⟨(R u127 Z3042 127),(R Z7587 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z497,(R Z4761 u14 14),Z497,Z497⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨(R (R Z2214 u11 11) u44 44),Z6869,(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨Z3489,(R Z7731 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z922,(R Z4907 u14 14),Z922,Z922⟩,⟨(R u29 Z1504 29),Z5579,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z7227,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4175 u14 14) u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z5076 u14 14),Z1107,Z1107⟩,⟨Z1828,(R Z5789 u103 103),Z1828,Z1828⟩,⟨Z2777,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4604,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1244,(R (R (R Z5174 u14 14) u56 56) u120 120),Z1244,Z1244⟩,⟨Z2035,Z6795,Z2035,Z2035⟩,⟨(R Z3182 u64 64),Z7634,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u75 Z541 75),Z4806,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1419,(R (R Z5469 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z6940 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3547,(R (R Z7752 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z969,Z4947,Z969,Z969⟩,⟨(R u29 Z1555 29),Z5615,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R (R Z7275 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3830⟩⟩,⟨⟨⟨Z183,Z4351,Z183,Z183⟩,⟨Z1137,(R (R (R Z5098 u14 14) u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1869 u108 108),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z378 u7 7),Z4666,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1321,Z5340,Z1321,Z1321⟩,⟨Z2083,(R (R Z6822 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R Z7667 u44 44) u108 108),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4836,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1442,Z5509,Z1442,Z1442⟩,⟨(R u109 Z2360 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3618,(R (R Z7797 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z997,Z4972,Z997,Z997⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5643 u56 56) u120 120),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u49 Z2578 49),(R Z7412 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4036 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,Z5003,Z1026,Z1026⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨Z2664,(R Z7439 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z263,Z4462,Z263,Z263⟩,⟨(R u71 Z1186 71),(R Z5129 u14 14),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1951,(R (R Z6633 u44 44) u108 108),Z1951,Z1951⟩,⟨(R Z2994 u124 124),Z7568,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z475,Z4744,Z475,Z475⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨Z2182,Z6851,Z2182,Z2182⟩,⟨Z3361,(R (R Z7705 u44 44) u108 108),Z3361,Z3361⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4876 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1474 29),Z5557,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z7190 u80 80),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4107 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R Z5030 u103 103),Z1042,Z1042⟩,⟨Z1799,(R (R Z5739 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2734,(R Z7458 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z289,Z4547,Z289,Z289⟩,⟨(R Z1224 u56 56),(R (R (R Z5153 u14 14) u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1972,(R Z6781 u80 80),Z1972,Z1972⟩,⟨(R u60 Z3054 60),(R (R Z7605 u44 44) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z501,Z4784,Z501,Z501⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨(R u75 Z2235 75),(R Z6882 u64 64),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3496,Z7736,Z3496,Z3496⟩⟩,⟨⟨Z929,(R Z4911 u14 14),Z929,Z929⟩,⟨(R u93 Z1527 93),Z5593,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨Z1117,(R (R Z5080 u14 14) u103 103),Z1117,Z1117⟩,⟨Z1837,Z5797,Z1837,Z1837⟩,⟨(R Z2781 u120 120),(R (R Z7478 u64 64) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z364,(R (R Z4608 u56 56) u120 120),Z364,Z364⟩,⟨(R Z1251 u120 120),(R Z5181 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2043,Z6802,Z2043,Z2043⟩,⟨Z3199,Z7638,Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4815,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u60 Z1423 60),Z5479,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6948,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3574,Z7771,Z3574,Z3574⟩⟩,⟨⟨Z984,Z4955,Z984,Z984⟩,⟨Z1627,Z5620,Z1627,Z1627⟩,⟨(R u49 Z2532 49),(R Z7398 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3859⟩⟩,⟨⟨⟨Z187,Z4362,Z187,Z187⟩,⟨Z1142,(R Z5104 u14 14),Z1142,Z1142⟩,⟨(R u109 Z1905 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2942 u125 125),Z7516,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u71 Z385 71),(R (R Z4694 u56 56) u120 120),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1330,(R (R Z5348 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6829,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3306,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4842,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1450,Z5519,Z1450,Z1450⟩,⟨(R u109 Z2364 109),(R Z6991 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3633,(R (R Z7801 u44 44) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1001,Z4979,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5655 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7417 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,⟨Z1030,Z5007,Z1030,Z1030⟩,⟨Z1759,Z5718,Z1759,Z1759⟩,⟨(R Z2677 u120 120),(R Z7444 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z273 u14 14),Z4517,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1201,(R Z5136 u14 14),Z1201,Z1201⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨Z2999,Z7575,Z2999,Z2999⟩⟩,⟨⟨(R Z485 u14 14),(R Z4753 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R Z2186 u108 108),Z6857,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3395,(R (R Z7712 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z900,(R (R Z4885 u56 56) u120 120),Z900,Z900⟩,⟨(R u29 Z1483 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5040,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u67 67),(R (R Z5748 u56 56) u120 120),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2751,(R Z7464 u80 80),Z2751,Z2751⟩⟩,⟨⟨Z293,(R (R Z4574 u56 56) u120 120),Z293,Z293⟩,⟨Z1229,(R Z5159 u14 14),Z1229,Z1229⟩,⟨Z1976,(R Z6785 u80 80),Z1976,Z1976⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7611 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z505,Z4788,Z505,Z505⟩,⟨(R u75 Z1406 75),Z5452,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u45 Z2299 45),(R Z6932 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3528,Z7742,Z3528,Z3528⟩⟩,⟨⟨Z933,(R Z4915 u14 14),Z933,Z933⟩,⟨(R u93 Z1531 93),Z5601,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z7248,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3773⟩⟩,⟨⟨⟨Z162,(R (R Z4300 u56 56) u120 120),Z162,Z162⟩,⟨Z1125,(R Z5088 u14 14),Z1125,Z1125⟩,⟨Z1856,(R (R Z5803 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2785,Z7490,Z2785,Z2785⟩⟩,⟨⟨Z368,(R (R (R Z4634 u56 56) u103 103) u120 120),Z368,Z368⟩,⟨(R u29 Z1255 29),Z5313,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2069,Z6810,Z2069,Z2069⟩,⟨(R Z3207 u125 125),(R (R Z7645 u44 44) u108 108),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z565,Z4824,Z565,Z565⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨(R u45 Z2332 45),Z6971,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3589,(R Z7775 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z989,Z4959,Z989,Z989⟩,⟨(R Z1631 u64 64),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7402 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4423,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1146,(R Z5109 u14 14),Z1146,Z1146⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u60 Z2958 60),(R (R Z7524 u44 44) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z392,Z4703,Z392,Z392⟩,⟨Z1341,(R (R Z5359 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3320,(R Z7686 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4850,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1460,Z5527,Z1460,Z1460⟩,⟨(R u45 Z2384 45),Z7004,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3642,Z7809,Z3642,Z3642⟩⟩,⟨⟨Z1005,(R Z4983 u103 103),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5668 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7423 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30795 ok30795)
