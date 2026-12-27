import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 16846323828) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 86871082516496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 9371900847131911159852) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1130534364192292972) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574767)) (node (node (lf 96217938911367) (lf 7895990173451506008088) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174620817) (lf 7896161326730020814902) (lf 16174620817) (lf 16174620817)) (node (lf 102762089264516544363790356) (lf 17181016076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050111280234678)) (node (node (lf 84023517546408279848181766) (lf 100066027552796) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 12348686392) (lf 761941) (lf 761941)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 100066832859176) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 1130538757407031332) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 8560172056890246201400) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 7379481334988652527632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068316684945203691532) (lf 7896026214343152943150) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514207752328) (lf 9127460872) (lf 110514207752328) (lf 110514207752328)) (lf 62129856946281)) (node (node (lf 9731956873) (lf 116558433779736) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 9530114062) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099733975230)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 882790748511567884) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 13288210502) (lf 17114603743) (lf 17114603743)) (lf 3506477))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565910847266820) (lf 138001058037816) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282160193960348811304) (lf 8707908145663846449220) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1946296333) (lf 9371810759746200797200) (lf 1946296333) (lf 1946296333)) (node (lf 25841409253391) (lf 9372026949020989390894) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 8707610875103090622472) (lf 16040681671) (lf 16040681671)) (lf 7986913395)) (node (node (lf 83418980840616371656237060) (lf 86871887822876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 828743700665794580) (lf 53332287348761) (lf 53332287348761)) (lf 3318163)) (node (node (lf 48932092846089) (lf 7084324430306089467934) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 137998642118676) (lf 516139) (lf 516139)) (node (lf 140752589668572) (lf 16375513176) (lf 140752589668572) (lf 140752589668572)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 5829873768000938803216) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 7084369473998944649260) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430052551) (lf 1130533262130511942) (lf 14430052551) (lf 14430052551)) (node (lf 16040943819) (lf 1099005860212703320) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 85772107743256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745468561) (lf 117659824472116) (lf 11745468561) (lf 11745468561)) (node (lf 7583965201) (lf 140746615816200) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 117110136283269) (lf 7084333436405832597532) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 108862657576996) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 1302683) (lf 7379562407478526738462) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 16845668388) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 747687704002871332) (lf 1876069) (lf 1876069)) (lf 3342663)))) (node (node (node (node (lf 1161938600137375748) (lf 3539297) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 122606218043535) (lf 94569274638376) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 16846340214) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 8560181054193896308774) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 7379454313390888255504) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 123156845821996) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 140754334695542) (lf 57730333745221) (lf 57730333745221)) (lf 13503584176538450182190)) (node (node (lf 6420178585566483398790) (lf 98966247473176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080959579624636560) (lf 131953610063926) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 134705007206597) (lf 882782498147827724) (lf 134705007206597) (lf 134705007206597)) (lf 1040507)) (node (node (lf 87421443301511) (lf 8855301932278463594524) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 1044920334828765192) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 130854232637496) (lf 15101304989) (lf 15101304989)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 105564391079976) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 137999850012710) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 1062950674377605176) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 9371729694952907980816) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 7822284274044454305838) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127556839309448) (lf 135249057988616) (lf 127556839309448) (lf 127556839309448)) (lf 1657386792662171728)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 117660629778496) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 135249460641806) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304358904001)) (node (node (lf 7896026205551489900678) (lf 1277980) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107875993) (lf 1130533258238197772) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038111) (lf 135253218738246) (lf 14967038111) (lf 14967038111)) (lf 3195187))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 139649252048936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 1130537659237564472) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789388489) (lf 1062958370959065158) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720907) (lf 109960827043856) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 7379517383576880857140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 1153022668803866632) (lf 16040648847) (lf 16040648847)) (lf 16577880275)) (node (node (lf 99516339626131) (lf 6641584557038233780252) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 9371909876321398472788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 1044916484390453268) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 101715094462613) (lf 94568603549726) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 1130538756333289492) (lf 1548467) (lf 1548467)) (node (lf 17181712604) (lf 135255500439656) (lf 17181712604) (lf 17181712604)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 7822122127965194256400) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 100067101294636) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 16845045840) (lf 15503909063) (lf 15503909063)) (lf 62129722712109)) (node (node (lf 25840603750411) (lf 86871619387416) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174669993) (lf 9372026952319524274228) (lf 16174669993) (lf 16174669993)) (node (lf 14430150867) (lf 1153049057083326472) (lf 14430150867) (lf 14430150867)) (lf 13798732086116386258998)) (node (node (lf 7822230218758660702340) (lf 95667980976156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 129753378816036) (lf 1827019) (lf 1827019)) (lf 3277079)) (node (node (lf 10478164980977407000588) (lf 105563719991326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 16845930564) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 8560118002699601379364) (lf 7047258149) (lf 7047258149)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 95668786282536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 1130494776941264932) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 140748629082150) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 6641602564839673528336) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 82472499068936) (lf 48933703852041) (lf 48933703852041)) (lf 17114734831)) (node (node (lf 44531361898505) (lf 100065759117336) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 76971720179724) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089087)) (node (node (lf 118207768879239) (lf 109961632350236) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558569) (lf 1130537656016338952) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338135) (lf 108864805060676) (lf 6510338135) (lf 6510338135)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 8855337967672552390696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 175926223028280) (lf 1130533259983028262) (lf 175926223028280) (lf 175926223028280)) (node (lf 15503777959) (lf 8707908139066776682552) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 9371756716550672252944) (lf 11476787339) (lf 11476787339)) (node (lf 12684992677) (lf 109962840309806) (lf 12684992677) (lf 12684992677)) (node (lf 15772246155) (lf 738665111585325064) (lf 15772246155) (lf 15772246155)) (lf 16175194345)) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 1572928) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 101165002326036) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304291786944)) (node (node (lf 31337759301653) (lf 6420223629252828135454) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 1130512367651176462) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843297) (lf 15838576720) (lf 1843297) (lf 1843297)) (lf 3178809))) (node (node (node (lf 2617434119) (lf 6641512492847125954576) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 95669054717996) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404100) (lf 138001863278660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1080992019110461640) (lf 130849266401360) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 117657408552976) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419407) (lf 7896071253637961613364) (lf 11745419407) (lf 11745419407)) (node (lf 130856783528078) (lf 8707745983091911983112) (lf 130856783528078) (lf 130856783528078)) (lf 13724904574675183108148)) (node (node (lf 99516339658901) (lf 92369446043676) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 10067050518) (lf 761931) (lf 761931)) (lf 3260681)) (node (node (lf 84122707067016) (lf 95668115193886) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564851) (lf 1130511268676403222) (lf 1564851) (lf 1564851)) (node (lf 1594336947366314084) (lf 17181802604) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260741))) (node (node (node (lf 40133315338247) (lf 6198817656675055681552) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637749927) (lf 105564659515436) (lf 15637749927) (lf 15637749927)) (node (lf 48933166964805) (lf 138004547862616) (lf 48933166964805) (lf 48933166964805)) (lf 132507057823917)) (node (node (lf 9731956875) (lf 6420241640352802766872) (lf 9731956875) (lf 9731956875)) (node (lf 12953428137) (lf 7822284278442500816950) (lf 12953428137) (lf 12953428137)) (node (lf 14430134419) (lf 91268860657676) (lf 14430134419) (lf 14430134419)) (lf 140204310421687)) (node (node (lf 30238247673875) (lf 7896017197248293535772) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 11140726822) (lf 2056403) (lf 2056403)) (lf 3391773)) (node (node (lf 121506572181645) (lf 8855392005370522796062) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 1269848) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 882795692824231972) (lf 7852564517) (lf 7852564517)) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 10773348923201055662084) (lf 98967321215016) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17114341567) (lf 1130512369127571492) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 1153051258119880742) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261243017) (lf 94567664025616) (lf 110512261243017) (lf 110512261243017)) (node (lf 15771984011) (lf 9371756733043346669614) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 91268592222216) (lf 110514274869385) (lf 110514274869385)) (lf 17114718439)) (node (node (lf 1225023080250851336) (lf 105563317338136) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308936883) (lf 7896161332227578953792) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 140746884251660) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358953199)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 10403020812) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 129755526299716) (lf 6376054815) (lf 6376054815)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 116559507521576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248559289) (lf 140754334040102) (lf 17248559289) (lf 17248559289)) (node (lf 13282160193960349040712) (lf 1062957271447371844) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140957195) (lf 9371765723749927010320) (lf 1140957195) (lf 1140957195)) (node (lf 15906218125) (lf 117659421818926) (lf 15906218125) (lf 15906218125)) (node (lf 5436383245) (lf 6789149491433807593480) (lf 5436383245) (lf 5436383245)) (lf 17248952557)) (node (node (lf 46732801155093) (lf 6715326497336932417564) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 117661166649416) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 134150351650836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303352131776)) (node (node (lf 48932092846103) (lf 9371702681051725103134) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 1130494775867523092) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348696) (lf 2097232) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 7895891089861657165840) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 8855247897879028072492) (lf 57728185999399) (lf 57728185999399)) (node (lf 1468220762355195910) (lf 1130538759554515012) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1080992019110232232) (lf 1099008059235991632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 702640716170477700) (lf 1179664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 8707754990291166740488) (lf 7583965257) (lf 7583965257)) (lf 134706416615604)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258023) (lf 9372026971011221946454) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 7305658333195195957270) (lf 680011) (lf 680011)) (lf 3244303)) (node (node (lf 101165338624136) (lf 7084369466302363254814) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 1130533258909286422) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 17181868148) (lf 1925351) (lf 1925351)) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 6715326490739862650896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342749833) (lf 109962706092076) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874311) (lf 1130534363923857512) (lf 57729796874311) (lf 57729796874311)) (lf 131957302050988)) (node (node (lf 11745239183) (lf 94568200896536) (lf 11745239183) (lf 11745239183)) (node (lf 16174817453) (lf 105565330604086) (lf 16174817453) (lf 16174817453)) (node (lf 64327403610181) (lf 9395961868) (lf 64327403610181) (lf 64327403610181)) (lf 140204310192311)) (node (node (lf 47832447049751) (lf 7084369465202851627036) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1130493675550572552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 135251071254566) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 990895282651873420) (lf 117658348077086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 15838961772) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 8707908128071660404772) (lf 15638241477) (lf 15638241477)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 1294366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 16509747227) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 8707691956389057855526) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209028) (lf 9371657637358869921808) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12416524425) (lf 117659287601196) (lf 12416524425) (lf 12416524425)) (node (lf 48933703852101) (lf 1130537662727225452) (lf 48933703852101) (lf 48933703852101)) (lf 69826438324271)) (node (node (lf 10671480967) (lf 95667712540696) (lf 10671480967) (lf 10671480967)) (node (lf 16174817425) (lf 116560447045686) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400632852) (lf 747674509326467084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1112522164304265398)) (node (node (lf 87421443301523) (lf 9371765730346996776988) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 1130512367248523272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 12348751928) (lf 6241820701) (lf 6241820701)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 9371765736944066543656) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 1130504672680280102) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 8707746009480191049784) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 7822203192758487072784) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865973856059428) (lf 100067235512366) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 9127526408) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946257)) (node (node (lf 9731940489) (lf 9371900836136794882072) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 9371900858127027437632) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9530179598) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099197104318)) (node (node (lf 7895918115861830975622) (lf 9371909845535072895004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974313) (lf 1130512367516958732) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321375) (lf 13288276038) (lf 15101321375) (lf 15101321375)) (lf 3522861))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 131952670539816) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 1130531062167699512) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960214593576) (lf 108857557385286) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3020038157) (lf 7822320286348798918672) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 1425454) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 1153012773199069192) (lf 13624729743) (lf 13624729743)) (lf 7986896947)) (node (node (lf 86321931657363) (lf 86871887822876) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 1638472) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 891794095985967124) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 7379472335485979164702) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 1130533258775068692) (lf 417835) (lf 417835)) (node (lf 15101313244) (lf 16509747288) (lf 15101313244) (lf 15101313244)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 6346382602065745772560) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 7822239236948668891180) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1130534361642156102) (lf 15503794375) (lf 15503794375)) (lf 16040943787)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 16174669997) (lf 9371909858729212428340) (lf 16174669997) (lf 16174669997)) (node (lf 53331750363153) (lf 1044909887320686600) (lf 53331750363153) (lf 53331750363153)) (lf 69826975260759)) (node (node (lf 6641530511650192507012) (lf 7379481341585722294300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 131956428636256) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 11006509092) (lf 2056413) (lf 2056413)) (lf 3178773)) (node (node (lf 1269907) (lf 7896071241543333707806) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 11141341222) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 8560036937906308562980) (lf 7315726437) (lf 7315726437)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 94569274638376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 2097307) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 91265371340838) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 92368640737296) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 131952938975276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 76974940848136) (lf 48933166948361) (lf 48933166948361)) (lf 16175194347)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (node (lf 1080969475363537040) (lf 131953610063926) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510330671253) (lf 882782498684698636) (lf 121510330671253) (lf 121510330671253)) (lf 2089211)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 1130531058946473992) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 134152767569976) (lf 14832803997) (lf 14832803997)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 105564391079976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441187619047702584) (lf 137999850078246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 1071957873766563896) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 6715425569931664982032) (lf 9597722763) (lf 9597722763)) (node (lf 11611234469) (lf 7896071250339426730030) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 17180983304) (lf 1663051) (lf 1663051)) (lf 1657386792662138960)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 117660629778496) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 17181032462) (lf 135804116164807) (lf 135804116164807)) (lf 141304358772929)) (node (node (lf 7896026205551422750854) (lf 139648446742556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1130537656284774412) (lf 106115288703129) (lf 106115288703129)) (node (lf 2089183) (lf 17181491270) (lf 2089183) (lf 2089183)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 5756068777307456864272) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981128999046) (lf 139649252048936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125358554284229) (lf 1130538758749208632) (lf 125358554284229) (lf 125358554284229)) (node (lf 132506789388457) (lf 8707908146763358076998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 9371846788543219826704) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 11745452199) (lf 11745452199)) (node (lf 130856783528134) (lf 882780299124572168) (lf 130856783528134) (lf 130856783528134)) (lf 16577880243)) (node (node (lf 117108525670547) (lf 6715371533333206204444) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 131955623329876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 101165136543766) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3547567)) (node (node (lf 101715094462601) (lf 9371720695450234617886) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 16845553686) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 17181769832) (lf 843877) (lf 843877)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 9371765739143089799212) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 138004279394384) (lf 14430036103) (lf 14430036103)) (lf 7584194605)) (node (node (lf 9961376916589078724614) (lf 86871619387416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953444497) (lf 1474612) (lf 12953444497) (lf 12953444497)) (node (lf 16309199059) (lf 9003074032256896827400) (lf 16309199059) (lf 16309199059)) (lf 13798700558169410289718)) (node (node (lf 7822230220957683957892) (lf 95667980976156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 2080894) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 135250937036836) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 10478164998020038606868) (lf 9371810767442782191646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 16845946950) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 8707691955289546227748) (lf 7315693637) (lf 7315693637)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9371729708147047514152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 1130504672546062372) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1044926379995103270) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111941) (lf 7084324422609508073488) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 139649520484396) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 6124994647185017716744) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735727)) (node (node (lf 44531361882121) (lf 7822284261949826400280) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158069854226) (lf 139650191573046) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1098999269653364884) (lf 1044912086343876620) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902529086)) (node (node (lf 118209782161559) (lf 109961632350236) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 1130538755527983112) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 13153992772) (lf 8523620447) (lf 8523620447)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 109962437656616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 175926223011896) (lf 1130534359494672422) (lf 175926223011896) (lf 175926223011896)) (node (lf 9076870068535266164902) (lf 1153049060304551992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 7822239221555506102288) (lf 13624270987) (lf 13624270987)) (node (lf 11611185293) (lf 7896161322331974303790) (lf 11611185293) (lf 11611185293)) (node (lf 5436432453) (lf 8560027915313891016712) (lf 5436432453) (lf 5436432453)) (lf 17248952559)) (node (node (lf 1220629) (lf 6198817663272125448220) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 107762072190996) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304291655872)) (node (node (lf 48929945346069) (lf 7084306415907579953182) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 137998239465486) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332690018385) (lf 15972810832) (lf 53332690018385) (lf 53332690018385)) (lf 3211577))) (node (node (node (lf 4764917767) (lf 6715299469142098378768) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 95669054717996) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554259588) (lf 138001863344196) (lf 125358554259588) (lf 125358554259588)) (node (lf 1080992019110461608) (lf 135247849783376) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8855301945472603127860) (lf 16040452263) (lf 16040452263)) (node (lf 130856783495310) (lf 891787498379329544) (lf 130856783495310) (lf 130856783495310)) (lf 134706483601589)) (node (node (lf 117108525703317) (lf 9371702679952213475356) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 127553416003606) (lf 778315) (lf 778315)) (lf 3293449)) (node (node (lf 101165338640532) (lf 9371729702649489375262) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 1130512368188047382) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 135255903092846) (lf 1892581) (lf 1892581)) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 6346391609265000529936) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 105564659515436) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 138004682096728) (lf 57729259987013) (lf 57729259987013)) (lf 131957302051044)) (node (node (lf 87420906365063) (lf 6641602569237720039448) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611218065) (lf 7896071254737473241142) (lf 11611218065) (lf 11611218065)) (node (lf 16309182611) (lf 101164465455116) (lf 16309182611) (lf 16309182611)) (lf 135805995245751)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 1130485978969063432) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 11140792358) (lf 2056395) (lf 2056395)) (lf 3440925)) (node (node (lf 846763051944411276) (lf 116558836432926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 2056280) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 891802892078989348) (lf 6778560549) (lf 6778560549)) (lf 3178841)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 10773348927599102173188) (lf 7084369471799921393704) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819292335) (lf 137999715860516) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 7305793459875714990136) (lf 7986798631) (lf 7986798631))) (node (node (lf 6198790635083801870468) (lf 94567664025616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438154) (lf 7084369475098456277038) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147913) (lf 101164197019656) (lf 128106595147913) (lf 128106595147913)) (lf 17114718383)) (node (node (lf 1225023080250834952) (lf 105563317338136) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282388627) (lf 8265096213702441074752) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1044912086343942156) (lf 1761367) (lf 1761367)) (lf 141304358953151)) (node (node (lf 100615985488007) (lf 116558702215196) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 16845471756) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523603999) (lf 134153572876356) (lf 8523603999) (lf 8523603999)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 117659019165736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1153027620231151800) (lf 1130511270958104632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 140750642348100) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740957888523) (lf 7896071233846752313360) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315529741) (lf 7305658325498614562824) (lf 7315529741) (lf 7315529741)) (lf 17248952553)) (node (node (lf 46732801187861) (lf 7084261378811794538524) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 117661166649416) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 135249863294996) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 31337759285257) (lf 6420241643651337650206) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 1130504671472320532) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 15570108504) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229558448218118) (lf 138001997496390) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1080992018976014504) (lf 140753326932048) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 139647641436176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 109963242962996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 74772696924168) (lf 5436416017) (lf 5436416017)) (lf 134706416484532)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1753174) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 828744800177422358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408145)) (node (node (lf 237595) (lf 100066161770526) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1130534358420930582) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 17181884534) (lf 1990887) (lf 1990887)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 7084261372214724771856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749925) (lf 7896161321232462676012) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453641) (lf 1130537662458789992) (lf 44535120453641) (lf 44535120453641)) (lf 130307833233580)) (node (node (lf 96217938911371) (lf 94568200896536) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174653585) (lf 9371810780636921724982) (lf 16174653585) (lf 16174653585)) (node (lf 48933972254741) (lf 127552744914956) (lf 48933972254741) (lf 48933972254741)) (lf 135805189939383)) (node (node (lf 84022336846697872777953286) (lf 7379517370382741323804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 747682759421771784) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 17181229094) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 8117414155484147122316) (lf 117658348077086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 16846258284) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15638241445) (lf 1153049058962374692) (lf 15638241445) (lf 15638241445)) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 16510050422) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 1153022670817132582) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 6641584550441164013584) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637881001) (lf 117659287601196) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 1130538762373087342) (lf 57729796874309) (lf 57729796874309)) (lf 13503584177088541573222)) (node (node (lf 11745222791) (lf 95667712540696) (lf 11745222791) (lf 11745222791)) (node (lf 864786797510852752) (lf 9371900852629469298742) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 134704470319301) (lf 828739302619283468) (lf 134704470319301) (lf 134704470319301)) (lf 1144050110474928310)) (node (node (lf 100615582834835) (lf 7822284264148849655836) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 137997836746760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 127555697705016) (lf 761885) (lf 761885)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 7822284270745919422504) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 1130511269750145062) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 101160975990840) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 95667175669776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532857727317475340) (lf 100067235512366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 127552476479496) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913489)) (node (node (lf 79724123619464) (lf 117657945423896) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 8265105220901695832128) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 129751902421006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9408965512754617893054)) (node (node (lf 7896026205551489900690) (lf 131951865233436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 85221547048972) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 127556637229126) (lf 1827031) (lf 1827031)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 819750800968704134) (lf 131952670539816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111478853765) (lf 1130533261190987832) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 1044943972181082182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957888517) (lf 8855337954478412857360) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 139649654702126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681615) (lf 8560117987306438590472) (lf 16040681615) (lf 16040681615)) (lf 16577896691)) (node (node (lf 99516071190675) (lf 9371657643955939688476) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 139651399532616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 1062930883168305172) (lf 53332287332377) (lf 53332287332377)) (lf 3449251)) (node (node (lf 10330573028832560971784) (lf 8855211861385427648542) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558540946620442) (lf 1130534358286712852) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589668572) (lf 2097240) (lf 140752589668572) (lf 140752589668572)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 6641530507245635469328) (lf 11208417415) (lf 11208417415)) (node (lf 11342766245) (lf 7896026213243641315372) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 1130537660177088582) (lf 13490512007) (lf 13490512007)) (lf 9224444023324234301610)) (node (node (lf 25839664226311) (lf 9371648634557661675544) (lf 25839664226311) (lf 25839664226311)) (node (lf 12953444521) (lf 131953475846196) (lf 12953444521) (lf 12953444521)) (node (lf 62128917192721) (lf 1062924286098604040) (lf 62128917192721) (lf 62128917192721)) (lf 69826975031351)) (node (node (lf 7822122132367603810436) (lf 7895990175650529263644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 1835104) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 11006574628) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 1269899) (lf 8855301933377975222302) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 16845684774) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 8707610890496253411364) (lf 7852597349) (lf 7852597349)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 7084333443002902364200) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 2097403) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1044926379995037734) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 92368640737296) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154485291) (lf 131952938975276) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735783)) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475363504272) (lf 9372026953419035902006) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 134704470204565) (lf 8560172032700990390284) (lf 134704470204565) (lf 134704470204565)) (lf 2056435)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 1130533257969762312) (lf 31339772813353) (lf 31339772813353)) (node (lf 123160135106716) (lf 135252279214136) (lf 123160135106716) (lf 123160135106716)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3162487) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631073957) (lf 7896107275837910876200) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1441187619047702584) (lf 1044926383417786406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781959) (lf 140749837041720) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 7822230214356251344912) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 105564793733166) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 6125057697579801018376) (lf 1925323) (lf 1925323)) (lf 141303419363565)) (node (node (lf 12013723795) (lf 1245208) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 9371909865326282195008) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 140747018469390) (lf 135804116066455) (lf 135804116066455)) (lf 141303419248833)) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 1130538755796418572) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826975) (lf 720976) (lf 1826975) (lf 1826975)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 5829855753602429288464) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 7822203208151649861676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 116561655931012) (lf 1130512371275055172) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108474212521) (lf 127550328864848) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 116557896908816) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452175) (lf 100067638165556) (lf 11745452175) (lf 11745452175)) (node (lf 122059348295822) (lf 882780299661443080) (lf 122059348295822) (lf 122059348295822)) (lf 9224480056519836713138)) (node (node (lf 117110136283283) (lf 7379454319987958022172) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 108861718052886) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 101715094446217) (lf 7084333437505344225310) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 1130494776001740822) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 134156257230956) (lf 942181) (lf 942181)) (lf 3547567))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (node (lf 12416524455) (lf 7822284272944942678060) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 138004547862608) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13429734148749317144620)) (node (node (lf 9961448974183116652550) (lf 7379454317788934766616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174817455) (lf 139650057355316) (lf 16174817455) (lf 16174817455)) (node (lf 14295916691) (lf 78074720927756) (lf 14295916691) (lf 14295916691)) (lf 13798732086115580952630)) (node (node (lf 7822230220957885309060) (lf 9371729701549977747484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505339063) (lf 1130480481410842632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 17181212708) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 10478164998020038606860) (lf 109961766567966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 1269840) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1153022670682914852) (lf 7315693605) (lf 7315693605)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 8855247895680004816936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 1130511269615927332) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 8707908129171172032550) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001391241) (lf 7379472327789397770256) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (lf 16175194287)) (node (node (lf 1224988445433233416) (lf 7896071238244798824472) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 7822320312737077985344) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1098955282677628940) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 7896161312436369653788) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772715033) (lf 140754333794312) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510338079) (lf 13154058308) (lf 6510338079) (lf 6510338079)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559295) (lf 1130537658029604902) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 8707755023276515573828) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 116559910174766) (lf 15906218149) (lf 15906218149)) (node (lf 5033730061) (lf 8707601867903835865096) (lf 5033730061) (lf 5033730061)) (lf 141303419347177)) (node (node (lf 29139004497941) (lf 6346391615862070296604) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 9932767252) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1157564758318907584)) (node (node (lf 31337759301641) (lf 92369580261406) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 1130538755930636302) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738600517712) (lf 16375513168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277113))) (node (node (node (lf 4765048839) (lf 7379382255796850196496) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 6715425585324827770924) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1130531062973005892) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 17180590160) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293049477) (lf 131951059927056) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452239) (lf 105565196386356) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770662473870) (lf 891787498916200456) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 134705544077493)) (node (node (lf 99516071190661) (lf 6641602571436743295004) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 131955757547606) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 135249997512726) (lf 1007711) (lf 1007711)) (lf 3326217)) (node (node (lf 828746454143238280) (lf 98966650126366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 137998776336406) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 17181818990) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 6420178585559972954128) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 7822320301741961707564) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 138005084799064) (lf 40136939708425) (lf 40136939708425)) (lf 1080994218402152620)) (node (node (lf 9731956871) (lf 7822194189957278826520) (lf 9731956871) (lf 9731956871)) (node (lf 16174653609) (lf 8855301946572114755638) (lf 16174653609) (lf 16174653609)) (node (lf 1089988771796639890) (lf 107761535320076) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140204310323415)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 10402988040) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131)) (lf 3473693)) (node (node (lf 990878240020267148) (lf 116558836432926) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 1044925280483475492) (lf 15906709733) (lf 15906709733)) (lf 3211609)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608644) (lf 8855256902879259574312) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 882806687403638840) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 9371720687753653223440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7379517380278345973806) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 107761266884616) (lf 128106595131529) (lf 128106595131529)) (lf 9372026984762366017710)) (node (node (lf 79724190736521) (lf 109961363914776) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 8855392024062220468288) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 101164599672846) (lf 65426915254343) (lf 65426915254343)) (lf 141304358887615)) (node (node (lf 118208171532423) (lf 9371900838335818137628) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 1130494775330652172) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 135253084520516) (lf 15101321431) (lf 15101321431)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 117659019165736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 1130512370469748792) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 1044942872669519940) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957189) (lf 105562780467216) (lf 1140957189) (lf 1140957189)) (node (lf 8707709974640019669132) (lf 9371909855430677545006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315431437) (lf 747672310840082440) (lf 7315431437) (lf 7315431437)) (lf 1153054011731837160)) (node (node (lf 83418980840616371656237074) (lf 7379409283991684235292) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025317) (lf 123158724870216) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603545) (lf 17181081620) (lf 48934106603545) (lf 48934106603545)) (lf 3195139)) (node (node (lf 48929945329673) (lf 6641602572536254922782) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 1130512368053829652) (lf 499755) (lf 499755)) (node (lf 1585320401457315920) (lf 15838576728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 98967589650476) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504451858438) (lf 138001997561926) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449976939) (lf 140753998102608) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523466) (lf 139647641436176) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745468585) (lf 116560312827956) (lf 11745468585) (lf 11745468585)) (node (lf 7584096337) (lf 1044909887320621064) (lf 7584096337) (lf 7584096337)) (lf 1103514964915290292)) (node (node (lf 117108525670533) (lf 9371720694350722990108) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 139652339056726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3457297)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130538756467507222) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 6789149506826970382372) (lf 1990891) (lf 1990891)) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 8855148803294062952464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 116559775957036) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 1130538761970434152) (lf 57730333745223) (lf 57730333745223)) (lf 131957302001836)) (node (node (lf 10671480971) (lf 9371720692151699734552) (lf 10671480971) (lf 10671480971)) (node (lf 12953395345) (lf 7896107283534492270646) (lf 12953395345) (lf 12953395345)) (node (lf 64327403610133) (lf 129751768203276) (lf 64327403610133) (lf 64327403610133)) (lf 1144050111280365782)) (node (node (lf 84023517546408279848181778) (lf 7822239228152575868956) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 7010591510958326464662) (lf 1130494775062216712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 107764488110136) (lf 794717) (lf 794717)) (lf 3440927)) (node (node (lf 1302559) (lf 9371909846634584522782) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 15973179502) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1153051257985663012) (lf 16443613413) (lf 16443613413)) (lf 3375457))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 139648580960286) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 16509788278) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 7305793449980110340134) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 6715371526736136437776) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749897) (lf 9371909854331165917228) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 1130538762775740532) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666995246)) (node (node (lf 11745353871) (lf 9371729699350954491928) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475363537064) (lf 8855401025763917086774) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 117112149942421) (lf 828739303156154380) (lf 117112149942421) (lf 117112149942421)) (lf 9372058511608756486326)) (node (node (lf 118207768879251) (lf 7896071240443822080028) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 137997836812296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 129754720993336) (lf 15101305045) (lf 15101305045)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 7896071247040891846696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1044936275599687736) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059404) (lf 9371765740242601426990) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839325832) (lf 129751499767816) (lf 127556839325832) (lf 127556839325832)) (lf 62129722695761)) (node (node (lf 1543675923) (lf 9371909843336049639448) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 8855401031261475225664) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 134149948997646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358904033)) (node (node (lf 7896026202252887867526) (lf 131951865233436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 1130531059214909452) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 129755660517446) (lf 17114587351) (lf 17114587351)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 1376296) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907571875973) (lf 1130534360702631992) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 1044943972181147718) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3020136461) (lf 109960827043856) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594852390) (lf 139649654702126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14966907023) (lf 8707691939896383438856) (lf 14966907023) (lf 14966907023)) (lf 16443662547)) (node (node (lf 117108257235091) (lf 6346436651858344083484) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 117661971955796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 140747421122580) (lf 48933972287513) (lf 48933972287513)) (lf 3482023)) (node (node (lf 84122774184073) (lf 94568603549726) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 1130537656821645332) (lf 1564861) (lf 1564861)) (node (lf 17181712606) (lf 129757942218856) (lf 17181712606) (lf 17181712606)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 7379400270195359711248) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 100067101294636) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 1130538759688732742) (lf 118210990497927) (lf 118210990497927)) (lf 1941613)) (node (node (lf 25840603766799) (lf 6346391613663047041048) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745435793) (lf 131953475846196) (lf 11745435793) (lf 11745435793)) (node (lf 5839167571) (lf 8707908112678497615880) (lf 5839167571) (lf 5839167571)) (lf 13798732086116386390070)) (node (node (lf 7822230220957885309074) (lf 8855220867485170778140) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669491) (lf 1966192) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 127554355527716) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 16845832248) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1153012775078117412) (lf 7047258181) (lf 7047258181)) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 7379481348182792060968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 747687708499165220) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1062940778772955174) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001325701) (lf 9371702673355143708688) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 1409068) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 81372987424776) (lf 57730333810761) (lf 57730333810761)) (lf 16175194343)) (node (node (lf 44531361898509) (lf 100065759117336) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475229286544) (lf 1490998) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1098999269653364932) (lf 891789697402585100) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056427)) (node (node (lf 100615582834823) (lf 9371810766343270563868) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 1130534357481406472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 17181376568) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 8265042157312772997160) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 175926223028284) (lf 1130531060959739942) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 1044936275599753272) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 98965710602256) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 9371810776238875213870) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 6789140484234552836104) (lf 1663115) (lf 1663115)) (lf 141303419363561)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 131954281152576) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 82473304375316) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304291786976)) (node (node (lf 13745439023113) (lf 6346436652957855711262) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 1130494775464869902) (lf 106115288604825) (lf 106115288604825)) (node (lf 17114587295) (lf 15570108496) (lf 17114587295) (lf 17114587295)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 6420151563962208682000) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 7895990184446622285868) (lf 1384489) (lf 1384489)) (node (lf 125357748953220) (lf 107762542051396) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789159081) (lf 129749620555856) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 86321394720901) (lf 9371900831738748370960) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226791) (lf 9371765743541136310324) (lf 12819226791) (lf 12819226791)) (node (lf 130855441318030) (lf 8560172030501967134728) (lf 130855441318030) (lf 130855441318030)) (lf 2007157)) (node (node (lf 86321931657349) (lf 92369446043676) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 1736788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 10066984982) (lf 778333) (lf 778333)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 8855220868584682405918) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 1130504671606538262) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 135255768875116) (lf 942183) (lf 942183)) (lf 3195205))) (node (node (node (lf 22541129293831) (lf 9371648630159615164432) (lf 22541129293831) (lf 22541129293831)) (node (lf 11342766217) (lf 7896071249239915102252) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 138004279394392) (lf 1646665) (lf 1646665)) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 92369177608216) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174669969) (lf 139650057355316) (lf 16174669969) (lf 16174669969)) (node (lf 16309215443) (lf 90169349013516) (lf 16309215443) (lf 16309215443)) (lf 140204310421719)) (node (node (lf 1237015) (lf 6715425576528734748700) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1130481580922486792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 101166210285606) (lf 1728715) (lf 1728715)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 109961766567966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 2056272) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 7305793448880598712356) (lf 7852564549) (lf 7852564549)) (lf 3424599)))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 80273610948740) (lf 80273610948740)) (node (lf 55528894341157) (lf 98967321215016) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 891802896575283236) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1153049059096592422) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 7822194185559232315408) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (lf 17114718443)) (node (node (lf 1225023080250851340) (lf 8265006119719660945432) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12148170899) (lf 109964048269376) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1107962482066587660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 8855392004271011168284) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 1130484879725854732) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523604055) (lf 127556503011396) (lf 8523604055) (lf 8523604055)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 116559507521576) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17248559293) (lf 1130538757541249062) (lf 17248559293) (lf 17248559293)) (node (lf 62129453998121) (lf 1044942872669454404) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 9371900848231422787630) (lf 12684992653) (lf 12684992653)) (node (lf 7315529797) (lf 1153011673687425032) (lf 7315529797) (lf 7315529797)) (lf 16175177961)) (node (node (lf 46731190542357) (lf 6420178592157042720796) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 116561655005256) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 9932832788) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1157564758318907584)) (node (node (lf 48929945346057) (lf 92369580261406) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495894168) (lf 16845537300) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944728738600517712) (lf 16509747280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 7822104113566684741648) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 7084360466799689891884) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468229559387750471) (lf 1130533261996294212) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1049465172316979368) (lf 140753058463824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 131951059927056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 105565196386356) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 8560181037701221892104) (lf 6510223433) (lf 6510223433)) (lf 134706416615636)) (node (node (lf 117108257235077) (lf 6715389547731715719196) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 131955757547606) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 17181098006) (lf 778267) (lf 778267)) (lf 3162383)) (node (node (lf 101165338640520) (lf 9371756724247253647390) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056383) (lf 1130531059885998102) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 135256305746036) (lf 1990885) (lf 1990885)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 6641539514444890226704) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524453) (lf 109962706092076) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852103) (lf 138005219033176) (lf 48933703852103) (lf 48933703852103)) (lf 1080994218402152620)) (node (node (lf 10671497359) (lf 7895981166252251250712) (lf 10671497359) (lf 10671497359)) (node (lf 12953428113) (lf 105565330604086) (lf 12953428113) (lf 12953428113)) (node (lf 1744981) (lf 9395896332) (lf 1744981) (lf 1744981)) (lf 140204310323383)) (node (node (lf 47832447000599) (lf 9371756723147742019612) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 738675560167014408) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 129753513033766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077)) (node (node (lf 990895282651873428) (lf 9371900839435329765406) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 16846225512) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 1071946878650351652) (lf 16443580645) (lf 16443580645)) (lf 3293529)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 100066832859176) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 1130537657895387172) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 882806687940509752) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 7084333429808762830864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 7822239238048180518958) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325892) (lf 108860778528776) (lf 127556839325892) (lf 127556839325892)) (lf 1974385)) (node (node (lf 9731956877) (lf 109961363914776) (lf 9731956877) (lf 9731956877)) (node (lf 1089971177462849682) (lf 116561118134336) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106488855) (lf 107761669537806) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 1130504670935449612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843423) (lf 17181474884) (lf 1843423) (lf 1843423)) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 9371909852132142661672) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704851525) (lf 138001057972280) (lf 5704851525) (lf 5704851525)) (node (lf 13282128667113555558440) (lf 1062957271447437380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802479628) (lf 8560036922513145774088) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1990771)) (node (node (lf 83418980840614172431630340) (lf 8855148809891132719132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 131954818023496) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 7305658332095684329492) (lf 53332287348809) (lf 53332287348809)) (lf 3219847)) (node (node (lf 48932092846101) (lf 6715389548831227346974) (lf 48932092846101) (lf 48932092846101)) (node (lf 1007677) (lf 137998642053140) (lf 1007677) (lf 1007677)) (node (lf 1585320401323098192) (lf 15972810840) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 9371630615761105649680) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 9371756731943835041836) (lf 57728185999397) (lf 57728185999397)) (node (lf 1468229559387742214) (lf 1130531063107223622) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040960235) (lf 1062977062656868440) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 6420169582758764707864) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953444525) (lf 8855401024664405458996) (lf 12953444525) (lf 12953444525)) (node (lf 6510223377) (lf 1062924286098538504) (lf 6510223377) (lf 6510223377)) (lf 134705476960436)) (node (node (lf 117110136348821) (lf 6715398554930970476572) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 139652339056726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 101166076067876) (lf 1810643) (lf 1810643)) (lf 3490065)) (node (node (lf 1286299) (lf 9371765731446508404766) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 11007123492) (lf 2056347) (lf 2056347)) (node (lf 133056612319460) (lf 7305658340891777351716) (lf 133056612319460) (lf 133056612319460)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 86871082516496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 116559775957036) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 140754334580840) (lf 48933166964745) (lf 48933166964745)) (lf 1957999)) (node (node (lf 11745222795) (lf 7084333434206809341976) (lf 11745222795) (lf 11745222795)) (node (lf 16174817449) (lf 109963377180726) (lf 16174817449) (lf 16174817449)) (node (lf 64327135043605) (lf 135249326424076) (lf 64327135043605) (lf 64327135043605)) (lf 1144050111280365750)) (node (node (lf 84023517546404981246148614) (lf 100066027552796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 108863999754296) (lf 6510321693) (lf 6510321693)) (lf 3473695)) (node (node (lf 10551816850382935736334) (lf 131951999451166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 16846274670) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 828753596270444582) (lf 15906676933) (lf 15906676933)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p27944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e8615c80da9f3f178c31f4f9d8c7e3e6e429880c9f33177436b4f978bde13e42204f958fba116229bc4991e0914d629a85670a6d3e4e27485329f231b147c7c6030bbd3e3627d84409f1701140bf800300fd3e261ad8f76902b1efc40a863a8a471864291845c9f0f3d44024881300fe1d4e3fd8752870b18b402e846c87070e0c1e883849f0b00ac08e8f349f071b5c18c867c9f030d5412c823b1e1619027bfc7930eb320bc3ac4f7d801e002c0d04f7b8bb60b447bcc06104913dde309805104750d3e40f876886970d3c1e4834a9eeb0774384859308221c5473f82029ee71694230852e9ee3161c2ce85c29d6701a47594f6f831a16a42994f6d82a6162c2894f6b8b561a4438f4ebb88463aea7b4cad71ecf0f941f38a5c9ecb00ac04d801101b53d8e0d48d31037a360a0d4c1bb038234da0d2c1a9002606927b0c3971ead3d7e7af8f611ace09746c24f6184c2098c6af4f5f994a326c12f8c969ebb183c2f286c10c722034373c837105a1b9a6eccdd91ada0cb469e4f5b806a08aa7acc4030b2a149a7abc909073a2b527aacf551a6e360c0d88d509eab3d5469881b91a5d3d560df81b31a951b7e09481628db7161c2e1467d8dbe175c36d46798cfa175433c479f904e1e7a7a9c4d3099602cc08447a38f9a1e8a7a8c6110c7d3d3e14682c89e9b181c11945078a0e15da7a5c0ab01ad3d2636286d89e8f03f400b4f458c0e08cc0af84529e87106c1be4f418252068a79fc5d50d393cf63df88148cbf17fc32f4f3b8c26015431f873b8e76203214fc023053e086279cc0ab02113cde2d285769e6b02ac06d4f2b8e161cca382c6cb063d1c0638085db0e0904be0f0812f0aed052e0a58f2a9e6718bc1264f2f8aba3cba798c59f0b863cbe2b084ca8b93161c22945c78b9215742e3483586c2210c3d7c8350f5d3cb631387190dfd3cae2c58432842310841084f298dfe1bf41bd853083f3077c0fc4f278b46170a792c0ab01b13c8e27586cc9e430a4400b4f1f8e321a72784c0491e113c761aa823a9e371d3439dc73b0fae116a78cc61d08b53c5e02a845c9e2b1e24414c81f10513c4e18a83e09e233a3c3a64f0f8b3e13323c3c7871e1b20e43a74f0b9d1e2032784c45b00fa3c1e3eb88370e991fae41a87ea9e0b00c42284f038bbe1c3436485769e0316c439c4eff8c3e194a77ec4010855214e41b87d6909b2164429817910991b1e38686c69df7167c2e146c78d8e15da77cc3250bd2009410d4ef78bce122431f4ef5873e1e3c41b87b09de70a3c058810881c316bc212872281bb037400680e09de3137c08b4e93883a3a4a293c5270b713bbe38585a70df21c823bec1dd081205cc101473f8b76149e217827d900a201c3e4420f83c2083a0b6c5270e8a1df20b3c167001e05b2052c02f0c0a0cf413e82308147029400580a28e7b00ec226400980121cfc39e4eed8b761c5c775ce7d0ff91db641a876c9d7b108c3924d4f8bf2112a3c6c36f04ea092a037c049022601bc6d040718bd20862037c113008a353c0898049008601bc6908ebd1b6501be089806f00e2011c0218041000234846b882d10c623b9475c82491b5e0dbc132860d1b02358c2f4878d0c7e364c407873f0f0e086c1908325064e34d46da850d0c061b7a774c5050a1215da773c62504953b96312827104913b8e2fb86529dc30c741f04edf862a0dfa3d9ced10f653b7641b880c9db739b406189588e4b1c2c39247b5903e1ed276cc03d002d3b5e2ff844a90573b5431f4819906e20623a0c74110553b56768880e9da7181c01e844e8feb1fd4768c8390f0d3b3e3628702825704ac1f04ecd80720d0c0b4478d8c1a179c000863f0186205410c87438e861e3205ac1e501690b3e16782cb07c11e0e75584408e971e0c2dd874b10113b0e00a81aa8ef33b0c3bc4ecb8e160934315862f0e493b26317824a9d8f04a40d04ec587f207da761c83f0ff93b060ae814b002d3afe0a38157002d07de2c581f69d7b13246d042118b5a078408382109d771c2c2d5869b0e453ae6318824c8ecb207c3b24eb78d8a1b5a75ac8390f9d3ace318824a8fdb20fc3f64eb18ebe1ffa3cec83b0f391fc640387f08fdf1ca45b347458e8a1fba757c7d30ff61e2a756c18d03ad3aae3e78839101d197e32f86749047208c354483d8c42194232dc5d30dfd196632c85d30cb5209631386fe904720f441f88228e8f1d1c4124ea9870e0f6416d4e9987fe3a623b8c7c30ebf20ec3b847498e921d7a097c12f041d3a9e27385269d4b0c547504ea387d2264a750c28f07ea0f8274fc3f71d3b05442194e9b83f207d41fb8168953b10041ff8a9c9d330c441b04e978752075a74ac15903b13a4e0f0818b041d3a4630184509d1f20dc3c74e8d90923a2e21587cb8e961f2a043c3a9010e063c0eb47a7904e1e9a3d2c83f0f493a2609480169d0f07841084e8589d2144a741c7c11d0320fc3bc4e7f908e1e0640387809cfb20fc41e4e7b885e39e641e883f0f8139de2008e7587d2076c21780bf0f9207b43a487769ce7076c05f81ed1ce3045c737c77110761d6a736c0c7018222620fbc1df02a607da735c5dd0bb20784107818d03161c0a219c1df03ed10c621983bb086139a60ed857f07d207aa733c1dd0b2a100c10145bf813207622dec5bf0a9e16f2732c39307fe10c2731c4ad0995) (q (ReplayFast.packedGroup 6 0x13cc365813082f7049c0d8817a9feb014c7fa5085862a0d12841c62f049142062a088d0a0ff159c2b784d0a0fb04c400b507b8ada15d426650798a1a114a83bc455099d41d62ec8672815b198c056829aa0e7061400b5071925215045aa4f87882e3e1a837c5871df541b63588efea0d717d4329506989ba2352833c41f07c1419621c86b30619418e2f186a70c710d961b281a68faf01443eb502d805640b280dc5e720353e6e83185ca88b7116c3528f9aa0c72034830c8531e313e76308845b0bce3e7282fc5af1d0d41762f186a70c79416e2f78440a0b3016c137809ea0af0fcc2195055882e082a829c41d0415414605780d8a09f0c5c098504d8d5e1942825c31b026141262b485c28c8709bc02d8fc48c83113c22686030a25172e32185cb0c81411e2d1820c9d23143474850458d761962821c05d1eed410601885f9089d30662d78212902f205c2674c17982e30642bb4ea988363aa281fc5ad04191e0e81d85e7004e1e0a81ec4af09a140ee2f3863ca07318a423650379f4a3eca7d8cfb11e3140d62ff844ea043159c2b784cca03b12bc00b50118192005a804c58907ee07e27bfc0ed1efe08e27f7cefb0b3e408a7e2c2d31f7b18ac1244fad8b5a10947434f878b5a3a1a7c0c63108d93dde311846c81d303a40044edd9df6167c76e4f298c5e3ca27b0c49920410d8e13683628d1301343444e9b8c263e0274cc4811f0d39ce0ef8e9a907f0fbc739483b8c264042285c6270a1520de0238836907301547d6483184b23dda413c0572039207e23e8fee902f187c40b4329808e0ca2403c5f51f89201602a8fbc8fe701543f947fb884e3d823fcc729166107ae0ed81ea83ff07740ff420583ba08120f6c1db03d907be0ed81ee83d3076c0f447f787163a62101c1dd040508060ee82008e271c2438947158e121c5238bc7090e2d1f3624490088ec31f343b047e5900e20123dfc8070fc91d563df87548fc71fec3fb47df8ff61f7a3aec8270eb91ea641d87a88f7720ec3f1455b907e156a3d5c83f0f551ee640f8830862720e4189455b8ff2156a1e2c7bb07891ea63dc83c486271ea418946758bba19d27eec1df1fb93f2e0278fcaa06716247934fb380aa3eca7e3c47f1f8d3c8e3868f22853f17b414f4f6b8e163daa78cc0551e313be612f8ef88263078c09846cd8e1a1b3238fc70b0e3d1c8638587208e471c2c39141f383be07ca0fac1df03e907ee0ef81fa8ccb1c3c332420d83c20832109c1e10425082e0f0820a9d9301947644feb8b563faa7f3c62d1fcd1e36032878c9f9b01847e64eef883e3bba070c70b01c13ae60348eb8a027184c809503187b20f4c1bf502f8306005a816c123013540ae0778016a027122480950298c26403c11d502780b609bc1688248a04b12bc2bb50238ac21342810c031203f180c227501d8506048404d5009804e402280dc60f201e3e2280cc55d1dbb1584266478f8c221e3c76e8f509d4b17fc7ea47bd88363a923bbc777078a201c3de5003864205a23ccc7bf0f311f5e12c90028f1f1e3c3eb823b08ba0d4428d81a6a02f04241828f39061a02c480ac6b905793c2e785863c8e77184439d5013804e3bdc7559008a0230964041900f9e1618fa764c37b1d913e6e7cd863ca01b15bc29c437186e2402e317824686c7092c1248363059d1fa641d87e8a013179c7c64ff384da3fca7f6c0470c7e3fb47fc50078ee210a2285cfa30df9141e2858506a00b179431f50038c263f5a800c26d06de0eda78dc6111e353ffe086807c9ffb01941bd8f329ff7184422d4ff9803a06f403f4ff781fe005a7fac51f08b93fce1b78eb29fe302bc2bb4fef8bca3d427ddc62f1f753cf63aa8f3d0c793fb679e87549fd71a6c75e46ed8dda01fa0bfc127036605fa7f2c1cd1fc93fa626385769fcf019c296846c902f0a1c40b46898c2e0b0c32e823b10421a22776c5931dd9205e3588654865306ec194883689a720e440b44cf899e15a42694ef58bde13fc368483784ae20be1aa8ef501051d5e41b8756903b20bc40e4fe5805a0282410c7990f7e20823dbc83f0f6e0f127cac6231f293f8e2ec86529fc33f8403d4fad8a3e3eb27f0c7550f7e1f8422c4fad84ae18747f087f386a63eca2a5c7d7106e1fcc2a5451980aa3eb47d945158a2a157c28c4faf80aa3eba7d6cfad0f313f867d2845c9fbf116c07687590fb53f762c581f49fb718843294fd98ade15a42974767906e1d9a7ebc35304753f5601b844e9f5f18647d2808286db3ebc03f436786ce0db415b4fd38d961bfa7e8c5f90ca53f3e28d87009f9b0b447724fbd86b6148c7d98fa59f4a1f7a7cac5f91f791da63b4881f1f293f2e30a845a9f9302c414d4fc7809218627e2c27110171adc32947d3892e19522e8c839101617423a0c7410fa520b641b882c9f87188c24b85f90cad3f0632e86849f7f3ebc03d4f1d808e020e30d8f1c8103020400080829f7b125c3284fbb86e2092a7dcc02108813c367cc86728f9f1d7c3bd46ed9e1a1f3a374c6ed0b9e1ba27dbc0211f2d3ed635d86529f67187411d478d8c4a1e327d8c7df1f4a08e27d7c7551f5b1efc3f08f188c33186428e845c9f570b4c7724fa9884a16bc1074fa7902618fa40ac8150f313dde30983531eee3c2c7cf42b7856e0ab41f04fa58ff61e5a796c6270e323cb47d1c5dd0d39) (ReplayFast.packedGroup 6 0x1d063a08ef496f72dec616825318392dee12d8261181d2dde5bd825516ed47060c981d2a37f071c04d42bb8c020aec11748078c4a201a8dec091002d46ee09084cca373048426846778d6e17d433b46558d6e17d432a513f856a44fa867c605219d15b62ba856d03ca078408482d5099546de129807ca36b433c118833b0a253dfe16186171efd46ce2cd8204a363178c12d863ca35f3a0c21650b780d242da8d6c7c3085146ae24985e904c2432a8d4c79f0f8d469e736886a896b12d42ad483988fe20e244ac1b70a3e43ca433c867018e22528d2c6250ca5468e190867ca34317d433b85d90ca1156601c85589fbf013c7ef519f809211728cec60f0c7d4666024825d2331466e12b9199838201fa8cbc1e303ca005a8cac5d90cf5464e350863aa3230a7c3c5875300dd313e2ca83bc974b100c2164ba1974a12ec25b8ba0974b2e9425e8c4ea31f14742a58618a1bb18c403490dca31b031c0f6518b8a86231a3e2c7af0f89198638786610aed46262bf90fca30f065c0ce8016a30b13a42884559868615628c1c41d0b52067c10751818b22164c596517f8afe02fa8bec41d0316082a8bdc5a9031a08328bcc5a9031a083a8bbc41d0336082a8bac57f017e45ce75885b8a2e315fc05f916f9d6216ea8b6c5bd022e1d863b08808877b0814154c7790b710a9615483bd054945ae73e8e8108224514102867f22d3038c26a500d8b4a403426a516789d216942308f730a623dd6370816f1ee902fe1f780bf03d945962c9859513d5458e07a846b099d140e273853d0a0545867c18344a26715742b09132a2bf0f9c89a45598c0a08ca259c559096614028aec1531fb945061fb9140a2b71c9c8abc69322ad451e37c914695ff2b641c58afea2b3054c288515788461c8a8aac5891d3d1cb639685c6a2a713c40985151805a027a8a7c3f1075610ea8a6c0610489452e7f38f8106fd45263409144a28f064c1c051458822166c38b5143895e02d28a0c15103e544fe300822e9f47176c7d1513d8b123bea89dc065048944e625f85530b6944de7f384cea26b0a3415351338d2a03e42685131812a0eb40ec5121895e4482897c2431e8544b6338866f0bbd44ae2028714a2530fe406981f30286053c7788561010a005c79081210169448e0689122a24f087c1a251258d021c5a891c0cb002d448607880b4a23f171c2e185a10e6144762ff8450a2371b840b78382848309041be51198e4e171a88bc2471d721a6426751158c56091a887c3f9221d444e73e8716a22313b4098510f8b123bc2886c6010461442e0a88348a213087c1a3510789d214c2882c4690bbd440e11a835e90471a044118716a203168c74950ff88221c5473f820496ab1b945aa50fd826a07aa87dc15f086543e62c49056a1ef1b9438a45678ace143a0f7c3eb0b02031c09d81ee8fe31fc442350f58c0a08b2778c0d303f11dae3af876a845700e41154d5982de1b841c04cbb8b1207e264ac413074e10ea3bfc0c301ce0814778875d0efd324e6ac8c9500aa014c6494c959ab232ec0288c949ab3011402380491ab143ce023847f0c3a01fc783845ca1e3071c7a050ef8bf643b6017822ea087126c82147d38bf21f4a757d0bf064e1eca3d6c029217e3abc7cb41f1806605ac0ef81f10aed1e9e02f8e8885b3018416c43c58bd2007c3a7874d1da23a3c038821b0f5a0fac14683c480df01fc0378080878b184c02387ad04760c4420382c90f4e0f12875c02103821bb63768f96a0b713fc82d50e982163c227dec0611f79439e2fd906ca1cb184c31f47678c263bda11bc613092a18fa0bdc035045d03a63a687671d1e1d3c1a98127046e03a40bd50cd8c0e4332871c7870435431601c90c4a00717cc80150e18b523a1a86fc7b5073d4376303803d04951b7e01c834104560fe436f50db807218141a18230a1b300dc22650d78c0e00f422950d585360f82331c6630535434e010807ea1a31a7c2e54fff8036010c7ff50cf84ee0cf411850cd807a1142865c01b0c1a044c79ec6a51e7a01f27d3c7531f4d3d1616187ac81af3d1406b50c9835e01fa22dc60d08b5431e01e90a09d2300ec74850a184d6428285cc5f921713fa62618fe8a18b09fc2fd90c3867608c285fc327217d43062fb865086d3185c00d810d06d142fe2f8821a8cab188c32a50bd862a0e023d9c7b3073d42ee830874c86d30b0c03e8f1104710d8e03290a0859f0dac1db42b185620d8c2e98231045e0cbc15582cf07c20da412242b185620cdc11550b9892e113a85bc631049142d615583e09f97010c7e58f0700f542ce02d80a09faf01447eb50a5805211cc852821aa11f423c40750b1862a106c1c050af8aba14ca856c5fb0936188c32b50ab830e04c2854c05903960282853c5fb045d4296768880f1ea13cde2748f36a147159c2e14f8d805217cc7c683250e871f543a1821aa09b187c82650a18c4a17ec125c24b049208c43de822ea13f181c118509d8c0e08ba84dc643099d4266159822ea12f06cc7fa851f0a95425602c81cb0135424e309882b9df217a4415509180b609bc04d508f9da2086a846c031093a027a801c0290882086c27b90028f5b184c12d823886c31ea43d68360a117011c12d8ff8a11318c407c824891a72344469853b11990b6616c862b04993ef616c8fbca10f005c0ca81088363))) (q (q (ReplayFast.packedGroup 6 0x104482d81791cfd4b7696e825d04ae357296ecc9904a2325a96dd2db04b2095c65252db9aea098c64c52d98bae194a96bc33307c14b567a3831707c14b4e18a92cd83164b348e7501d8b5a3d1c10984d103124072968ce05198609746f3529f8b5a083c94f8e86a59f097c6ae52cd870218bc124806104154b2e1fa822502b60d12964d2b31e8d4b1e02c81a69f47189c7d186fea58b106421d52c388de18fa120c19b04813a862108ea09d4f14f4753521f8b16487a960c5a5083e1be495652bfa04214c295ed00b1d7209140328534a57732dc12a8ce8a5730ffc1c9842ca56f0bd41db52b58b5e109482f52b3862e04a41a252b18df21c92957c41d0b5e083c1b992ad8d221c92955cf2b18194aa61e88317254f3d1c74352a58e6e363a94bc3e9252d4a8e0c681d2a54316947c0529f83063d1a0b6c4e702f205b214bc297249d492e9258530a2bf46a48af529d88c2128294dd26323914a661108344a52f401c8e4527d8d2249f294ac15506894a4e1f491c8a52316ac34891c6a51f00dc288528d80ae017c0e8414188c2133a09ec4cf1d660b6a001c141000604f2945d0f71cff39fc1014d59a1ee3564101528982b20c5c93f51ef831a47ba943cc0b181a1ef216ec69b05b94a162bc8e9ea3e31c3c14983e086b30d6416347498e920462745d1f11d1540be0c4902ea507015c04f5281851a0a8a93fc18322213d1e0818f46858b1eac3d2823507220b1293ec5ab0e4549ee0ec81d300b2027a7b0cf610a213db62748f6ca4af10341024ff7820a3fda080c10124ad13b61128155069506c61fb8317029204c41a481b109da1b5a90cc0e7081a486292dd1cf0316496c1245117a29a445a93ccd1d229a35ba881c2351add0f0e3cf8774858b440c1e182c4a4ef3ce40058f34a4eb398c26780fd053549ce1fa8671044e0af2938c5af1d2549be0f28575099613442328108a4db1b5c1a4526b8f4a1dba934c14902b6005a933d2470995499674181fea4c71dc42175261831647ba92fce83085d49767418204a4b7018460c505f9d96018482f525987b20f2c1a3525781f6005a92ac145002d494e18c86cc8e831d040135251868e0d2401c822e85bb108c910828f020e47bc16e8ec905b5493e2568664a49b0c5c00b521d8dee48723a4c7490f91492e2b784caa49318b438152478e163af42bb862d0d9214ac3815245852a0b6a921cdaf1ac609546b85241806e12a291dc433247607e291fc035214d48f61b98724a47700cc06d523983f210cc0198f34a46f1dc4218523586320f82919c4430daa1822918c5d70ba61c0a8d8d1b1069948be1f082930bbd42d61fa832f216948b600a81a6a4571b242ef522980ae3062913c05b0489489675d830aa4470cbc1f052218b5e1094392521f82be07ea90ec6f10bbd47e62c591f8a4370dcc10752198b32081290bc4030409485620e83e0a13300d484c521387ee43ea908c1790b32080a907d09d045e00bc254520d873a10c28d8c3d905791a2e345868f0bbd467e1fb8432a337038c865c5a509a103a602880e88eff10343bf4823881e208a158c4932195099e13382b081af00f406b4eed8e123bb28ccc473233d3e9630e8fa49e1711e4785432d8be20cb27bfc04d1efd154630991b0896715442595191808e466a852c47f233117ce011919088b711e422d43638be64292135c26b06c50da602683689f3b11cc7ce520b8c06112a892c40f2249474e2c891d2a41317948ce5147883e451a903c4e922b143fe2cd90fea2170fdc88550fd87da43f2037c01b00dd1d9e12c8766a2130fd4884508b892a422a844c06921113d160238f4486cb04b41b24fa1806e3e828fbc3ef231943de2cd91f6a0b7102c87b47d38c461f4a7dbc48b1f6d009e013905aa1e301648784ef187f23bc287dc58b21f5148e0298522a40b0fcc0fb51ef8b5a47ba83cc60320f1427601e909ca1df0a048775041893a41027c0c0691f013d3601e8f4ca40713bc2ef51ff88223a0473e91fea403105c8bc51ff8b3647dc10186e102de14ca8fec57d09ba16ea8c6c585231947ee2c2842d0ee246328fcc43303f202ac760415d82ba07ea8fbc4110e293d0e11f8f42a1ef165c87b51f587ce10a28f9c583017d47c62cd8e811cfa080c1ab8714a39316148e451ef8842041c10951ed8b2616e28f5c0d3228144de2d5842501ee1c9489b8c18a3d31ce475d51e782e6399a8f2c5910afe16e2829c19f20a505b60b6820286b339f438b87130aae0d643db51e3872210c28f0c3f703ed477e2cc81750405477607b8124a3b715042de51d98b5a475e07b8e86a3ab16e4775ceeb0e29474e29d8ea6a3a316bc2128720a39f062c20e837ca39b1a4407051cb80c23cca8e3d1c709a1472606081eca38f3ce403184ca9833109460c51c5805e09e489f519f8042179c74c86110bce3d44010880f101a3ad442984410a7a467a8e1c01f0bd23a62801ceb51da2400a83cc03b20f1463e02981b9231d3f8e24d90409f4b3fd47d28fd69e1b17f47864fb1806e037a785c05508b53bd613b8348985b3c2c11c4c1d86a640a2607c05f0355212e1428fda8e870154425432da0b60cb43a14219805217cc10c484b8c3a3ec209cc13910a204dc4324139827604e442542bb806a0aea5c4c03d227d2dee29781aa8cef17d435b8fe30ced2dde5bd8b771711) (ReplayFast.packedGroup 6 0x3eb2897c9250a7e2472157c3490d8a49b20d8c1b125f249d495784250d224884385912f1e8e0fdc0ef831702924acc1f082af03e544be897923127714abe212929f0e524ada93ad2f903620fdc38581df084a1a4491083150de21bdc93a83e123e2040c9ae92af24da4d1e0a48f20a4db4d1c93653b78f921f942be84df0b761644492535d87ee057c90f82af069a4d4636a85dea5f34bf40d84c9989be1d221b2c5410a8a2d1a0d8c21107ee1c2c0ef84250d22488439485ab06ca0c541f08c9924ea486c0d852758d2216ac9db41b181fa3f242ea8f4726ae06c264cc3150d22488437887b719324d72914c92d07262c3a1b2c5ab084a3a1c2d5842520be1a44910870b0f6e1ca407e93511e6a45041b292f924ea48a418286bb0516088c8c393b983623d1a97cc3f703be17647e492d486cb450407e84250e161a449108365230e44be7a38317225d49d61fb870b03be109434885ab08c249d496a436582060fdc0ef85d91f920f8418b836525f14ece1f3889aa6a316ac2129351041d1d263a48430a6a3003c08180fd0d2248843db83f724764ecc9a853b7983240f49ab535d87ee056c94c934706924d7436b53b58a822ca2916c01124594ece3db83f7084a3eb407e923b0b56083c34892210422077c0c68e6b053648d4381862d1e5d3bc62c58ef0a76303dc8bd53af8026002c0b542c181ee45f20eec40d03ba0b028ebd1f70ee24d2279fc41d23b11ede07b8fac8787031c33583c28f573bfc30f8f3e86bb16b420b91d685833a043d587b703fe0b041ae4f5b86224a2a115cf5b045607ca9d6c6050db1481e2c59206a757162c0fc52c587e64b12971c05725c60272607d22b181d4ce69159338a75303549d3c14f03e5440e1d98d8e86ef0ddc88153a58396083a963d375258d4e8e017809aa457005400981088aef48ac2bb53a184a2358a9cfc4c9093d4c4668e93111935440e09687048cc706143314e8d9d1a416a0aec58b07f203540ae438d871a440a9cec5a523fd4e6e01b8f349e6f162c79b531f9e8e4c7c00b4f038c5a3c0a9ccc4db02354a2e14683eb0f512d8e20d823f0822166c7a1928b06fd2a26108830a8f8b2a243358b6286bf0c441ff93650f8a0d7a9cbc0551f3919ce30086728a9f153c0f55395883e16ac94d86970e494a6e2d585df243a1a643925023863a0dfa279c55d2045060627986cc82fb0fa494d4005830200140be539388c2129a9c8c77126f94e3e1cc900721f94e3601580d8a71705dc41a53898df23faa958c41f25614e1e31185de878744d41e1918ca70b08fc754538388064d22331c31b1e850b5e16b8662906b102c372883520b54e062fd8230a6ff17e428a537d87da160c09d81eaa4231024908537ba016445439253798ebe07aa84fc03d213d4dde2fb86d8a6eb003c009809aa62f4c5c6c253739b5a328c0888d22a4cf1a6c2d59266a67b4cf43e042a387ce0a8a77acef506994dc60058164a6df004400580daa52b088494a536d8b3610441015059805641628d9c41123654dae9ad802f06894da6176872ea6cf017404f52458c4e491400b4cc384b2330a9b2c3ff08514d8e2fd85f706954d8623092bf8b4a4afa897c14922a517662ee85d90e05066e0cd912ea2870a548a1535f8b4e1c929aec3f7243e057c0bd535b868a4d1c11753598cfe45129abc19b032a005a91ac70d246933ee0198035069532661d18304992f329464c8255192d33c66788cfb1916096c6775351a6a23cba9aac5ab238e4d4e2b084af24754d4629681a699df33c467d8c8b19de33dc67e801f0bd2086c2498ed1101e1542331c0b10cc5457e8af9348a45348a404e534f8ebe02fa9a6c6c50cb61b5a94cc3f702b64a62953c5ad254d4d2e2308f52a6930f9c21745038d9e04cc281510589a2133c256910482f74d1c0bd83449ab3166c2088e811cfa35629a3c3450c0a0d229a2c6e10a714aa62d692a8a6870fdc0ad834b006a07ca9a0c067034d090620e8240a42b0c5490a533f8bc63c2a99ece7d21ed4cee1e182a686b3103c3d28358a673017c0d05337829a3d1a990c41926414cd614682a0a667083c07e9186a663015c04d532f885e1dc498c4f4b9e72002c7a5532d9fce132a995c40f0d020b22994c4171d0d4c9e31686fea64b16b474950d59f920f8265fc573016612b486a4cb98bfa17dc35e4cad997232b412f8cbe87034c048418380a6474b6c6c2927904b6326a990c72924f94bd696d8c9b1ade096c6c251698c3e4bd2737c7bb0eba12fc08b84ab22d11dae737811a838b1dac0e253198b064c62792cf3900163c9298fc189207d4c767858d7ea637160c1f49319826e07aa98bc2551add4c560c7912ea627105c21d5311821a33ca315c62b0d391c8e2d587230e421a5c90e528b8dc205bc94552d98c424b6437f530f818207a22b4c569261b033405a530b9e8e40fa984c463099d4c1e896924f0bbd4c1634d82da9cff10442cd8e7f22894c0e6bd83551b1d4c0618a837ca453016491452ff841e017c74352fd87ea056c06a81f2a5f739f482d52f99e8e082a976c3f525d94bde77f865325eb188439252f388c24bc62d284caa5df1b5c1a652bba576330a925c5a524954bb611385f7068d3de63178f78a5d7210482d52e980ae4b8c04d52e78c421bfa972c057013e4b8e0068108a5c313d42bb52df8b32)) (q (ReplayFast.packedGroup 6 0x16ac7319221084a4b0418a921b0dee3e3ca05818b239e409c0e481d4995b0374127856f01fa041c21281e104ca09e41108f47062e32fc1a081310306461c97c9404822b4ccc08384250e160c1496a8115089a112c30191b0822b1c2c2d58691084a041c18292d507ea4ccc731810324421c4434f925b222e503c08a81c906960abc7c191792461258e9e98888865b0cb4657896304aa09846564caf865a098c12c8cac92c732bc12d8ddc865b0cb44b1825104ba32b24b1ce0104a63312196cde91bc6095c65941c982aa05147a34115820e0c1496a81e11cc61b840718389274a083c94f9179039248c4182857d0642006401f80b7056e0c647c185df0c160454658832d12c617a410d87851da22064407863d09ae39447e08e4e92c7358c6fb8df11bc237cc2f38f0a865b39346fa8ce31a9238f41968e60822b4f1c9ec84310f821f0c3e3875f0eba04544b14cb19c2632c412a8261197932c6658825b1bc1384e6fa8ce304a6384aa07c42524420edc051820f1ebe4acc0d386f50dde177c2f0940d1b4636ec6d68dbf1e1635caa06c8ef0a9228ca96ac1e107ea0aac11292d4a4b707843858425060a1a4491085ab25820c5490d86f7056e496ca05d2f91eb94cce34885ab1cc603f40839221084a502c24f8f8f281a114c9999230a81b024c2534f8fa1ae10942d586f124361bdca068f8f0695503608180fd020e00ec843820ea8171a442d584cb0ade398c910830507ea127c86b940928161b1430186d6a817435c1fa91b101b2114c15e923124b24fd41db51b187ea00dc01d91b0a813109418a921b0dee501e7c88346825f1a44910842502f616ac385812ea80b500c67c492186ca249429d8920a80736ec6d68dbf1ae636f465185e3008e0ac2097c4c303c216c42c68fe90a561b2409784f49ebb365467c84b91b5925ee34885ab2582107c23686f70e49045608b84910229258e7518a9d03da258c4a682c512f539ce7398b2886b70d6c7ae540188da176c27a53ff82264f629fec14502aa3fda9fdc31727ed14ae2958fe8a7f324b42a28549166d4fde0a28130a7eb063429853f388da3d4a9cdc05f00c24c0293ac1d703a6024492a5163a78243ee4f984032799228626b88a082f70fdc87d817a86cf3b4c19e8514836315bc9cd851082f70d9c1fb81df0e521a442d5869f03621aec26884cf0ac212b4257927505de0bec1808e9f1d720a6c1db817b24d201048b184651042492439e871b27e336b46ca8d731b0636ec6e184851d3549d634885ab036213441fb927505ea4d4a93ac6910b5606c42688561099e1aec35c83670e521c4474f9274a4931c9491a9248a7df1f249f6c7e527d7137c2dd52759d6612bc2b083f7076e467c9a981f9056649a402e806710423d7c6b98d831aa20d4c93a53e99d021df29f3d24d07c105ee1fb85ab03f605ec06783d1062e0c6439280170c5a458c38153e590121f2c1c48430a7c71f942dd53e1a7b211849eed18b11994f662d888d29d3b176c2e986d69043119423592f8836320841b381b10e520bec17182f51d3a4a462be80e327b24f049ee89f29d3b0fdc8a08e9d0ac24a429ecc0e30afa4f541db89e70afa038c9ec87c90fca16f443893c51b054f7e26f887ea7bb165420193d1040a3a043e091e327b7137c44651e3a3c62c3a4f9c8e90a8a27ca9ead3d5189d4f661de93c908614f5e4fc853b13e54f561de840d08122a6a9e9c4df22d9208641080f501e20fdc08f926903e52086410871b08460ff4071836703620fdc39486910b5615f49a9927722824ce42658eb927a6370c6a88c4f1ae60d6c4ed53d3a7824d54914843094f329e42a488faa79b0d949aa934911f14f2e2be8a0327a207fc74087c1085e137c9d953558f823a045018595040920861b381b107ee077c39486910b561c949e986b90d76208491a82cd279520861fb86910b564d4c95784cb1fce4f5434885ab26a6132c7f380e310424f349e348218d221c4434f8dbd1b7635446df865d0c1a178c342882126a94f560a891411f0a07429aad35505a20ba46b983b70fae360a9aac6911b7e36b418291cb26aa4b8c1278d7319f2328c02882b0a7a70fdc07c80f501e24f2c934919f03e6157c2b080cf255e132c00b8fe7209d4f462ca8403279f16ec3bc8204a79b48a490b53cb87ee077c2ee8fc924694f269e289b6a78f2c7c2a18b16a42f10c43e08e81242e280a9e2c39113b521c626f8870a7874abc26184a69a0f341c71284b91c3d4f0648c8545163d4efe20191af04094ef62068c4ea6bb165410052efa6922722957d2f32492132a196c487065948ee4f3859515ee10241028e810ffa16ec73984df117539ce29d8b1e86cf0fdc87d86910b56107c0ef83f70e160c541f083671ce613442b084ad24760adc0fc523b85360bbc91d52759a4636fc6b986891b7939ce25792ae86cf1a442d5841f0e4a4d7493a86f107ee1c2c0ef831507c202c416692ef0292005c02f806300c2398c265837d1f9215841b38e72a5df0c541fb81df055e0e8c977836703e54bbe14d85d525dd4eee02b8016a773157c098535d862a0fdc0a883a5055d4be61b2912ea5df08bc977527582b649d49578561233d4abe34885ab09a149d60ad841f07ee1c2c0ef831507c206c4005800d059a042406781f2a42f165490b43bd8b2a100c1de41b18362) (ReplayFast.packedGroup 6 0x283a1e6c691022a133c394817b0d721aec0528c8d05c642dc1fa85ab1f5a1344257856f0d3e0c8480a83cd07b20f4c9f0872517e2017464582af005a005c0a2809a9917017431693e10afa1a442d58c8b08c24f1c9f28a030b2a4faa645d3f306ca322c7394c8d860a03747f586910b56134425784cf191a3acc76480691f764b044bd927512420602646c691099e3fac31684231f5a16ac26884af0ade15f434f832105b60f641e583cd27c22fc402e8c8d08da4f1c051809f0dde280c0aa926d0b2a0e24656d3ef0861323602e93e108c20d947398c8b26d643c401692750135322e1c48431276e02440e681cb20f92fc6678833d021e20860868ca0879b348c6d68dbf19f235946dd8d73021e02a412a8f7e814b1ca40bd81150d761ae405284231fd60b8c06e83cc8947043c0888c8a879b16ac34890d709a212bc256856f099e0f340c08fe727c22e846a484a3104225ec7594ba180ba00bc04f44a39a922084a06897b25b60edc98843cd88c21194254920f025e02449188017062a2e841bd93f686b71de4101433d9a4233b40898c8c814b1ca4182822505661a4408a84cf216e1aec35c80a503024f849b393c7044a0acc2d584d1095e133c19e931125b650346a481d900ce3a2219ec5ab09a215d41fa82ab1bd2089c7d6856f0e160e2419e90b506760edc218871b03a21f04929816f1d0244146c541819b7a36b425d8cf8814b1a442d5811509a215d4394830507ea0aac6f48225044e133c85b90d702f61aec7d684af0ade1a7c984846108ca12a49839249002e4e8c18c83fd0e3605140c08131014a05bc1ad8e731406399c74087c123c610bc1f4895086b7348c6b9804d27e10cde9608f80855316541548202822b05ec39486910b56038c35c86bb022a0cdc17a82e91e960d6c1e68f5300ae01842538bf0879b1a4417a82e906b648ac0318109001a07941e684a297e3093c1458389075a50149e389f308621654363c40324b9128e0318109001a3d2c071857d089a3d749e393e11a96280a1e6c4c30b624bcc2c684c30b561c2c7f484f506321b1c3648725078e3bd41a383ad02c90d6e7a5824f0b56099413b827906b6132c7a9856f00be435c25183cc936f1bd437785de879b50140eb853125f10d6e111922b0e1616c4031810903ca02c4927835b0b1a0f321add0d709510cde394817b022a1aec35c80e306b62fc419b8df105c60b4406e89b701464a0c01881551eba4f1c6f1838903a605bc9e58403140526de34880dd01c61a7c1908cf1195a038c65e816f19664f1c6f193cb071232bc20189b6996732c4a014cad8d2216ac26580dd0d3e33c42b78cb3195a4b047be844d1be537c65f886910b56132c257856f0d3e0c840848f2500be015c0308cf1195b14c46569403146614fc51d43378e5205ec35d811506b62fc434885ab099615d42b780e30e1643346f8842305c60b3419b8df327fa07646fac02f250537ce06e940b0a6205bc7ae93c713e6100c9e54337866e488a6f8c5ab099612bc2ba8109060a017c02b83f5055637a46a492909bd31c2c18a906697e31a442d584cb095e2fc46f481051be2129c048849f0ade114c30193fd1fee0d2c18b81cb026137c6253809b0062127a6f4c10900ae129a5f8d0d7093d2136827801686b71ca40bd81150b621aec35c80e30986018c1ad897b1d66213464c8feb1fce243465e928302aa074c1c4858d24ce2fc46f1d217278d32f69fe81d0921b028c1db8f5f281a36ec6d68d511ae6328c6c1849306a606d4486484d80c625ec26185ab0d221c2c4268feb052e18b423686ef0bbe08a48cb8de2909b018c9158109060a079405882270b1a493c1e6cfe9280211a4901435b80c6130c394817b022a16c42d58691109a0d6c64c8feb05a232f495783190d8a4ff41a683cd1bc716349234de1877a377621887c90fca27e42c885b89b17399c9eb4cbd81fe108c0318315074a0df40c291bd27fa076264cd0170e830fd4182435b909a118c34884c325e611bc031872902f604542d886bb0d72038c2d587110d3e32f41fa82e31de6089c93790b7249e177c35f9235083e1c6c6078d4900da12642be858d0d8e1d0464c93d924760d6c6c58d4b1369362e9e28d4b89be4f421adcd4b1b1a49e46c2835b1b1532666a88d7300a24fc23a0c32107120cec3a093d9193248ea3a0cd371b821d046ca4d4983a20cec0eb4cbd89864bcc031830508463fac07f82d1052e2e84918920e97430c541d2921d06fa08a4839484d8d22130c97980630e5205ec08a86bb0d7216ac5d08eb3034a0edc65e83f505c648ac80b91c7044a4e8c0b28f55109a4b6c477484d834a352c6c08c9b19e6044c4264cbd876e1a44979846f025e24846b28dbb1b0635446b985e904be014460e4ba180c61a442d5870b06420c5420f8ba107ea0b8c779926f07c12e8634885ab083e1c9437885b109864bcc031870b060a0b440978cbd205a12649ba84f50b1a3fa45d08bf8997b038c34f8cb381ba33c46569163280532b664b924327fe32c2097d09d274612a208ac6bb0d7216ac348817b0e521a7c1908425020e040c09784cb0ade4ccc08a82f501ba32b4659905f197a0eb4145808f1a92071c1074d4981fa3d1c817904e997b037465e8283013a00c47ae93c7198b48a46c08d7d097233ca65ec24f19de4fe4a014cb38d22)))) (q (q (q (ReplayFast.packedGroup 6 0x15c941809b1ea604242318159093202c428a86d50da64c1c18243d580ee05ec79286bb0e52029434885ab0e161d2439283d1078e0f4c1ea841f222e1ae41828b75202a49cc4a680e3076e4c8c4a3940c929b056474a8d49251a0d9c9a58c0e928f129c26184a908c6141c98386d306911d2603b817b1e4a1aec9158729014a1a442d5871b1ef21ae418282b116ea1d2464c805f00c6129c883894702b24a324a3d40d225e21340398c968e930fd47bc80e30d2216ac38590b505563a543a4923526464f0ca064933801a002c084484da102216a3a4d2c12736068c98046c58182030c4a341a792c62534060888880ef10942d58e870b561a4405281a700ee4a0c0188749034e213203bc6910e5205ec05281a70d8a040c0838bdf01c6488421285ab109a398c3a48ed3060a0fd4a04893322f205640ec838900ee28cc26b8da11b5e11f46d64933876e4c8ca068dbb194636b46df8da31aca01242f4845a8e93132c27ac5610ade13d42884077996224cc29f88d11652138c03b8748926723242be8b171d462a7439f85911675232626f88c8909b1a443a0c5ab06cb488421283648d8b16ac910842522d2195c36a85f906ca132c2b785610a2e13d60b0933686cb3f9c10741a78d22040c08385ab244210940528729034e1b1479784f501360584222918506c91b16081810708c20d9427ad289012240721b2c20f2746026c9638161062a486c3a08344834f1aec0d384a6832b486c0ca8ed90695069e35d80a5084a069c2548445253d069e23084c30d7610942d580a5041e040c34892210e520d949579231076e069c18c86d3001e05341a5834907ea08ba1b2c691244218b4083842503c21ca438583150de21ae418292d524660cb61fa922e834307640eb8145035505b62bf857b1335029605283010d2202940b691370b560d9426884af0ade133c0bd87290d720bec0d0812300ba25ec0c093c719da13d4362808b03a60cb400b8fe725660f1c39246c5822a02844f98f7d08063d5421787c30ebe29e48c688e289eb0edc0e5808b10990cb602e822f19da005c2e98317215611b20d0c6910b5602941b284d1095e0bbc17d86bb02da133c19b913702f61ca419686c5024a02dc06f803502aa07641c481a109ea4f1a0d0c57d126606842ca85b9127b1ffc3af8a0c834326cc0d089e09267045449984311eb2490c3e1893d0ebe07b2499c1151eb2322c49989af136210048fd4a0d94e247dc4c546c5883e25ec1d2806726010cb634884cf066e44dc2d584d1095e049406f800b006a00cc4bd83b71efa0cb47aa88ee89eb04542be84310f861d7c0f68a030b2a100c39f84d7132105b605283010d2202941b284cf08c211942d5817b0e5233cc04b816d1d7a1c949108bdf07a20f1c1fe841f0d760bec25490d70d8a39cc65e842f0f823a049eb8e6702de28341c484f503a928367398cbd141a10ba362ccb10d8a045451546c58afa362a0b6c0a519e61a441b284cf261216ac26884af095a15d40bd87290e361aec17782fb053611945ef86e1012e11842d584a921ae32cc381923124921b1422983e302aa0d2c1c4816d006e47720b6c57d02da39cc2188a0d8f823a049eb8e670806283454191fb133d28360bc853b160505b66588ddd13ce28345138a2514361654206816c9bbb3d646ee4d8b936a3d645144cb3874a4c04659907299e71a440528365099e11840bd86b90d760bec49085ab09a212bc2678cf3024612646ca8dbd097a33e2679c4a91f620492659c44724392ff6019925497f325ec75c4365814a0c041b24bf58ebe47da5ccce431c9a120466d43658d22029407c80f517be0d94090811f0d761ae407880f701c61ca45cc4be3897633ca162c401058924f626b893c97bf16ac88b9083083e1c925cccb751bc60e2496d940d03b22dde0aa925496eb36ec651940504b635ca364c3b72646362a27ad079068d0d9605281210d76129c0528121023e0bec35d86b901f203dc07185b102f616342be87290d2216ac38584c3216e11841588fe906ca13d439283fd083e1b246278c8b1bc2279a1b2c461014a048408f82fb0d761ae407b80e30e521a442d5869f064212a41b290d70e4a33c41fe8cb3279a39ca158cbf917fa2fb45fa8be316ea2e642f1804704b60ac21b2c461098611bc0528121023e0bec35d86b901ee038c2d8817b0b1a1ca4348870b0d3e0c8425490d719e232cc739836521f613d47f48bf916ee2f7c2f98b749b170edca068d8327aa322a6a5c3f522c133b60169255014132f61f489a899174f244f34821883e1bc481146c99ce6045441044f58d2216ac38d86c9255e13d41d28185260121d60aa803e90434d542174337866e3aca08ac3e907ce256a052c1150d2205ec2d584cf1f5a029417a80dd05d2208419e828310ea017413c84d1095e12b414d85750ade15f43fc8c8b07c6280c646c5950806137c39f4c8b9bd248a40478017062e0514959813090eb34746c0810f19e520862be93e10ff2128e9d98f5910ea218443983cd8802475a19ec33d0946208467b41a189ae490a052c691022a133c394817b0d721aec0528c8d05c642dc1fa85ab1f5a13442578575079a03649c682ad0066003c00580371bd212a450793c717e205bc0d081d9071210c43e08e811cce280a5f8c1d11219283e6918dad1b7e35cc65882c309ae) (ReplayFast.packedGroup 6 0x92e0a881d8836342dc2308063124212a40978cb103623cd4a0241b187ee056c01b81f2812708bc04940a5862e02920cac0770b621cca0bdc6b51f8636f425b8d94827b003c01d803d0b1a0d14052c3dd06324b82049d35b1f060d2a03bc077060216ac3488093014a05ec26884cf036204f4267805d013a05840ca41b18d2216ac04984d1095a15842b78077099e05ec13c86bb0d720294984923306cd04f60ac813c832b134409ec56f0ac204f20c0c115174905ee03b80a5032a1ca40bd80930d22029426785ab09a215bc2b08077049e1a7c0c086b90d760bd417480dd067a06c40348bf883630374190824b280a33bc19c886683031a442678fad0afa118417a82e901ba0cf442684a3123627a444f88bb02ea1034154409380ee0ba418086b9014a1a442d580930302015c13c828303620564047834b0daa1b4c2ba81091ea602c44bd924f0bbe074c2348c0e8363015c04e92e3006213d20c0c09300ee0c040bd82f505d21aec35c80a5030206542d5869101ba132c2578e63049e06c4084805f00c21b24a0241b18b5610949108103041e3ff4a0281b109e9060603b80a5030206561d68e948303018c049897b00ee0c0417485ab0d221ca40bd80a506ca4ce435c81090162493c5fc82f501ba1aec071824f0d3e0c84a0281810ff213a4234853324521bbc21885df0f821f0c1118e810ebe33bc14b874909be030c65089c300ea239a049c077060216ac34882e90d761ae412780a50776065402b809321220a0c1ea84cb1ea612bc212820f0a0a1fe484392288a0b36146c38d891ade360499f8d7e87ab01dc0ca8283060205ec17a80dd05d2024c05283bb2122015c23786bb049e118424c87f907aa48ac0d182b119890f5634f869101ba3d7442680fd07aa05349dd43d589ee137c2f9419580ee02941dd86bb032a129a1ddc3ad02b216fa0cac6910d7201dc174830100c6065408480b1249e16ac937817b08c2130c17a80dd0d76038c12780a50e161a7c19084a90886141428383bb1d7250143fc884d24521dec1ea8277138e030c67745f39b6636bc6c98d350c1a1e0a0cac07705d20c040bd84250b56083c34892211ffa03f40f0846100c6130c23782f501ba1aec35c824f014a1c2c34f8321095250142828507032a1fe442692290ef609dc67784df194234d46b181bd0be636c23bdcd31193606f44964749913247dc430471b818224d2100c5950e960802364d107030113d62d584252442083c27a932c8b67135c4634575884a4a7a19cc54910b506c60c081970dde1bd42ef8449002d01de052817b00ee06c435c86bb05f61a442d584d1095e15842b784cf067216cc092805d027a05640b080a0867316ac26885610ade258c25684af099e4c24919833906cf12644d8850e867312a4092844501bd0cc64e091f712750ac618a841f06f906c6348807701f206c407a80f701c6029439485ab05621aec1b384cb0ade15842ba857d0d720bec08f81210e921b240ac81d11d2a144428986d506720cc42278cbf001e1c6c5bd47498d224b043a4818116e91d261d28e9486cf1aec158869100ee03e40d880f501ee038c052817b0e5225ec17d81210afa1b240ac81d102de0d9c5014743862e42aa362c5d3232916ce06f8161251d0ac603b82b10d7615b609084a6856301dc0908077014a05ec39486bb0952110c22286b90d2203e407880f501ee1a7c17d811f045e130c0d880e30b561c2c19082b119e2141c282834b0ada07440b78367138e031c4a1456d876e0c5420f856d0e49141628485051fd115b61b9890c87ab165465e93be86cf4d743bd8e810ebe1f045068cbd066f100c217424b9da62532082c33b06cd01de08280a50d2216ac26884cf0ade158403b805d0e9204f67b0851281b3135c46440778d2216ac08284d1095e12b42ba85610ade133c394817b00ee029438586bb0d72092c19b80d912f60f5474a92f5281a2dd42b680dd055a108c09e456d860a0acc50740d9899e002c033846b01b20cf45ba884d02b207421eac6910b5613442b0856f099e25ec1db815903a2144c28886d50da6113c00791050355092e2679309095211842328443088a036419e83d5109a348c6df8dad194633e46dd8b75008646ac1258d6487ab05644d8851287770c5420f921d1e464a6a14bc595040a0eec201840d12c2472444f4229994212346c941b180c22f7a0c0d12f0a82152459c410581c61ca403b80a50d2216ac38583d5057e108c7f5810501fe1b143a486b90d760b8c16682d1052e08a4265856d0ade15840d889630a22144c01886d52506026c9f3846f0672074c0c0816f0e8616cc90e93db1366322c1008e810f82478c4f0c4df117d26ce98b8d5e8e8736846b892430e8508a63a4862d045226cc941838500621bbc9a88514936718b43a48499246614544d8c6d30bbd26be69a8d631b263e346c042299742483c2eb82288e9305640b0809a8d8b0f5407f81051fd61ca40bd80a50d2216ac34f83210d761ae417182d1052e1d24265856f0ac203743628963a13a253628883430a1d1d2634f83210c5a251c4bd8fe708da1bbc3a48229a13a177c36a82290a2a053400b49478952427406e86c599e21b144459243097635dc6e382551ad11b1636292430226325a486d111002d1d26486815917e10f5603b89330b561a4439480a507aa)) (q (ReplayFast.packedGroup 6 0x31f45c98bdd18ce12043eb81b50f2e3a3c3a9880d1c2701bc03f9005175a007464382b30ab22f226e3c27b07ba0f5c1be8dc70c65382e0e08bd49b8f15ac2b885311b8d38062f191929bef308c5e78c3d100a312a6f9cdf1170e317423a8c529be337c45c0847f189937c6238848b1705378e386870b25cd37865f9848f17dd377623c8c689b8f1c2c3804dbf8dfe30da6c5c62d0a5a1c1a6b9c5c31e5535a6387870d0c0e177a6afc6031931357633588d68da30fcc0f945ef89f217bc3684d4984f644fa116c5fb04f60ad41164c2d8c2630b2214cc9704c2096c6ae41dd88060f94188842903ba1f02698c6811dd9348e20185950e7d17ae01085eb0881341e1288fa48b9f173c3684cb7a5a2095c1288cb699e309ec6784cfb803e46da679c2b3213933c6159923e99df187478b4ced9e2a086a666cd5f1ade094c64d4cc5a4c639a2473c8e72255231626f84d7118932fe9d79150996732cc65a8cc704a23302659ccb304ba095c6f24cb39bd6094c70148cb8b26232a009c01326e132c63358a0a995f05cc20482a89933161c7424bf986224e2a5f8c27d0b792f7e10a8d6290cb0f9443244cb8d3216ac2654b9b8b0a4c3a5bdc58b22b12dd613091c29677007c852497b87d225ea331c3a90cc52c86091905894570fcc9894a27828e49fa512c3ed231103fe07f9142878b096c1e2478f80aa1e3a2cdc59b22d5286e2058a9a941f164c50248c98b2623242dc40938b62024c1818318941b101420083ff154d27f6666848519c5270e26884af01bd26c61f781ec92f70fbc5394875844a21d24b1c0110016037a0a2c9c723ee250209ec1450279231e2c985950b2227f2426c60308a51fe607393bc8bb7164c2ca888287ab100c8ef429981ce495a049c3d5012506862b5857309a106562d28530825f41e492c40938d661aec09787f903b205140aa81d70bb6024c2678067032a0fc400b81e5095e1344865856b03420c5420982ed05fe0f848a590b705324c242549031213a501a1b4c31503550d6e033846c84530d6c2dd417b8c62177a097c6b301261fe41149213025e0da40bd833886d3024c9b98ca31b5a1aec463412f899e1184232812f109a05ee06e833c825f11bc6518d231b0636b46df804302f636ec13180dd19f246ac1b48d651ae60994097417b8c9e05ea4b0c5130a221b547ea42298d6608a2463cdbb0926231a114c2290126248426793e108d2118419e80dd07ee258a114c7f901260c8426786bb032a08a426782ed05fe42dc9b9896092c713cc0fc84cf26a64dbc865846c92c336ec6518dad25ea124c44442298d721a7c17682ff216e08a24a6cec90a5d08a62308465025e2484114466585321992251c4a30899251e2ef8293260d246e2c9873e922b0fa439f49138ba611b2486c3ef03d5239e9f1884691973bac2dd48c9a2261ff2461c4af0999227e1e883c7068d176e2d6809300ee16c42ed47838b7a1d0e13e84308bb73a1c20b873281b7005400780da81271acc04944f5897a33da125c4051dd9024e1ea8092816315ac2b984ca812701dc2d8809305da1cca049c6b90d76024c27a87f900ee1a7c2d88733086a0bfc1f892131e96038c1908e950bb602c48a68947049502c618a939b0212079405883e08bb72fbc5fd84bb173513d604987f90d3e06541f884170d721aec17f82f909e90c5e0078317029a4d6a27ad21301ba041c0718e9509ea176c8a6824ba646092c5ba45db8b5a083c081810703c20c548c18cbf2296132a27ad213020e0c8425390b7128d0d9e1fb921e86730ce4463433583c24852114ccb10451092e2ed8ca11b5e360424a81c111d9024e1ea809284930fa40f642299b5a328c6dd849309e906a626b88ca834f33ec79a413d89e21d0a049c5b100ee1ccc17f8093027a01dc2d8873307e20eac45d86b90d760bb421a81a90492069c0eb81d900be072408481e5016203741b392f507c2176c19983351b0236bc6c98ca11b6a358c24a87ac834f09241d588bb01c64bd42ed81a7045236ba124c3ab0495024e03b85b101260bfc39941a99ef6227a049c6bb0d721fe409e80770b621ccc1f882ed086a024ca06878309be36046d782631941024e0d48f2f2472037412489332456059404985d7113e2dd2124c1a91e5e48e406e810304922dd20d4c8bb216e06a406e8b74835342dc03181df03523ce40848d0703f207cca0280b1195e158c96b41a980c6131c19080fd041e49a47f381f31e6a00d465885db1c4a336c7058e53035220da2edc4d709be2222124c2490bb6227a45dced308961cf4301834a913f0184124914d0ba60c5436b925090cf17f47cc867a90c317dc2fd83468ff301dc2d884390e651e0e8c5833911851dee2bd8b208d931b9459445f3931e030446045759cda26aa282c5051226150458c45058a8a14ec48a413d827a0bfc0ca44f59b76328c6de8d731aca178c2a8801f211d128e01e91b087ab0be40ca413d827a1aec253436587de47ea0d8cb5d0a762d4209ec1b10d761ae42d8819508720bb417c83f1086a04f41b284a886cf2fa45cd84bd17f50d96230846300c6131c261909d06ca042493780b1249e48d42ef86030b1a02941a34365898e4b24107413d87e2118426384c30b6224cc0f0813d09510c6603b8732852f164c8ea41b18d761ae403b85b10e6610e417682f90362) (ReplayFast.packedGroup 6 0x1e3c7ff805f17651b8e1b6850d0dc51b163ca8d690bc617945d58c8305661b123cac24f17ce035c21e836d0c76120479d463b809235a4615863b00362e741598559186a179440f880d10a63f1c61b86271ca230ca31dcc2b038218ec74c82b50bca156461a436d89020124127836d18562ee400e8ff90c7617363a98673102643421b6c6830902012422a8d690c6a09e412784a706da120400e85cd17822efc7528faf17862f242f186271e162f12371c6070e1a1b5a341c1c103762f0231dcc2b186207042f18e988b9b006c00e8b96887b035c13c8be716fa09e46b4824f170e11f47d78b930c4e2e3c5ee8f9a81af35a4305860704f22f9c127870f0ae60f7c2b583d70ac61c2c1ee80d716fa2e0c781862906fe2e4c5c7835517ba2e545c3843d0b9a19cc5868b8d0bc61974700880f0ba21b8c2348b068b9b35a43058279049e0bd435c8f4d0ab22e341908b711c0206fc86f8810887b2e4c127870b172217943608b09162218ec174880f15461a0c2e840d79ad2035c21e8c61056a1b1221ec0d717ce10f4303870f0ae60f7c2b583d70ac60f74781837f0b9a0ad43398f4d06021ae41908c391912011c1aa88371d3601d445a45cd9862373c6388047092a3a6a06bc24f17ce10f43ca8d690c5215ac30385630e1e15cc1ef8f030bc6182c06b85cd17c9035e2f18d690c1630dc6428c77008e12540e08f9f185a204c1618753176a422c03780811792035c5d647958bc6093c5f3843d1ad2182c61385cd18ce189c6318795101a204c74787531e8a2ec462e84950382422c0378081177a2e8c06bc10b056602ac06b47959ad2182c2f185cd18ce189c7008c628b9b205478e443d9ad210f434f86730f2a309c63080470bc61a8463186270b9a319a3cacd690c0e1c3c2b983df0ad6158c78186290f2a32143508dce8f2b35a4314843d0a46320461985e3008e173641d84950b99148e35086a518d9117624a919086af006c089807c86a714b431686fc846709e412783d707ba0df413d823316fe308c6218bcf008e184c1ab8c4b08ba148c61d835310261d4c63d81b718810d4e386870b20761a7c339882506a63112291cd690c4e311c2b585630e1e15cc1ef86071e0630f413c8b7f04f6310c127870d0f2a3124291821f27591e562f28f0b187d148e2b585630e1e15cc1ef86071e0630f42ac8bbb003a2254620445d891a120461d8c3d0c5a35a21abc27904662dfc6118047179e09ec621824f1f121e5c7478753101a0d5c22e8495188111769048c490ab22eec00e90c886af09ec1198c431846093c5e78f891d1e2034309827916fe0ad41ab8c45092641721abc27b0466310c611824f179e3e24747880d0c2609e45bf82b5056631145cf84bd06ae120461e87951c02311a1abc5e318462f3c7c48e8f101a1b843098df70c7a1e541a9c6a1188d08ce13d824f06a611741198c2f17ae011c78e81b50f2e1d4c1ab8c5500421fcc03f4357849e09ec6178f1d0f2e1d4c0da83571e9a0c8441b435784f630bc023824f05662e9c00d8079022631aa119c35307ba0f5c1be82330a4619cc3dc8bcd18620d5c3508b088f73148c307845d049e3c74747880d1c0219cc5fd452388ba093c34f82f50a46172c249848d185231447a68321106e06d47054523901a20444098e8f0f6a1d4c78e8bcd008a0d5c0da839f18f60c847a68c2484670d4c22e83dd07ae0df412782330a4630cc3598c388a47148c0238e9b092a12343dc42338a4619cc40285e317b208cc61848058c1e18ec4068e8f100a124c78e8b8b186520164028047107520165e683571611148e307869f0ce620146188bcd1866178c3538045036a2e2c31f880d1026214c3a9852318f62dca5c5c48d09022dce3ca8c26900b1a7c339860f008e020c747880d04662f6c5ec8f9f0d4e1234240879517a519ce38786728467011c0418e8f101a1e5c3a9860f036a20dc1908805107601fc0378f9f0bc2006411982b505662ea2402c1b5008e020c3cb875318f612543dcc4810b991e563148d6918a1173662e8c5318e618a46b4445d84f609e41278b8b16fa2dcc22e85cd17ba2e3c3148b83100a11f45c345cd849e3e24747880d0f2a1ee41aa861304f218ec2e686eb0a422e1a5eec70f0d3e1a843398b8c88bb093c13c8d691702406c2428b8486a709ec1ee83d706fa09e4127870d0e160d4c22e932717251176387857307be15ac2b1845d185e2f3461b8045036a18b47818d690c0a309461a8c7b1856317c3a7445d808e1174305862d18fa2f743eb81b50f2e3a3c3a9880d1c26125463b4c7b891a434a22ec0470e1e1c343858d690bbe1784302845d18f636fc64987069b7f30745ee4c938e1a15ac38585710dfe14ca63dc45d17ae315463d81b5004201fc3a78c6f18bf3ad47db445d88ba31543f9c48b18dd117624a848d18a50d4e13d83dd07ae0df413c824f08ba35a46f98c930e1a1c2c1a986ff17250d4e3f983531b7d1fce386870b0dfe2f721a9c353036a371c3f987d718bd371e386870b0f2a1e5c1a787531f1601fc28d80210e0e31626dfc70d0e1636fa22ec279192609ec1ee83d706fa093c385860b1b8e30bc5be8bcd184e30dc24086271866394c3a688531f9e1172729c1b5090201bc03f8b9d003a0acc5dc8559186a1794728c45b1851371e3058279192609ec1278dc70c4e))) (q (q (ReplayFast.packedGroup 6 0x15ac1eb870b07ba15c42fb937721821b5c398904d068a188431184f7029a05845d882fd05ca14bc26a8f47181e2fac5f38bf31812463c5e54c4398862fcc23f8bea98872fdc60686bb1f2a2fcc2458be898030c9c60046d99d22180c1a286d8987b0164050809d06020bf43984c3984de190c0d04c33808e33ea618c6b90cf1189660684390c4a3caa617d28b0f850db61b68493092a31a20d0c1a1216d19062b185710c8130b60138be0985313dc33e4bef87be086c27b91a297bb170c3974bd98ba61bf25ebc40307d215fc5e9d26303d9143e274850e83d304dc0f44bcf89ca1cfa5e6c41926bd2c961ec83cb06890a9610a82a49637033c808491791de285c1cc8a288a0b141448b43299c52396466f8d450652383a48bcb1b164a14f448b4bc9872e10c25e2c151224d2f061d290b0977f10740c583a521791e0e2728782977b15ec2934bbb87ca2eea3dcce811cfa399c3dc912a97770e642164bb987ca2e925dac3e90ce52ece0498736974f104c5d34bb187423b7a5d7c59322492eb62078d30975705cc1144ba98b264faa5d3c3a121792e8e95d825304c2385a402c8051ad92e7e9a787fe973b33841298e10972b340c12a8d12971b12e425b8cfc97171ce46dc4b85880210ba27acd9309ea36c211ec23d0fc12dce8b791f687870fbc1e14b7188060fa42174b6f8afe0fa469148c589ba23120e2d319026e07125b6c5410b6e0f525b0c27d08592cf603b927c907f2fd43ff47798afe20fa2dbc7790b6d2c5e1d0843a961b1cbc6e84b0788ba34da57fc42522f12bf623a8ca4943b16a49fa483b812e07623b8c77103d5209618a83a108260df240ac21f0695204675885bc900b32ac1298d7a8fe737046c183271ac91ee60b786e10a691e5e6e28d9f09f634f23cad2dd19991d9e2ce85308dc7105c87046c58aba10ca351c60d1c0108a62ca8409045117be19385ee8ce71014216466789763662322c02b248117be2f8802919da17ba319c05b1fc901f60218111092601f20dac045036918062f4863c836b007c0da825d00fd147e28f8d4d0a4236a228fc51f0a3a355222ec45d1a6613e469c445d89fa13ec6cd444194822d8431b8b3c87bf00a42204027804e2fba058c56b0ae214bc5be8b9317062e1c1aa851d15f9009e013860117122fec3008d6908ba180476985730ad60f7c05891bb094d18962b585630b8502c62b585630b8602c4385872f0f2e2d8426f88d48163009c300909d05f20f7c33385730ad6158c05886e30c4902c630083df1ad218cc31380b08c6718041ef8d690c0e1c34345863287bf18040138cf31da60f7c24c84bb16d90f7e33386011ad2009c84e856b0ac601b41ef8ed305f2191425386290c4b35cc35e43df80da009c300909f064235a476990d70f720f7c3518625094e18a43ca46258c3e18843128c8518e6311c61981c1106d0f7e30090d70f72009c76987671ad2181c1ef845d88ba1b121efc06d0e1e15cc1ef856b0ac6129c0bd8f030ce631f23b3c7670c6a01b43008d6908c6129a3dcc6010c0e00f401385630ae246d23cbc6a718fd1e5635386a318f11d9e76986018ece18045fd41a185a206823b3cbe9096e2fba39dc059237d19ee7cb8eab1ded180638786010cf51c1e0278ffa8dc73ef426646c58c3e02c233dc2b50cf50d4e31083528d072f9412c8be68377012400e81bb00fd19ce61786e107ae0f74621837f04ae0d5450e463b8e1e1c2c169862a8c1700e4861460584ae3c722f1cc5d1bba31ba2e6d123224108f63cc823c88bb17ec06b443d808a06d463d417b8e1e1c340bd402784ca009a1b6cb85091e2e1a013c277004d05c60b8800886a71c3438586fd0dfe146c1a88220804f009c13d8bf684672bfc58b4221a06e33ba06bc70f0e1a4e1a013cbe7046609e406b802716fa2e04110804d16de09e45c2827909722db41a1c0350566047c79a422184f208845c18613049e1c343858343101a3a3c041823b17260d446c5434384f21d9c5c34221849e4e5a013c0d7049e009c0248f9d0902184411083430b95088624080490e75009e06b8be70466093c0138c25008e088478e8e8f101a0d4c2498c5086a7184c74d83439f3e1a7c3398c5684433134386870b18b20db4296862d1fce1784383846f06a240a2013c24f0bce12340138eb5101e172c872869f0ce630c43538c28804f093c1198be704420d0c24685e7004e1d4c40990e506a5009e1278be70442123421e845d186a009c5dc445d808e1a0c63d443d8bce00842468fb909ee093c1198be704420d0c01c812906a6011c22e8c7b035a05a41118beb0e1e15cc1ef856b0ac63c0c63b43538e1a1c2c6138353186d0d0e24685e70c1e18fc407880d1d6a3a3c78e8c351f6e30aa110c48d0bce0084127870f0e1a181421e860f0c7e203c40688131d6a3a3c3a98fb91e3a13dc36e8221043e0d0c33d8bb9186206ec25e807f01022e74021810b1e6a2eba21ec605091a179c38785730e1a0f7c2b585630b9a177c781860b0c7e203c4098eb50ea63ee421e84f706861b722e6c48d0bce1c3461390e5101e3ad47dc84f70dad10f661b8bc9008e06ec63d436d8e1e15cc1ef856b0ac631647818c4c81af2f9c06b843d0dc608cc1b681290902093c31d86c500361e542f185e518ea320c2e691908f2b006c24090e51d32204c0d681c10ea6) (ReplayFast.packedGroup 6 0x1a1e2488db68577363412f8d6b238a373c13782bb19e6179e6db84bb19fd0aee6e186351b3a127c2378db7057635e412a8d6b238a12dc6e742bb80ba179c1278643216e374c15f86a50c1a12e431c8cff101e20348168eb510321f343438d3b0cba07346e78d8d0576097c6b54bd180be018c28f4bcb837a06dc69d84bd1aa92f1e1d3870087bf0834105855d07bd1bb6010848b0dd92e5e01790b286bf0f941af458380a22e5a1e2c53b07890866013821883d3160c0f44265804e09925e1c1e11d412ede1c78bf88eff16543bf4bb1804e431a135c02704d51cee016873a8c6316a4318469388461a4a319c4131761143e2c3850e84e709cc319470788f21c1a317c62f24890d7e1c5835e972f096460e49478802457a251ced709450f6e3458946814b0f6c0524b93883e4a6a133c02704cd2e461d692948e47107c39146cd8b4e26dc390431d863a1b32518c4e309ca28c25c7c4e90c092d865b085b896df0f1c8ec410f87d2100c2ca8b6f085e043c92e4b8789be33da5c1c3e919892e061f386d89237101448d4b7f87da472226ac46109a92df62708cf696f313946984b4187ca1b5a299c1cb0a652b9e1f4858503d52b6626e8b6e959310e46bd423f874608fa52ec0f71fdd247e2d0915a8acf1b6c2c38566906f0fa4803931a9063164c38b43598e120a343408358905b15141e747778eee07ba214c429192e35d41298d668f67172477d47ad8f5246b23c5c3ed271d1e1e1928ef9037e1eca3c2c10d19551b1e36384308e3f1bd42e746938d261c9211fc23f1dbd1c3e02f806720311c0e6ae889a823304643b085ba8dbb46bc10146d98806497c14c46d78afa3232367c1750a820aa2350c0f7207d1a6633f84ce83ff05bc0ff4697a57e133c0b7867f1cfd1a0e2fb8eb68cf71d8408c46419d0e4bfc8fc463b8b220f3a318c4f1032e14ca312c54123c918262ca82988c0b11840ca45e38b421cac20c87208b9f169c38f4571880a0a5a2b5c6990d2e177a292c36f244d148e85f86c10f0a20b437540898122022400b44d5a0423dca25ec0ab00661e9a21ece8707bf0f1c0fc43dda46e02fa088cdb71a52044465443cf8af616e21e2c4e70b2214921bfc5ab095a1a5c268437d8e0637a437e436d8c26011c2f4825d003e0db411d837d00fe0e3c84790e486fb17a47d3436d8c2617a412e900e86c7011c1e28c3286a717942e79004868f0444784426580724282103c065040e0de4763421984ca43720d0c05308b505ee018844c81630b4c75c402980521894013870d079e0f7436c862506da009c1ee83cf068e2b641a98be080530db41bf80b10c4a009c0d08c1b1882314c1b1817b00521d3c40782191fce2f540da8c39170d08660138c1b1882097c2f4919d18ed00a60138c1b0052310412f85e91da2086c10c837c86c7009c60d8c4104be17a43868c5d06c63d44190837d101e3ad41ef84f70dba08662fe8c71096e31a20d0c36d06fe02c431281a1185a2fa45f385e90e1a15ac385857104be1eb410c84bd2332319421e80290bd21c3475a8ed107be086c27b83210dba17f463084b718b512f62f48b8317220d8c7a88321101e3ad461483de843308645f5443d901e46747948c668433097c7c687ad0bd218441b18f510642203c4068eb510a60f7c7fa84f704322c8421e421984322f2a21ec70d178e2e5c36e84bd0bfa2f0a10cc129038e00b480141a1985a0dfc0bd836d016218946068c3909aa068434f863b17d2097c2f0852304321e2c7688753101e3bdc8ce860d171e321421e8fe717b5148e34f829d0cf2148c5ff41a182f630e426a825f0c6a172c40788131d6a3b443a98b3f187205ec2f080691f0218c401386b90d6618240d082e9049a178c5c081c1036a247c0c98bd08bc700a45f744d598762dfc13084d50d72311425b8c3e89ab00a45a0869f0c76311c30686a10cf631142fe8c4886db02c41bf84d506da18d42f144d588fa123c62d836d98720db21bfc0b106fe0db405886350c4a009c1bf828b0d0628ca1bfcc0d09aa1ae431280b11bc21814367864106fd1b3e018837e8c0b1c2c30286ce86ff009c5f98be117ca2edc5f4837f20251b3e5e58be517ce20c45fd461987164d92302c02d038e30f226acc0d0ad6158c3858bdc86ff097c12a8c22816330345fb86bb01620a1c32c437d98820c9c63a435398022f9a06bca5d0cd62b9a058cbf7181a1aec31280d70cb22e1c5bf86bb004e1c341e783d707ba09c41a98b9126ee43041a286210c463a441bf8df101610d4e5be802716f22dfc387870d079e0f5c1ee86cf064e0d1c1a98b930c420df456c85df0bf237ca1a9c6e106aa0dfc56640d797ee3034312904504e2093c013860518360d4c26a80d7183d0d4e01384911ac5035e0138c11008e304c2b9856b0ac615c48758c150bf2035c60b8faf06a63082302cbf7181a18948228271049e007c62184d50c320df4302878718ee312c36b8c368f0f007c30c837d0c0a0f741eb837f004e0f3c1a38787188230ac193835515911e1e5f381c10f0e0c9c41b4605989231d461a8c8723223c44302437d87ae0f747f3837d1bc51e1e61a87ad184a17e406b461997e62f9c00f861918ca309c36bd0bf0f0e464230cc01f00922cec3a7874d1da2214c85f8619186a0d4c64344d597ee09c460686bb0c4a009c2b9870d079e)) (q (ReplayFast.packedGroup 6 0x42fc768880f014244746e780790b961a9c6db40a19da635ac012801d1d22375c022805b1952007c85f8ed1101e1e24414832709ee01e41a9405b82e2007401d805b037635ac30390cd04d208c40ac80a08377370c0b88025008a00747488dd7064e06ec27b821b0f123b44414880f0bce0d4a10dc01d1d22375c85f8023043506ee00e8171008a00ec88e8dcf03760a7c10dcb2119fd06ee00e803b223a373c0b880451da2203c35186431ba505c66e185e7004a18d400e8e911af2184c6eb80450bca00ec80285831466203c4098d551da21d4c0b88ca900b2071c04e8279024635ac67f8023217d05c61c4801d1466370c03681c1051601bc48e90cd19fe05641598f4c804b00746c680251ad601c613b80b0804b36340b8802504da35e2012cd8d004a05c4022801d1d22375c2f28c03180e184c1418ca9003e011c6e190e52052203c40688131da23a3c3a98071043608e403f83230656101c14681b706c100960b88283004905c60b88ca900f201145194171808a007401d827321523f940e68d791aaa010402b805d014634a46d481231b6e33fc23c87070152008c47687d902e21462022c01d049e01146c680b11ad6098412a8ca904e635e2058c6070c150116127801d0076098c12f8259195235ac6bc8b970c0e43340ac8230807b0d5c6db402580f232a200ec0251b9234ec6028dc3068e32a424a81bb1b5202c46c682b5003a35ac01e90cf0432375c6bc85e504b63fb200ec0251b9206ec6d480b11b1a0ad46e183471952125469d85e904c200747f68d78803b00946e48347195209842f481bb1b5202c46c682b51a76370c24a801d1fe601a41368d551f8a42dc0228dd305a236dc0888f3c856b184c3068d791ba601a4133c26d1f8902c60dd8da9004a37246e183471952125469d826304ce35ac1b6882b0f0e35e430683510162374a133c0251b92370c1a38ca904c606ec6d484951a76301410c8d790c26422c3a988131f3e172c6e7869f056a36dc352865f1ba506ee69d8dc3068e32a40128dc9092a01241338d8d04c63c6c0dd4267804a37243088d3b1b860d1c65481bd092a007460285331ad600f48678dd70bca13f474c909704b635546bc806504cd14ce0de8b74868f370c1a38d6b0a6636a40128dc90c2217b42f48d3b0caa1a1c6c686b70fbe204c31f863904aa35e43218dd30d4a36da35bc0251b9218440188ff51aaa42540908db70e0e34a2343c25f1055195612782830ca914ce6e183471ad617b40128dc91a7614cc127826f050635e48498d8c8a67370c1a38d6b004a372401885ed093214cc6c6825f146514ce02e809f0242028451982551af2190c9508f8120fe14ca32ac82b1b1917b60128dc90bcf123c6db4347a38a373c30382792132179a192c46f0b9501e62498db680d711ec1a34025804a01ac6548fe30bf2127440b406b9b8600946948d3b00da010c00e81bd00d603a4127828504f636340ec8d6b064a36dc088849100f601e43a78da91da2125c10d88550bda1f3409240e99a5201b46db8111092201e46d487d30d76376a03cc04300f61d344298f191f9635e47d58dd280d734ec6e181bd003a0094694804300da01ac6aa806700ca36a46bc847f02223efa035cd3b1b8606f400e80251a52010c036816f03a201ac127828504e236346bc80e9022201e2035c06d1b8615446b5863d1af201ac12984970d0e23b231ecd29008601b40348da90a3e044423f8fe08aa3002c0368dc31a5233c467f810d217214d428f812510b1009669d802500be015c03180611aaa32a46d48d79035e007440c8d6b1b862f4423f863d1e0e33ba012cdc3180a00946b584c71b522ec46bc8d3b0aa232a400e81bd08fe42ec31eccf119fe011c03d81131b6d131e01e90b8804b34ec0128fcd1af100962a88ca9004a36a424b8f771b6e1adc08f8cff0976373c32a82851b1a18f42634025804a36dc444c61d0aa232a412986b708f643a240cc5511952094c00f805f00c635546d488951b851ade1b18dc90aa232a431e83631b9215446548819050a36344138253003e011c03f874f0e9a3b4485f8dd70d6e34ec748849711111ade1b18dc910320a146c685511952007c0238253104e01fc3a6874f1da20c9410d85ed1b9e1adc7ca8889a0c236a2263c5511952007c1298047104e01fc3a78ed1217e375c3a688530bf23014604851b19de36a424b84c709863ba422548278382370a40cc3631b9215446548253003e370c31e804710321d341ab807f179633fa40cc3631b9215446548819092e36a431e906090330d8c6e485511952094c31e85f91112044c7ea8cfe8c7b12446e1455180ae0484143908c86c70d8c67f80ab023e3e846e786a70aa232a431e848f1b8518f602b811f006e095430985e90c7a203c4068ed11d1e41846d48499013e02741418d8d1df23f5c40c455186c633fc08f80ab1f42373c353803704aa007c2498551101e3b44038829d1e690d8e0718c03180e209c65480470926044c8d58362904f095430985e900ae04840188bd51b52015422d84791ba60b545ee8dc317b6209c6c68d071056355469d81290f1d2f6e6e182551b5201542f4845b1ba611e404c8bdb1b1a41946ed4bdd8062027c04e82831b1a370c5edc2550c26341c415881897ab00c424c84bb206a373a40ccd3b038e35523e6cea51b9d) (ReplayFast.packedGroup 6 0x13ac9bb452596364e9a28fc41f0df2112a28bc4e92739144e37c86928a1b10040be40af815e005a225c5ab0895084e2d491870425141e46285ba89fb11ac0ca44fb83ee0f1c8bc44c796de07da260c0ab03a24a340158016897b054409e91411636064425cc08503a109a638a87170dc219fc13443d78b5213a42c581df041a3a1c21e918707ae3fc222dc6f92562130429c444b8e421c943488738832f13c40cb8149209d11265f88bba87bf06140c78b1a876b0f7c1c7c0f320550de620b929e84171084080820a86eb03cc8bb436d87e6105c320436380ba244c29b436180ba40e21abc41701d2415a1a9c72b0b8d0d1e7d684c90e810cfe227850e866705bc350429f8e220d4414f432b8e020072193c44d0896002c489432382864c7a15dc7310b8d0ad62308edc853f1c04372801c84ef0c541d2914684eb11840ca924b257e13bc27886af273e1a2c2238f4684e73c9c0c6826f8abe1812136c5a30b121712135c0e3040a43fc3c086e1108e4d64134c4611fb24bca133c5890b8509964db85130c064612130d2f30e323dca12ec6f90a69094e2308696847b0fc478942398b564ab2118c4050e120a341f387ac845f38cc67482571c2d08b62c58ec10a2d086e0fa82199d622dfa104c209071e0e4c56a420992120e2c48c407d9672150c5a3407980f201f2041c2510105081e2c9859513ed07e62dd85930b2a28120fac57d175107061f3891a83770a5405a41b5869643bc0ec4163802e058c0b480cd275506861fc81f880ab015411e8f1882e313948b8411183e607d41e380e98aba083a058c3e51235029e03b91cc81430a34995407d971a33d203dc39706c901e627a8b8d0ccd01c665b8e051bda094c664406f97464aec6f3825b1bf501ae2078b7880d30fd46f4405b82de4d1202cce811cfa4db488d90f6808b34ac3c28d008087141c2249196807b3afc76340219d66253200dc37906ea0f82001c4c704f6000c6788d4909e9000e01c8d35098e364c8568ca119e233dc00d8dad007a122c01081bd09f636d47cb8d710fa21f5402387650eaa01ec0608cf100060c8411684f4807b09ec6c98dad215a00f40108d70807b42b465080471b2636b486d8d3509f6122c31180430faa1d5401e8ff8808717ec2f5880b1b6100866508021091633c45f6806904ca3f3469a8d21067a13ec0de804300f61d3c75a85eb100e36c201ec24f0c4617ec32986bb1b71007600e8d9d1b6e12dc25c8dcf19fe376c15c8c30804b1b14107401f8636454a00ec01d1b92007c8208ca8803b00f46d4801f19520074012846f008a35ac02d806b0fb61d640378d29009e01e402c81c70e7640b40858cff015203ac0fe90f11d8e146c1a880711af209541104071807a36a4308802508de01bc694801f1952016c00e80790e76042c6db8059008a35ac0e3902d19fe02a47ef82bf009e17a4321852500e101e600f8ca9007a01bc03c909b1af101e601e801f195200946e1851f1aaa01ac3ef88130fc21e6402d80451ad611bc6d4801d04aa1f5c110881f1b1a0d446eb81cd067e0ed2038cdd30576116a037c0451ad600f46d4801f195200946db805b0bd2007401d805706c604846bc809b0e76190c0e68d551ba60aec0d0406b80b6007c65480251b6e370c237803d1b52184400e8ff50e0e355469481210e75016e0228d6b003e32a46db803d1b52016c40688530e0e34a41b1826f1af1016e12780451ad617a4012846f007a3d446d44045803a0114012846f007a36a43088dc300b635547fa87df102636dc40f9063049e2e246e7405b8c0e007c654802508de00f46d48611003a00ec6028c09025201640e38ed9014e016c6bc8269013608bc11886df02163c8419983e106f2081c9138d29057e3f7a02dc01f1952009400e8129038e016c6eb85e500b211bc01e8da90f1e093c12c80b11b19016e2868ecc807b007c6548fe3093200946e4401f807a372400f8d6b00b6131c6d4405b803a00f46e4801f1ad643146c68c050076016c6aa826b1af2095c0948dc30382302423f806b1a52017c25e87a719fe02cc00d806f21e61d3428d8e8f1f660d440d582090a0e435a035c01f1ad600f46e48c05003a00ec02d8d5504d635e430e90c51b1a095c6788cff1b6e006c035405b803a00f46e48dc3003e35ac8628d8d038201b4602816f03ae016c6d488391af20994030855080b700f46e4801f098e35aa00fc01f003a00f46e4803b217236a46db805b1af2094c30e806b111234a202dc01d007a37246e1803b217236a483c8dd700b6363400f82750f1a35540db8fcd0c7a03a202dc5f1003e2cec193825d21c500f601e8d7900b6009431a806d094d00f601e87531026096c012846f003a41e46eb85e521c900f6012846f00da00f46b58c331b6e0d8c088403d807a01c400e403d84b60094237801d1b1a0db46b58079007a33fc15985591bae17942c18d55097a11bc0368111104e020203cc613004a11bc00e875310264014022403d808e11bc01e405b80d20094237801d180a370c6db805b1ba6183435282191ad6098400f860110261d4c03e8d2905a242dc1368d8d038206d40378d55097a33fa02dc05b049e3f1202dc05b04ce363202dcdc3003a30140e0821905a635ac75c801f06a23abc022d0791bad009600e803b1d22375c022802500b632a47698d6b003e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b412780991956012422c87e10eaa01fc7fc801902d634f20b1c1d703a602440b54135804616c40b38163088604d439b8d3c88b713944ff4443804616c4221918302c605b439b8dc503fa4f044f984df0b55110e0b185b1077b0ecc08092a482c716c40b141398e32133a09ac13910d2215c09a88ac857317e4229429d8b6223145c5428385061c344424283872e0e444554023804623620b1c739041105763488f2e829716549e740cd82020ecc6c0409d89be3602020c5a708b5008e04e85a707f2008c2c5815d0082481c0a98f6d0f1e110c0fd80cd0e0e3e4c8838f4908ce15a2020c09d0046162c0ae871107f216c428d9213029610cc0d08163008211ac10487390d3e1a4496083b3020236246bf861508be1f6c40e86850cba0ae46c342099dde1f44080c78904122bda011c09d0b4e0ef4011857d02022bfc17182830d224b0414e93c709be035411987430b7616544f6429d88c21c52141c09d0202054401183f90f9d04062be8023077a02749e08101050627cc2ca92c10f1232b2141c101077a4f04011809d05064b043c44283813a008c337842502021a7c38885b1053a0b7434892c108964ad41d986ef0dea0f6c2f084df1c5238ac6ff865d0c2e1a1440d84d30cd908de481854515690406011809d0d222cf403b87cd0b9e1c7c1e883890dde44b41ed92ed0d7903562a18b4e804702742d8802315fe47a42be80d509be040450193d11a46039c1f28a96843b0a2c86b84a482030ef42d88739004602748f484df043a0c340a88d470712093c10f81010d8a358c7c185f70c06395c71d84891f19087601185b10e7202748f484df1c5a0eb418640d593ce137c2ca85bb0ffa3a043048aac804702742d887391dde0ef49e09229077a4f0401189f30b2a15f46564023877a02742d887391dde109407091d10dde0b742b592b509be1f440cb80d51c5a089c19085e1053a0edc6b18e111a32008c10e8ed5049e0a141418e57046e33821dec09d07f219c436683890faa1ee4171857d0fbe4b043eb86ad077a039c551838b15291ab6356873b90121f2c4e884010e7610ba3efcaad0d5a1f663fe8e810c12279a3ebc077167a05447b583d1055d1f56366809d0f722cc496087d50f1308243c447d580ee37123e8ceef22051f3e03b8691167a3dac38f83d10dde0f6c1138cb906991f3603b92c1256e363a3dcc5b10e721eb626f8db88ce302742d8842515fe2cc433886cd0412112c37c8789921e0e6456646cd966210c43e487e50d5b137c2de46719662027457f86712452027459884250f062cf45b34671884a169c1fc92b10df2414c105819f04273ef43c440d5819a03547a382128cdf10943378671136e1b3435692208f4f10143fe8e8b10111e3e3c792068ad30fe40a8813d0ad11e8e2af90ae8f1f407c7b6478da1fe236a3c0c7811199027604e88d88f130c541c347818a8a216a306c60d045d19ee33d85bc8947482c251477b804e4b5a3b2c405081e286a3b0c39307322b3a3a6c5bd0ec2046a3a5c56101691c5e1f2873e8c330f9430c470783221c5a2d5c5a50b26092c9e885bb0ffa19fc07191ff0ade432a2b4c1fb052f03342b441fd925e15145a8419d8b7220243e5892f17762bb204ecb6b033a1c1c04e81fd0afa4bf42d541fd8afa0fe43c4874b0b4a07f48ff8764813b1c1c0ce84110b621e0490992fd27821dec14b88c90552313c370867f02de038c806846b08c21d3404e8bb28f030fe43c0878989d2162c0a5815d0866058c23587878b4a06547ba852e8f031d2c0fa939d0ff91c1e2be819d0f021c1a3c2cb43087e2d3a3c0c6550b5707f42d587658ffa137c0fc45ab8b4a16548ff87b90abe13c423585aa8e9f14d437090ff01c64afa383c3f903ee16c439987072366038c3a6cdc504a64f1a3a5c3f90abe13c40d0843301aa05a228bc5bb0a2e1ff23a0caa5152e0e2c5dc47079d021ff40fa419d94062cc43838741033a460c1d985b10e66363c484839315991d0659891830e0e16c419083b30e66363c1cc838b12211cee1f289d48e0f1c1c5014721a22a402c5e64717830e005a38acf530322492a2d5c017019a06820cec19725fa4c2c7a3819d230e3c842d5470d8716221a383c6550dbf45e41e8917b031a03f498f832322a51b161fc8bc48d6f45e41e8818d144e4c2a352c9270a8a2d22349c3b91ab11a2e4908dc48d0f0f9c293456981aa005a153c211155509f61f384e50afa030c33582a723fa154c25f87e70f961e8c13e42a787ce1ffc404879d0f9609f613e83c1269109f6061866b054d090613e81f4841707841d1821f062a37a4592824125964d1a080c15110290096210828f07f21954012820b020240bc2b48e86804b060c0a180248ceb0fb40f646678bae19d22e5c4050b95197e212929f0cab0fe49d4460b87e63a4c305917c8c8328ac1d783088c7f03342af931f205e04c231ec72922ad18e62118b3c8c231f3c8bf460d84c6330a305c55d247118062ca874b0c1117c60a881d28bdb19ac4a344f58e1a3b8203cc07909e917ae03a93988bcf107c393927c8bcb10c41ce8a3e8b97100455e45ab895e4c321bed23506f9043e0878bd68b074534122806520a903a697e8e9f228205442af80cd205e03a41e88131263d15662028e7b22491546200873e8a6f0c541d18b628a6720fc8fe44eb8a2a) (ReplayFast.packedGroup 6 0x8021b7d0b706e20dbc29a44678062114a016c02d11b1091e8108247099d0ef61de853488bf1c1c302402d805a1eb222cc77d1545115e2148a46888711ac80c402d80060b7c016425d9d7e0762122d0b7257a064c12e423793e6180411b422187b204c4790409b8b4e4ac2030c4a7094217e477f402d80060be422c845700ae110c030824508c216940018439005a08849008f5309be0b14873809a8443015c03093a309be026e6b893a11b0100b6001843908b2115c02b806d08860184071824508c21694237851b005a48047a984df1b4235c433d8d8104423ebc1a88f2d003900b602b806d01c611bc04d93a3006200b426f89af0cf501862d2914d2306018222bc003086a091422185b108ae1cba22cc00305f209141afc46106bd115e23085a5094e4a748b48fd0825f435c0974061a16e3ef40308f52888f175c32d42458886111c001843905f210d412292e50cb223146c08daf1942098c52342458b4a1964001920125fe460c051824525ea28c4a068dac888f111c00182f91189111e221800305f210e432c835f216e0b14523444385e2000a1dec4ef0dfd091e330862a808316941de84cf099a408429c80410df6091a1dec461203106663268452803f066400f435f8b4a133c2668fd9095a189c78f434f88d2187c978425b9366096c12c92ce84b7359c1288d74845f08bc3068cc904b6381216ccd6305b2097c1288e0c85b3389c12a8dfe858b36bc6c082591ae106fe7b18c8f193606fc65142998ba641d212bcd811942095c6b84283960e370427f8d948257078c09542758b2a16dc30442478cc21a720b4d22b126605a2104c57325e600a20cfc3ed131905fe08083b31a39008e24a84891995000e01188bd00061eb2081c67f233501de24f8031094d000e2d88733000616c403b87388047236408182e3004605fc08181098b6247a2081c1090046043c1f48103170a2742084c211021105fe5b384e507d215fc48d8b6a82c710045624109a306008c1f48103085e0ffc2008aa28207008c3e1875f25250356134809c8047008c4d4409d9322150c4cc40558b4e144a027c57f131900162c988e68007008c00280550006027402780d5020621ec8b388c0820716c4002800300aa008c04e804f01aa13a430287330b4a118429786e102061a5426780e30f1a21fa081cdab0dc211bc7fe8d7b02060d440c983730a321fec6c7410384ea058c04c864f094d013e274860508c228740cf8299019a0ecc080804f001a111494e849f1afa4e3435a8b8c813b0014001809d01aa16c4081409d80aa000c27484610c0a28740cf82088007000c45e8003013a00142be84df05c6279c55685950fb216ea001c8d90006137c6d640038006027402a857d0212176c46e887f0b66145a084c5b10006040e39987ac8007000c00292c105ea0ec414185b31b01000e00282e30afa1eb40118005258208243488711013a015416c84df1b66000c37786f5225a0bd46d88247076235c46c08c8b072e0e2c34493d080074b0434884e90b4a3e4c11c852f02060f1c1e980e31e4a405476993d10006364c6d7848913d9040e0c884e90b4a134427984af0e0e00f42888031006e0cf204ecb3111b2027402a84e9000a169401185b10e660a640c68f6f220e11a4235810320a61bcc07e84c907b644b475f86bd19724dfa081c4e91ede1b8417182f502fd0276084800500463eb407e810325820b8c95a91cd00aa0bd445e8a290762137c04e8ebf03b237d49c68d630d762e54060898a8213001434892210dc2008c7d680e325820b8c17a8109050610c43e0888d116e0b1445342d9952a14344b9429d88c227cc0fe8595080609ac34b4299a30609d61d981011b1d015646c80550f590426561807f8a1a26a202ac8d90b62008c03f80050e66015406ac69125e612bc23084cf2496017c171810880ab4b041718055278e1f7a02ac05501aa138c2de87fd10121cec74087cb0b2a0a643a0407f800a16c439986911e56008c2c681e11f5a109491080fd0dde1bd41ed852b053a09d49ee807f0b6616f214ec5a50c92083c8c38447093d09d62d88733000a4b0457f820880ab08cc7518a9d085a1f0c3af805484130ecc04ec1010139061e26f860082c7283414181630b2644ac42487cb085a2ed44324163916222a445c8163111d05fe2be817f0b2644ac9f6884682ff28340bf8187252e14341cb8a12830f143454c417f92da25dc4a9898302c708d41af413587d226b202ac99316fe2b6a027c4610b4a09d48c380fd1185001628d800509ee13a47808055035a012423784610c0a064c6e28dab0a96013a02ac4e90b6208241de804908c236ac23783511ee618141bd8d7b0c3a015428c82bf049e0c32027c4591e32115c0278d7b0c2a34ac16c8dd4800b001446c407f8ffe1d7c466805390d64df44574049918a36e2019c033009211cc57e40499b4a123464f40339b22365c2408c9c803300c401d81d0800b04d40d680230a3605b414e846f08c23c0400c835103263bbc30284f11b8a36ac6ab8053000a11643a787dd069e05fc69e816b006602446808cab022617cc08693d0800b0014029876880333c0414e8461026a008c28d80490c0a13c46e28dab00320ec40b1404988c205b428d816f030e06346e28dab00320ec46c78c8b061a3aec26f8229162216ac57b401988de)) (q (ReplayFast.packedGroup 6 0x200c2dd8553097e19ac4958545169905a6061857d0c0216f48b680e30dc6200c3a3875d01862804503859b0a720c642d3846102d10ce6004817f03fa2d9c11bc3c3135107f60168a8e83eb00b42be8593175a235c3008a010b522a2c2be85bb10061d74061851682ff2b0c004802d0afa000c2d29321046e36b419c81f503fa0db40bf41f58b4a15f42c9840f03ea1ff43ff8e7d0ebe09a49fc836d0a6a29e219cc5a506721e0446d846109d2103c269852e846f000c99080090afa0d7c27782370c0213a42a48a051ee6103c269435f80064c84004802d0afa16f43fe88031cfa1d741af8601140e164c2078269138e166e06188eb0bd627ba277c33909de1e022bac7ff0ae71d7c2a5c57d151e14d605f89a888b347dc436437181861c6a1afc8d9001300242b6800305ee19e41ae82f713fe14e46d840098ae615f42ca85bb0ffa3a042b6854b120611642be80090df23bbc230835f06e214d2004c57d0b2a16ec3fe8e81158a46cc004936c80b7118402d45738a9615f42ca85bb0ffa3a04206814b01c6080c0b793608adb0c0c00144598b2a11622b4c931195e2c4a2a5c0030606152a2a4c9ed0a9223a22a5cdb9000616c43978dad27f2152c32c940d0ad21c84162456989d2169c37c852f216e0b122a5c2fd000514e633589c882ff15d40bf452589ae137459f426b83fa27cc129c253082209aa28cc9cb23ee251202dce7d1d0216942cd936d21ee15bc02d41698cfe05a228bc11701c64ca2289c57d0b2616ec3ff875f09aa2eb44dd8533126d13564e291f7127d095e127914d0872095a0d4c4df0351082e1fa820a8987137c83444a5801e1492191c14f06450dbe1b792bc86830d043bd4449875617c21b1c53b0c7508f6209823c853f146c14f4281805a2d6a132c49906c508fe20d823e83bb0a04856415d87160772046c4030db901062cc8b6c807b15ec34340038006135c5a18449011a09942be8b31016600f4501804116d502ce200840313a100f634892f3028202cc23085a51cc64b040ae856f007a038c2be8a03189e15145a7444980060f5e26e8b66853b100420189ce811b000c26f84d7053a23640468b428767100420288a8853b000c26e84d7167e000c26e84df053a235407b905302823e8c26a429d8006137426f87b711a9099600184d7123a000c59884df09ba15f4132892910ba0ecc14e892e876711842d2869102824bcc7318fd9136e19242b6429d91d20106202804122ce0a72132c00309be135c132885d123a023623085a501ee050426692bf095e461c04686b1094d099600184dd1251092e1c983d6807b11842d28b8f00be00f4132852e837327a46578af88083313c46480e3094900260b780e30081000e561857d0766130c00485b10372164c1258bad0b761ff44048e810f9612c43998b670a264f449b680e305862a3c0b7800308924afa289c513138d06e61d984010a2e130c00485b10e6628142ca85bb0ffa202474087cb0efa080c9068bbb0a3206e472a45199c5a2c4c52583a315dd0ece2be83b28893146470843b38892103400484c322ca16ec3fe8e81040605bc0a580e30c020ecc5998eed119619fc16186e1117a40346b88519860242da1d9c4c307650106230907b0081145e2be80090986246447485950b76180440487cb096224c442e88fb175a0bec49544c38986145c2ca85190afa16ec3fe8e811206479c2d8851f154914662be84c30a2e16542dd87fd1d0224b48f38519258216542dd87fd1d02479c40487cb0a3212c42898a668a3316c439c8eef161d145e0048a028a270bec00144c38b62147c22481978afa065a224c00913cd065e2ca85bb0ffa3a0448c877d15ed0026004851301ee414c0cb857d0f6e28345528ac7120a0e4c2c985bb10121f2c5da84c302b625aa0cbc5170f6e1464289840101ee14e40ad8f67032e15f448d84488a7315f408a891b152614ae1e689ac8a330bec28c444996a62bbc2a284488a331edc2be8b6b175a2d9a28bc7b70afa144c07b9053126224442c985bb10121f2c48d861907d2242c0ad88e28a272ab4004857d0b6203dc82987b70e662ccc2078eed0cfe34b42678eb9058638420cfc28d033d00268c180088a2347dc87e8a5689ff0f9c95c44c397762a5a258c40126910f5e1f4936487672cbc5d68b32863319ac354420987ce3bf20cbc58b0b520f5c067843c82b716a40cb815b019e03241c791870419056e2d4819702b60ed48c3838f0179067e1f781db06221dda0adc3f702b607ca0bfc0dd19ed05a63ff8e6f100500260048db8820300b418540cda6922a3a05ece8707a61d2c21e40b989621992028c115033e3da2004c02d0b620c2c18c802d06161ae408083b300a21694016830b0d6600247978e63076604040bf8305049e1aec2d892390e660f1c11c91cb136e17846c28d811b124c746b7400987660404016830b0d720024028c0dd019a2f8c6c3400982fe130c2308eb9005a0c2c3598209060a093c35d86b90b62077c79b8733068e49dc99c816911b20ecc08084df1c5237fc7138e2b1ab634146a086a300a202e405e81270012203a0bfc02d061616c418c802d06161acc2678eb9028204041d9817f1ade36046c482c309be2282277c8db22ce21fa269c6e1119512b6311852e894b19fc0a042c588720b12235c52f03264b621b8c0e302de) (ReplayFast.packedGroup 6 0xfa47348b6102660e241a2821f149106760ce857d16be16442a085b90ffe1d7c25f82e11162289443744bf953228944b6419d8afa100425f85910a82067225fcae30f16268a121c0c70486031c26a8177097e15f42a091ed10121f2c2029349113112fe063857d02ee15048f688090f96101426a84bf269215f42a085710dca299a25fc0c702ee15f42a091ed10121f2c202934909aa05dc2be84bf1e7e271a26ac8d90b62031c21384d5000614042a085248a0314042be8b5709ba2eb49068abb05ce28f2280c5930afa1f243f291ed23fa41c226ac2fb11b1090e26f8427048512d618a83a325324d5c7a142438b62090a1dfc501077e12d2063c0c711b212ae00184df16b615046d642a790da1d7c8fb889a832f000c0cb89a882ef000c5ad40c782ee2cd41ae800305d615f4063417789aa12ac2be80030b26146428b854502ee137415385410b6a1ff473e8baf20b6144a153c2a709ba164c2be85b1175e1a0442288470e8e1f9418c85b514de3bc4282417796122c9c82d86e5176e05dc4218ad30e8a484c7538b1c8a8b164c2be854509ba15242a084bf0b6a276497d87fc8a93278c5d58af28a2f14640018f3f0afa145a2a2c9e5097e2c9a28cc4ab06ba000c28c82eb09ba15f45d68545097e27422a2c4dd0afa2eb455d4519800615f45ab84bf140113be2b48a0689ab135408184ef09aa12ac1ae85410b2215f42dc87fd1cfa416c79f8af5175e144e1088a9a89df135400183d7095615f4001859309de2c9c2a4898689df0d7426ac4ab000613542778b350afa231c2a085b90ffe1d7c28982f70a31144e2be805b0a261514175896c8a8b14cc56382df1525144e1758ac089df231c5ac8b2d134614cc17b8a8689ab000c46384ab0afa151425f84d509de279429984dd175a270417089cc89ab15f42a085b90ffe1d7c25f84d509ba144a26ac2f709a91516463857d0a8a13bc59385498a6613745d68a6f05c22aaa2a2c8c705d615f417b8b5709ba47f45d687ff12ca2fd452745138afa12fc17582f70a2514d63648af689570bbc1818b3300060c0c9da84ab0afa2ca48c085b90ffa39f482d8f3f15f114963998dc4895715f400183030956145e59484bf13cd13be4c78987127612fe20886ce895727ac557805b16590f5e1ae8b2c86630d7459440c7818e28120cbcb5b0c4a1ffc3af815fa3ee2a3a0a2c35d1315040e1ae8b32818f2b145ae805b881a1b3a024cb9f0b79002633580488007000c108800880ab218c87e889080930f9c8eb83c1018d0026004892c803f0f9c36b40099406002400f802d0afa000c2ca804909be16ec3fe88091d021f2c3be814500aa040c0af857d0b2a137c2dd88030e8e1d743ff87bb00b501562ca877d0006108c02a819708062eec9c18b3d14a905162ca857d0092137c2dd88030e8e1d743ff87bb0012000c0a2805b0006007c0168009009216542be84df0b761ff4740877d02bf4e2453341458b4e18f4081c57d0b2a137c2dd93890a69012600f88d88013051402480090b3501260af84df10061d1c3ae87ff0f7615f4081805b003e00b402489c6820705144ff804982be051400f802d00921ffc26f88030e8e1d743dd857d16d22a4402dc0c30cd612fc08b86a90956040a024c5b10e5e1ff402d804882bf007c0a2802d0b621cbc33c88d70e06137472d4145803e15f40a28a0310121f2c3fe8e7d1d02007c01680030b2a1df40af833109be236c9b691b3228a43dc45a816f01c619fc370938509be16c439989e10aa64ecc85883890ce50d7e20d8f12866316c40af82438e6636e20a2c2430b2a176c26f8144848715f42dc85bb09be13ba0fdc403022a10ba0afc2ed0005051650785ba803f007c5014141880a281200fc5950ada007c8fe8b66803f007c2ca87fd1d021df4587401f8ada000c00f93890011007e001801f05c220243e580cd8806033200fc56d02820d7c2d887391dde00243fe8b330b621ce400f93c11b89007e0018e8126da05bc73e91450cfe43dc37091b301c63aa412182e70836007c0af8552803f162c00f8b1b03f60d9c1e48692828315b41af800307ae16ac28b8331028a05043af87c30a4a24ec49a893907fe4d22292c9e70497092c4ed414189aa137407c869b0b7a05042a445178afa16542db85170b76149434d85448b6f145c00445ab87ae15b41af80030b564e24198c59b0ffe20243af87cb0a320cc420292ee8b57000c9c4800308360f5c1af85b10ada1cdc00485ab062a1ffc3af87fd0cf237442db83891ab22a4c8fb81fc8b6f16dc2e7c1fd12b516de40487cb0ffe1d7c4bd91f7174a29ca2cdca0f0b3500262ca800923fa2da22d5c2e70aa5166e8fe89fe828b1ffc3af81448a2f16543fe85171d02262c8f3897e8adb0bbc00145538772363c1cdc91707363d5a2a2c0f9028114d63fe8e810efa2c2228bc7fd0ffe3a043af877d23ee299a269d0fd23ee296a1ebc2e1000500262ca857d0b7216ec00485248787169c31e435f85d6000a19cc4391c3109ae26e826b0f4244d2135c57d0fca1efc89c41fd8cd6269a0fad1f71525031e8fb80c7267505fe20787091eb5000e0bf800309be23620bfc56d07ae000a0b4d32116d500262c9871122ce09aa001cac30afa000c004817f11b218040fa802d03fa030c19c8169140616a41b6932901c6045c3ad875d0f76))) (q (q (ReplayFast.packedGroup 6 0x38c46f582551c05008e22c802302691166241848f0922333a0dbcd371a5e06dc647443d99ba2e6423e8cd2877f27f466d43b58076113a0d1c06703450ece17983010cf108368bd813d071d03ce817855f0aba083c10683d101e60e3c5fe81308743022c817437d839e02549b5431b92c6037c75f928e828f0c6c0a3911086db4cf45da433587420c544308653234a1884319432d82fe2102151c0951d2d0a461d681ce84c30a3425891a90545092e3e0855527d105de1f3817681df03bc04a8b77039d03860f08fad084a47440708fc90765090e07a8016847f476435083d3030606242e6902e84631014746416387d2058a10fc11f09e5084e1d685be8413021400b41ff81c607fc0e841f5852244820f4c4611e6106e635080f70e1e067627990392031066e13685890b46476435080f71e7e0f1c21e8433019e0324094918726821acc26741979df6157c2b082610b8d05de89a91a9041105d61c8890e82c74df41cb900682c310041c58311185e08220a6d0b701c61a620a4c38b062208c209ace371c9a122c66e40c78952188c250405b87e22c5a02ac0f70d4213cc267922d233e019c9344041842a4a0200ac055084e005406387b70b62010402d87392449016e02a8015018e15f40018b5b0a8216442dc88090f96029c57583990861010602a8015018e15f4001804116b615042c885b910121f2c16e805b1585031e02a857d02ee15042c885b90ffa3a041ea8a0280b7016c7328b0e80b710045dd920d148e082c5754041832e015400a800300822d6c2c884270b621ce475d8ac30afa2d9c26e8cbd0aa101062be8b5b0b2215042dc87fd10123a043e583d50082029c59e8943083e092a020c57d0b2215042dc87fd1d020f5440487cb14060b74020896b00b625d2020c57d0b2215042dc87ff0ebe43f40208401152d016e2008bba808315f42c885410b7220243e58bbb0ffe1fa43af87fd07d24a4c020842d169e2364575814d24510156255801500b6058c02d8055000600545958541018e052409a40c78afa06e202dc0c700b600540b08541264219e46de835d0e050586001835d11a1016e063805a81f70bac5614055818e005402a816101f6058e3db88be81f703ec0b180c700aa058400a81358b6247a409a40fb8afa058c063805502c2005445f86910b2215042dc87fd0fda03ec4f380f91fd605d426786e108aa14a20b1c0c700aa05840018b2882c30054001805b0b5e4c841b68679124236f43db870280b72364181867902ee0bac181857d02c213746d8866b0a72016c52941618afa280402d8ac280ab031c2be800302c223442c885410b721ffc3af845900a9058600a87b7018e000c0b0857d165616442a085b90ffe1d7c288898c82c3031c2be8003002a4c840b085410b2216e43ff875f09a626a20b0c57d13f62d5c2ca91fd0ffe1d7c26989a0829b053410f8162829b1c2c1fa83350522107c18a81e123e205341a686d30daa0cb490e868d244105360b0814d26ae0e3c60c41638e160fd419a8291083e0c540f091f1044e089490e93572442084c60c4149883e2cf2063c0c7166104d62be80fb93ce016c55640c785ee2362020c1db09ce4c640f48137077d005600180c70486052426f8b5b23b620243e581f5018e05240018b5b09be476c40487cb241a15f4020813503be090c0ce841b02c60c541fb8a0708620e240cd8a49096a08fc94c801501f60a54317837c8767189c1be41c3852a0d7a0cec1c3018e000c0a48b5b09be476c40487cb048606720e1c0c70292000c12181c316b6137c8ed88090f9607d625f8430838704d41fc80c70292000c5ad84df23b620243e5920d0ffe1fa42be824302c6484c52481f516a5058e063824302c60e645764163818e000c0a48b5b09be1d0c8ed4149826a090c063857d0006058c0a48b5d0b2215042dc87fd10123a043e583d5038608444e584ff13bd070e2c885410b7220243e58a0d07460e4c0e143a394d612c455341c38b2215045b081a187ce2a4a0a4c57d0342236c1fc80d316be16442a085b9100220243b687cb09de4bf40f9813302920ed40b782f3038639941ce8a22834314043b0857d16be16442a08b6107ca2bba0cecac709622a4a0b1c003018e090c09a81630afa2d742c885410b721ff44048e810f960f5446d819d05ce10c41ce8a4a833b3cfc4e584b113a5058e2be83f9033a16442a085b90ffa1ffc4048e810fd21f2c1ea81630342484c46781f5241a223a0fac3150746087c1a285032211068617981f501a60fe497e81a103e60dd42b181491e420cd20fad20d1371058e0b182e111b9058e0ce857d0b2215042dc87fd1d020f5440487cb02c622c41d98bba82c707d40b18bba83eb3cfc4eb419d91a2034c0fa84d5033a2b8c1b38b49105a20243e582f30bc9135617085ca83eb3cfc463419d97761f243f291fd05f62d6209ac243018e000c09a84df16b6476c3ff875f252626b209ac2431356090c0638003026a2d742be85910a8216e43ff875f048607d209ac57d033a2d742c88541026a13541f485270a030ffc50682e1117104d62c88541026a16e440487cb080210b425fc393162106760ce84bf16b9135643782e112d912fe2be85910a8216e43fe8e8107aa12fc18a84270b62281c56392ab178512fe2dc88090f96100490689ab0b721ffc3af831507ea) (ReplayFast.packedGroup 6 0xa02148c4e50c01095e74e90c081d31f243f291fc81c32b0c08b805501c203a45988b6715b226a20d3c0f10999045e02a8a028203271c1e6894081d303a408091eb002a2492074c11701d22ca40d39141016e2d5c2f68a84834f484c490840d0b2a2d1c2bd852707ce2a0a08bc9f901d204068f5800281d3000c09e81512282033c0648b1b0e0e0214148830681c304045ad40a5862a0fdc0a8914107be0df2035c0b3085d015602a806b05ae01540358257152a2ab420b920116b60eac05282f101d24b4c2be896901c216447d680e3114a137c2dd88030eba030408b40a585fe069c20b914f1f5a1ca407180a514a5069e0d384a512d1069e20b914f07560fc40f0870b24e23eb40538729256a0f841848969242605448a081a706863e147c1936305150bfe90082f9a64a0382052cabf014a229216bc35d1559095e03584ca823325a48bf8a5081c32ae4380801d158a1b94551406b80d60d74070406b80d622bc17f82d700d6015418d865f0502164417c8ad505e249c47d680e312e615fc57284e51b7204640368257142d0be617f82f901c10c6e0358aed00d60bfc14082d7005a4c94380801d0dca2b3217fc2ff00d622ba17fc06b06360bfc18f8fad01c625cc57284e50ef2296a18fc2ff063616bc212870b05ae01ac02a81e11d263ea495a818315ae48141f980a70cfa0f8418f87050cce0de40a780d70da2373c0158309075e137c194431b85ae01ac070920105fe0c6c16b85b10e5e190217fc2ff05ae0384900806b06372d6c4ba84df0b2245c452d42ff81c20b5c03584df0c160fcc17f83af045628642c1834508720c6a1a2c1cb039a0d5a18dcb9d1ac50bfe1f98a2b05fe1aec1158a190b060b6216bc06b06350386035805515a9024e2ea829a80d701ac21291d90125029e7d685af084a3f2416b8e6b2441024e079806b15fe029c07084251f5a49c495a83ab01d20bc417c83f50b5e16c41bc81c9044a13b41a280930daa4bdc112825b148d024e2d78f8324624884262809281c3015459840a780d603cc21280a70756453c7d6872906120de40e4808f03b1029e03580f300aa029c0708fad01c61072070c5b115fe262c2d7842507ee3a4c07040a7814e01aa20ec8bd14e2029459743758c6e1aaa077ca8f0fde0296272877881271634052406b80aa03cc035835d166603bc9d8841c80d703cc02a83750a02105c8a785b10e5e01ac20b914f07560bfc35d92d30b060de40498091005e222c2d982d88a0b0a7c45a406b882e453c9008b5b0b621cbc2bf806b082e453c1d582ff0d764b4c2c18a4925ea096c017837880d701ac14f8505264a2c22282c417229e0eac17f86bb25a6287c2c18379012600bc12d4501917a2ccc1ba840f0a0200b428286e1177e14d2282c57f09be232a280c37509be164c8b88a7086eb14041ba45038a762662280c417229e16c439786b906f2024c018802b00f1129620b914f0b623a7c8a080e90e5e15749948f8501250dd64c58b3301d205448cf855d1d260dd420ec7010a6a00721bac3f722f21b7c1e88b9106090b0614f8b0e8463137c8b8420d89ca20448bf41a18a8214ec491405580aa2a540d087b703420dd402a841d041a25cc0c4c0f70b5a476435083c70306062458d84a5017a4c7a106c57f08024ec41188ae9041a2b8a118c2c127620fa42c9855915be2b2c1e6823114b20bcc50a441d86ea01540d0841d084e4ec416086a1030606241d0830105f62c6c4a48f6912ee25c4118896e883b06841ba857f07d210041d080b717a50e868ec83d30d42477489083a086eb015418dc0151211015602a81a10636132c0778ab915460a7c3db8ac4863707b400140ef883a0c548be83a503164b341ba80ee80ab06843db8054841b13742c8891482b70f9c99a405580aa068407984270b620b0411f86a10116089417d82f322761cd44028a4681e700544964055834201540ad8e9f2282033c06480f282b706840ad805483db08340aa820d031a022c0e8415ba7620b040ad8a91022a164c2ac8a8d06022a1453482311415056e2be8115080212c43e087c31cfa1d7c29580f70b5a1a840c491d9078e0f4421388310cfe13cc268907f095e2ddc817808b1722049418380b7063600dc04981ed0f2e266202ac1a10a02056c90985030cfe056c79f80548a0700542be84010a0623dc47e88f50a762322281c015080212c43e08e7d106224c2280c505079a005447c41a183422b0a265c015120506860d08aea86173c0c265424d94fa150c53b40e188961ce42ec80e0834323640d0807f1d3e157474983f703ee15f48a084270b6203a49b7830b014e1ccc18283ad0a064d3474e801d049a4c0c589850114d114465a889ab23e62a42105c5730f85068628881a10a260a042138b6b0a2e029c105830c8343144c200800316b61644213921312420684053830a834306845de8b52807b2a3c01e8b4e8a2f2dac4969229014e15043c18b668a27109c2d887110e66484c001868a8a231434282c01511c10e46372905b0fe2474a118c3910461140e88593432551140626f81c089ff15fc2028e7489df15fc1f48bce89ab233c82d88b2834f069c8a044d387e608aa25fc40302c512d61218124895737f421c8dea877f008c1df4459801e002c0d5425982423eb212ac25504b2097c1288e1484b337e412c8de484ab)) (q (ReplayFast.packedGroup 6 0x564062801701f22a3c0768b5b161e0b0c90840ed81e603b40b782c31ccd03e60799205166103b61b3858b075a056427481d50132258200bc3f7075a005c070c0272109031607980450b2a00f406283bb0afa141a062c8090f9607ec02280c50a6e03b41068b34818b1ff474080f3008a0eb42ca803d02b20314204818104050316070898080b703e4089403d842200f45014017875a0fdc18a866303864c5494c8016807b03cc01e80c500b644cc74f40c580b60ba4022405b818a016c062804501db0b941ab40c5807a084407980c5024e03b409f80a5874a029209fc2af16b503b60768211008a2d6c29b82ae824f0314076812701e600f410884bd008a14dc09f83e70afa10442ca81f916122f3c45a41f98f4e130c0fc413f841a2cc2076c0f3007a054418d80ed0361049e079803d02a201b412680ed897a084c02240c581e600f4547820d16624a1416b40bb801221f2025c10f0afe100c2ca934917061f043e18e810ebe399c10289b10096049c06280bb027e03b43ab8762807b00f454742d78b2a16e440487cb270500f610882d712820b6c16b803d04220bbc43f42db85ae00f41088a0111020bac00489e885af26a416b803d05de236216bc595052b14cc5b3420d85d60b94022405b85d60d5a01ec04f021600f410682e500b50836085803d05d20b5c085803d052a05b4172820c85af108c59e810b007a16c417291e8852b013c2ca8230841b269c4d6898d09ca0702100c503133d01b61068a8280b725640878a70808b236401e9213151e013c2ca8231135100f602d803d008a084407985b104020fdc0a8806d05ae0eac20a8e9f0da211249b5843b0abe15747c2829506850b5e0798e73278e04f4048808908c216947fb88c2852b00841ec930505b5080602d804501e62d3c29d854316b608045a14223a6422d2a106c53b14f9080609e808901ba03fa02dc03d00b622f417686790e0636f202dc05b2426013c2ca8a8f22ea26a20c0c16f03a5016e01e804500b62cc4079815107ee16c41d584151d3e1b4421d8f8505b6044e34d84f280db05441fb8315074a4daa02dc05b0b2a05b42ba85b880b700f4022806d0422016c079815113d21b4405b84df0e99016e01e821100b62d6c4a1820d139227a48ba83c3141d016e108857d0b2216e43ff875f13ea250c8f989c8807b016c9098211022600f443f84030b2a4ecc9ee842f0f823a04733820502de038c9b093d88227013c2be8a8f07ce3232067c53b169d00f602d9213019e100c2ca803c819f03cc02d815107ee109c02282110226109c06741138712322c18a936a80b7236408a86d7009f0844501404581e6016c1d283ab0712084402281511d3e07442bc816f1406013c57b88bd013b137c114404f8b2a0b5c046404581e6016c1d58389052a165404e815903a205bc18f88bd009e03cc0ac81d102de16c41ab873301ba32ac0228d0101c6044c100409d852a0c2411180f300b60eac1c4809d278e0d5c2308b330f0e0c3c2b7869525e502762ca81150806060404687c10f8605bc740875f03a2081409980e31cd24d8404e429581e6016c1d5838904220a52184c0f300b60eac2d883091b89033e21887c90fca0d5c0674295928215fc14a431f822a0232111c0f300b60eac5ad83a5071208441ab822314050a564a0887f13ce0f744e342238446098e57b92df1665088e21887c11d024844587406582f2023202dc5b1052a0b6c52380f303b205440aa8e9503ae0a546e28cab1b1e088c02d826300c9016e20d819300b60c7a16dd3690e650abe0d893d70a764b7c581429581e607640aa8e9503ae108c1ab83f1055e1a6c7f593fd1d920b6c1ec82950e0e48c475b925086af16c431c91e8855f03cc18a93150e16070c5bb82af1fd501960328dca838707940e14343a282036c9b781aa8653152c46c431f96b616c40d88e730a0614ec202857f11a639d453e40e1916e03848b88a6886133c0431c87328343068435242d787ce2a3a161ce8327050a9e9bc87fe84ef11ec723422f891a3652032c0651dcd088e11790a700e107f6323864d0bbd057e03b933082970ef4298411b8a22236a072c4c30b2215f42dd40e19616139445b40ad96b603840568303158615f402a8343060600b499080e51286281c2c989c904622202072d32100060eac0a89141016e033c401875d1102137c08d806d03b1033e2be93df03f102b6561811701c202b406782f70059033e00183ab01ca033c1f885b10e5e325417e92bd0295039633c857d030e16c43818b0c815b2b0c2be8117030e165407080030832169c13b80ad01ca0bf49bd82f702972d9c20685950afa13748fe814b0ffe200c3af874702be19e44ac81fd06320b0c6bb40e5805a0a9c3ff91fd11ad02b607080030652450474f856100aa0eac0679277219602b49b786790aba05440ef81ad07e22b0c20c8277258a3b2c184824f0e32007491a856b04464d8c1458099118a36c46908d811ae21c0c072882e839f2d2c2a18b3e819f04f40a891410192033c58d8707010a073a104c08b041108365008881139208344a140e196b6045c5988ac301c20c7c16b835686fb0bcc5234357951e0d161e689a8863f000c09e831f0afa0d0e0c388d8865347ac140431f9d3e450458d80f5088509d6271827486372d442a18b4485ff02ac00b42d785f6) (ReplayFast.packedGroup 6 0x2b602288db007a011443580ad03b6011482d884102fe084445240ada64a22d2053c4e50afe0fa448d40a5808a2a22029c01712e501163db80451e7e2c3a022c0352762131c052805313420cc49d8801715c201145414053814a4ec402983d6814b029405387090816416c42080ad03b6084402a831107da1ea41ae8aad051a29c2056c0a5006a131c0a240a78206029602986e520b6210c3d7821100aa0ccc3fb405387fe005c0298aed01be2a42029c035098e26aa022c40b01bd00d65a78045006a3ea40c1816f1f5a038c938842515fe1c2c0f0801704220154053805316b62b0c7a3814f014a0fcc99086d107c202dc1bb92210cfe14ec2c8857b015a137c2da87fd10061e943a38a8f1e9e0c642038b08815b226c38188d707d609aa052c5b108961b848e9874510020d8a01acb4f00a6011400b85b116d6084402a80a516b648040c6867d0e661b7c0a78111006a3762007c00f029e130408840a5a64a236426f853b0b2615ec2da87fd1cfa416c5874053831201160228053014a480458f40a5814a02b40228053119a2d6c4cc8a7d0b2245d40b882231ce5014e1088045014a233453e89990afe39dc55a4045808a4804598805307d2084402a937d0ebe1f0c5c28ac280a70114900898b014a011490080ad0422015443585b10a3e03bc1058430808b005c029804516b6164429d836322ea1ffc3af937d14b5011605684250b5e0294062820f1d0e2d6c0b780e306c61ff43f691d30dc201148e840c59316014c00b8b5b0b2214ec1b187ff0ebe03149be917514b503165ad836310121f2c3ff875f00a6031402a83e5170a0462062cb5b06c620243e580c50862498407740c596b60d8c40487cb002e25549a483ff24c225ba029c0a511a20d8c3ff875f002e014a056c0c501aa15fc0569201042201541f680ed01ee164c0898a6d155245fc8b8840f0ede138c73e82691629044e2c9857f080a13fc5268b850f82245473e84e304d229d207bc0f7164502b606a80c5015a044c5ad9325022e0a7c5314117a2fe1dbc73e905b1605044e5a48a810b2206c48ba40ad8422015406a81db018a029445188d1015a225a07bca811cee2ada076c0c5014a233206ac999018b029406280ed01aa164c01e937d0ede1d7c73e87ff06c60f3c1088b5b240203dc134840f155903de90093c681ab005c06a875f0ffe0d8c5ad9201166503b6062821100aa04ec0768405170503b602a937d0ebe1f0c1f48b85158903569be88b123e6297a062d325018a0354900898a81ab15ec4d58593040216e43fe8e7d16b6416c4bf40c58b5a3a4c1088055018a15542ab859312ba260c0b0896c818b084402a80ed07ca029421787c30ebe1f0473e80f716b615ec06280d5023503de2bd85910a760312076c401080a25b2062c3e50a4d02963db8f3f01da0844062835d2762076c02a80a516922c0453d8ab302922c62052c1db01ee029459140f781ee03e453183cd153d03e682d8e790c3103b61088055018a267479f897d01da4ec44ca40eda0b621243e5861901d903de5408b0507fe037e1c58364818b15ec1088055018a4df41f6876f0ebe39f43e187ff01be0d8c02a857b0226172c07b842d1d26062c1c483970b1e16e42a180f8822745e41fe818d22f6460c02a8619085a0e8c1c4859322561b8431881d701160e3a07cc2a303ae025c51640f78c322a842588a64818b0d74108857b27623cfc062899e81df0e2c4bf40a584223cfc5548af1014a4baa076c35d1309037e1ae801701be03b438480ef042247649d88f3f07fa29bc555819f15e503be02a91ef15a103b606f93b11659037e0ed85910a76139c5998709007a04ec79f86a102de0e4453081ef0ede1dcc3af855b0fd61ffc25985b4818b00f42c8853b01ee476435083fd02de26ac06f879b0f821ff42da83a1016e0e444ab895f12f213740628301129608540ad40c587d62c244c480c512cd037e73e87ed10620f1433f9076818b0e2c77e40ada64a233c459832d09a90296536817f15e101b622c89631d86037a025c6e512fd01164d480ef11b100f61088054802f00f41908017022d00f601e804523c203ca01ec017007a2b0c5478345166100f6190801701e601140ac80ad0a3601541f883ab007a07640e98095010a0c5c1b4936a807b011419080f3002e02b45619205009626a401e88d8809715f40c38898808b0c8400b805514060c8400b80ad01e603b4067806d008a0c8400b8ac3081a012c056859101e616e4154880902f21f2c4d480a515f212c4533406d8642005c056857d019e0c8400b8ac3015a01142c885b90ff2202445e87cb09622262022c04b0642005c056851b01e60eac0368045040214fc29d815110762cda022c06d064203cc07680171586103402580ad189e0aa4071816f02f201140a8897f0b620fc464a8ba7104a0bf418190b702721cba036c32101e603b400b80ad158601b406240eda50a05b2036c51b00da1dfc9ec40c581e6005c561840d00961fe4154886b02de1122027c4b12352056a025c321002e01545018321002e02b40678a8f0642005c561840d0afe02b407991e505521ffc0b7875f121a04cc02291e510121f2c2588b30808b0eac0e9403d8c22486200bc04f064203cc01e91e1057e005c54784f7035a012c4d44017802e0bac5984017808a0ba402280f3007a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9a065c0091406030e11f80d1074102ee17d8008814b00d4121408d89e2117a03ec9a90012034c1fc81f3028619548948035096901ee07a812480d710041634065880601ea029c3f1066900d606581f4802b06b400a4009951e03542ca803504622364004830316ce035407b8035801200d490289a88093194c254404189be45ba01aca8f169e002401a804900a6010450181690b2a094a020c053001200d45ad80410a7615ec50187f900c9014e00b80d5009201040298aeb16ce1654004857b09ca0a442dd87ff0f3a01ac1d7809905ca075c0b7819304522a92035ca470cd6030c152405396ce005c004805301aa01045ad853b0af61fe4575806b00e30b94561406b80120fcc00b822b09ca2f7c523405381aa165402089a902e22d9a024cb4300820024024857b0a86035413a805300cb0bb4561405380120fcc00b8aeb15862d9c172822b0cb2291c10a86371acd010602088d8809303645a1806b0af6138c02480a500ca014a035c041006a005c43583ef10fe22bc2bd813b00d50106004830316ce02340388041169e005c00483af074e0e2429d807d0176134c33c8a470cd6033a05dc679002e035c50b8ae115862b341b78235067101f6175800880e32d9c5a78009011a0bac00b804100fa19e404b853b00e20bf42698b5b048a02ec5234071801201f404b81d7011a0fcc17580170b621cbc17e8c9509a644ec0388a4680fb00240468041002e073c335867901b22b7403e8389075e134c51b80cf842a12aa03ec041002e00d4004808d039e19ac33c80d9019e01f417580df05fa134c32c824504aa28da06fc4dd0cd60c6c1038823156903662a18b42819f14fc59b40bb8cd632ca046c0d50b2a0a544d4406b8b2a0a9c2dc404180120c0c5b3800905fa035406f85950afa13742da87ff0f3a19ac00482eb07d62b0c0208a4680cb16540b689a9169e45cc9be401f825206aa004cb31151e002406a801f11b1013e0c98e968013002400b80d515d615f41f384030b2a013c035808d174a1f043e48e810fca081403285ba811b02541c481d680d705bc0c9808d07162c3a027c59507ce013c52385950afa0f9c1cb8d230d8e019626b80e326c22d0a027c16f032602341cb838b144100265ad804f0012005c06a801f11b20f9c2c88aeb00ca2c3c06c81531fba0f7c25c8b1a809f2d6c01a8a0307ce15f40678f588013002459840458afa061a004c009009e16540778044801300d4004804f01ba01ac43980c1170d01ae01a804f00120fa42bf8045002e02ec080875f0f8601ac07180f8820302fc3a440f981f22f24080840502060ba443841038c3215fc08187ff0b7616445ad877910f24b0444140f990ee137c3bc40bb806a03e405d41018afe0402081c57f0ebe02fc43f41019cea21fa077c0e30806081474087c116e103660c28146808b00d400b804501b203bc2bf81011382224c52b859501db137c0764101806a011406c80ef13d2165411888bc81df262c06cc035008a005c027857f07d203bc087837104921d7c3e187ff170a03644de89bb09be086c30c85bb0202272a06cc57f021e00d41b882490eea1e7c06e83e9002e39d41e082a113aa33dc19e821510e2026406c4101937e16449c48b5a81f3043c13e89fe81df011444c80ef009e100c8eb40ef806a011443f404f808a00d402780dd01de005c00f8b4112a903be1b88b86809f21ac022cb31001301140048ac3079a2a3a004c0ef008a002400b805112d225642be80171a4625d4027821506022542077c045006a04044e8404585de00260048b2f008a165400480ee81ef165429940ef927a47f2074c19109f9011601a89e7001301145458009008a26941e68abe8013002402280e91516005c572840300f60b9c52140e9934a01160048ad90b2a005c0748955008a47f2074c59501d24e0a004c03513fe00d44e380090149037e00b8aea80cb0e2c032404f809e12ec13040d5806a280a056c41f070d011640487cb0089029601a8940808b0f9419b4035802e00d4022803d014a4814990837901ba035446280ac81ab055c2228091007e037c25440ad808a00f40528211006a48149008b5b002e3eb406a834701de10dc05640ef81ba03146878d170a3a3442052c03d084a16bc385803503c2005c052823901de13ec2c58e931f5a4bfc8ae929f1cd648c407e80371e9208b42b7830b0aed03be01e8425014a08e400b83fb1f5a041c056c42522f2109438581e11f5249c40c180ac81bf076413f84450a2a43d401f40d581ba3464062cedb234d02b62ec870521a900f601e80ad24022d6a056c035007a2d6c274818d09fa005c8bd80fd1d7e460c0e881d30d6e023c1d8403d806a02b490280d5007a084499280c500a900f601e80d5015a00d4902932509be146c38085b10e66037c29a8e5c81bf15f40e0403d81aa02b4022803503ee0f1c90285ad264a00f410788bf02de22d4188838b1069035605680350afa01148ae81f70792289c1f183c702a6481400b8211264a4a9c01b80d503522dec275864481ab16445998a0d0e7d031653880f914cd02b606a80ad09be0312056c0d509be02b206ac0df01aa1644022801701de296c10d889881df15fc00b889d14be03b610c85ba81bf256406ac59101aa15fc5b940d5808a26ac06a88410ebe0ca206ad05b264a25fa062c0451131) (ReplayFast.packedGroup 6 0x7b45a68101853a27fc1f48581020103e601e8005221e03d406f82fb05c20bdc0128ae527620f9414e810313e2265c217858501f1040e17982f705f600f4002910f004a4ec457289a7148a12fc500403d800a0bdc598803d1df615e488780df080626a41f48101885e03e63e087c31d021d7c07b403d807a280a07bc403049207ac05b813303fe049207ac0ef01e7161c00240ef9df6001206fc00505f60bdc06f82ba81db009459840e58ac24122070c7a31df5037e17b800505f6447c04b8121000a171c045808520323fbc01a871920721c1c3d140d9a2aa24b201ec00527620d7434f803c817f1a7c3db80be819f06e477d40bf8b8e0d7439840bd82e61864125815c80370b2c00d40b9994e33f40868d2480cb196400b80648163107c22586f70de21c8c1ed8738815700ec229406f81a221d2001c6590006372a004c73500de0022041c49d1e0900061aa86c10a461bac00088330f32020a053c5a10b92170a04ec0e7081a02fc9358f4e8007000c220407f80061f1203ec0030a9901960018a2e80b332fc0eb405582961a3c925404b815604749c640438e4e3bba01ec5a3037200f2008c011095e010a01ec5c50f6e1cc2016c0590f810096002802d004a1edc2d089a915d600f45018065008b0b9c523403d8db62b0c5a79391096100b601289a9005a0bbc15d402d879a2b0a012c005004a030c5474025804a2bac4d48a8f16d6280c2d084030db62d3c0b1837c804b2d6c0128aeb151e165c1f2855905c22b0a012ca8f05f62d9a011c719017226da00bc3bf004608bc09a84871c79005689e80048013000c520400596ca000e0018211002a005c00182e30012005400b80f300060b7c002807d005a164401e802513ba27a42058106804b005400b80f300060b7c03e803d004a0024016807f25be2c2413180a7116d00f60018015002e0a3c16f83f500fe16c439a8c0b181a0d7a012c025002a012c00b4025800a250c0048015002e03cc00182df000a16c4016807f25be1cd494389808013002400a80f300fa005c00182df00fe2374503810f1669005657580cf004a005410d88d8804b00144d4401580fe2daa004c117000b005449680f5000a00f4022800300120094016857d00aa137c20288cb0dca277202ac09d00060024012828f07f227540ef8054813b01140018009004a15f400182e308b602c202ac151074a4214013835e80970b8c001404580060024012810113d100f6002800300120094081400581ea15f4004800305c600b401e92df161e011401e810b0096130c001802d0b2200142dd86e10ffa3a049b6816f17822baa025c03d008a1044016859101ca2d9a022c00300120b7c598403d80060024171802d007a01140bc809c808b01fc589403d807a000c00483f903be01fc0228aef02a21ef41d280e0808b01fc201802d0b2203945b4403d800601fc0808b34805b002403e828080070054016804500fe0154025835d0502000c01e890080ab00b428d8903005a0364022404b817a00b4022807f0096042c140803d00aa241a025c0cf009502f600a80bc81b301fc17c405580fe00f447888df09fe23fa025c02d01f2213a020c799047500b600a802d01b202f4020804500aa086c470402d805a0024022920101b202f40208055264a042c140807f0e02007410d804a81b300b4022835d10b600b4022835d008200249928505050100b607a80bd0082011402a802d04820422016c10b008a00b402a40bd808a02f44964041802a03bc0228055019e15f406c80090502164402080df09be046206fc0cf01ed0106022805501de010406cc57d00fe033c00188e510be037c076404180fe033c00482810b2215f402280550b5a236c02084171d0e038c022805500fe26b426f80c101b1010603f80cf131e17cc2bf80410ce903be08980ef0221046620087168227033c0018b5b0b2215f4022805502260f9405e840100fe068429341138b5a01fc08984172652083c07e8931205e1954004411780fe26aa089c07f1669044603f892e82130f945c2410380fe281207bc07f11b503961f28bce80ff039403f8103002e03dc171805481ef040c0728639008b2b0c07a8045140503d607a80f281cb039407b810881cb033c00a80e4820701fc57540e580fe0154501807f02062b0c088828101ca2b0c08882810ffa3a0490c88d88223165400b800911e62e044284107928622042778a0081df3b1400440bd817a0022016c00316b616442be898b01da22f2001c003005a002203fc01501de24b403e802d16b6040c08388d900fe0b74561407f87ca2e143e487e506c62d3c762807e820f040c1f2807d005a2d6c2c888d9140615f436c8ac308062f3c1718b6682072cc407bc01501de0b7c07b410185be002207cc281001103de00a80f3158603dc99080ef00aa49c417892b501f203d42728db9148e2c3c21c838c81f32c24521838d046a2b2207bc92d158615f499080f501ee011450040f78522280a07ac07d11b103be004892c817b03bc0a18323017a004414b40ef8caa4a7c1e883f903e618fc21940bd8b5a053c0a183231e8e02f206fc5910b26249a007d17b0dbe063400740d99ce219d206ac1852095033e00a807d125901667408e7d00b246cc0a6914481971c7423293e681771d94557840715f501f600482f71662032c03e8ad90176)) (q (ReplayFast.packedGroup 6 0x36ec6cb81011b5d04c601880aa804b2cc400a8005039607341c481511df6157c2e381310e4e00943d186e10286082407881528287052c4364025800a054400a81cb11b2050c012410f821e044c09c8d90821f368c0878d9482a3005400281cb02ae100c1c48efb0f46171c370872702b2038c87f815082b3054c2e34157800a0e245ad85990b8e1b1c07181538d663fba0a6c015012e2cc446c8389029a26a20a8d2971359053e6dd85211aa505362019296829722f41b688da829309bc77d41478b3e069a0a2d03901e23fba0a1c085012e3bec03493fb041203c40ce4131a7f6412c1d8408b839a072c0028143039a072c002808b0b46083c21083d3078e00bc01580fd060a40542e3408b8b46083c1e8904701160e3c03481308287168c10783d11df64ee4985407d88de01f2040c46f010104fe2458b42827712345a1413989122d0a09ac4db1685049e2438b42823b12145a1411b89222d0a08cc4811685045e23f8b42822711f45a1411188ea2d0a087c473168504362388b42821312545a14107891e2d0a000c251000104160d6839a8207109c01240bb941a02ea041c5f9010502fe05f80048203120c5a140fd860e000c18640e18a8e2d0a03ac0751685037e29c8a0081a7171c00240d183b206fc496404983a20122056c0ad002f005c2548b428027004c5944027804e2d0a067c4d91685004e29e8b1e8013002400981751231002600488ee80df129c0378b42806700cc5a140cb887e2d0a061c18903350126024892c8157113c6af844c814b1cb4002407b86062d9a037c06f014a01ec0558cd481632da45aa8b08811b175c5ec40599962291202ac33f0a1e00ec64c40018c360002007c18d000a440457f80d100aa003c9a680e080ab001457f92010575003e06180d300b2001406791ef031a44048bd917907a60f1c0078aff011a4ec490085a901c2015423486ff0d7e02c2061c0d300b245e41e8917b031a07448a980ca81633bec2bc91010266072406181d701be2ac475180b11325037e14280168187012c0e682790b8e405406f80fd16860a1c06140fd8466136c46c40df849e358c0628d111a1234542f78d0481a709cc0024059800a0344007917b15fe44049d8818d240216a407082bb00aa111c75b80d303920ec402c40d3a2f20f1c1e89101031a48040e892a317420d341d840d18b521b6a067d2011661032e0478f46811b2bfc0c68019031a45ec07e8f4709e202340ca8469230618c47e98631144e111c22840c38186387470f848f1c41030e0618e25090a38ba061c4890906389a058c771170902b632980c70cb102ae052847919c50296037807b091e11dc66b407b8926124413b406f887a2e6424a847f1c8901a62af90a280cb20845c9403f8bfe02aa004c009145100f6090901906c213ca009c39d072a2bda004c39d0726287a001c2f71662000c09080051fde19fc887803d05f60bcc1708013125a167c36d8009007e10c43e1875f26362d3a01fc3e9073a02cc9978a38801300241ce8950801310c43e087c71d0239f43a3894312a225ac4d383d5229226844d681970012264a009c003000a0bec17b82590575002626c8374800700f4496803f007a0bec17982e100d2000c00480050b3e3bec36d84a3002600d432c8017146a4bd419d8428806b42dc7e28f2e8013034c001803500d201ec9344003809206fc0348003007e04141fa803d05f60bcc17b806f00121b543698659076e40042148373272a0aec032400987ea00fc01e82fb05e60bdc03786d50a1219641db90011df602c4004406f869a0c541db4003809206fc0018068804f196400b400387ea00f417982f70006009c15982ab044a0cbc09280a503c60b3c1f04003807e0bec179806f0b8e000a037c3f5007e00f417d82f305ee00a41db8739062a0dac77d834d0946159478682b700f101a601e82f305ee0014887859f0db601a201fc03d05e60bdc01f8005221e167c36d892d00d3059c1dc81be809306dc02481af037a3542024cca30366324201fc005007a0bec17982f70b3e3bec2e382bb125a065c3db806108ca01bc09284c9007e06947a0841f247a06fa01fcefb0b8e0bec17b859f057601bc17986db00c2118c02482e1216e119401e892d0aca157c1fa8069037e0edc18a8de9015a0d3414982211f2200fa034cefb0b8e0bec17b859f057601bc17986db00c2118c024846507ea00d401e80c300d20af401d906b095101be068806e81870bcc17d859f0db63bec030846300920b8485b82f705761edc0cb803d125a443c15680c3024901860308f2e81870f4c099846309921c940618389166202cc21887c30ebe032c41b89a881972b9c4cd40c385623b3c92c40698aca158c1fa806927ce0edc38e8f2f08c6033a037c5650ac60fd401a82ad023e087c0659018807b001477d80c3020604041fa803d01ea037c17d82f3006a041c08484a1018e01bc23280491dc649345bb834c821317e43e9906d1e5d041e25484a721ae11945bb81d903a20e9422c924d109a0d32081c2f705f600f400280f9221e03b2080c005007a0bec17b80f9832e0aea067c049057a3c3444f4049a1ae089c024403d85f60bdc01e8b2f007a03d417d8b4b000a03e4067810305c2037c01e82fb0201040e01e82fb000a443c4d240f981f200f4002910f01ea037c17d82e1134a) (ReplayFast.packedGroup 6 0xb603d83011452000403d8301035a00241778005071200640358003136a28245088a3b008600b4524401980d6280c03d8b3100020f5474087c100060332000c92d000200cc01e804f002a00140288121002e029c03481931ee2075c00c81710899014600285c700f601440a980fc80a30bbc058404f800a013c2e3403d80660004496803d010a048c0908005000601a4072805104122ddc06a4051874a0c5405a81bb07a60f2c9b581c7070100f64968001074a001406c803303ae034474a816f031e00f47e2805121123fba028c0050b8e0554099800300de19dc35d810d01d60ae4028403d874a00140eb818f01a22ddc0728147074a00140eb80d102aa064c74a803d00a2435c2299079113e3b7c05891190119014600285c70952013e35d80b0807b3e040028003007a11b42cf80bb0c5a03c48398382807b018c0ab4033800200f400280d9064224b404a83a9060201ec085808722620a8c74a8b77026605540b7803305760ecc0868711009e014425480f104e219341bf806480a324b41d4824f06a2114c83c849702b217841bd8dcf00a202046638ce719d60e7c30786c10dce1ec2028c7510ea61ed4409839f1c62183c961404f894206640374033800a0254027808722622ddc0a283a91d2a0c0400180510e7a00cc8d080ea80a344c415181330602046a01ec92d000202540278179000a00f42d0892d04ce040a01ec0050602024a005c9a906ca2a3a000c005227a002c000800501ca171c03d80f90d664bca000c005001616740008389125a01ac03d80031ee2017c0458679057602c404a8285075a00f400b80510e7a43640e8812502de3f9c07184c90e4a0ff45018b3124ca10aa045c0050b8e000c045405f800a171c001805f01170c04177808b0d764af400b909d08ad017e0028efb0af20e24035807b000605e406f85cf022a10c43e087c31d021d7c07b8095026100f601e805f02260464672405f99b20424724400d8b3a3acc010876680170004496800d001500f66738e5f022e392a005c00500160254142801700de41bc193400b80f601ac00280250b8e002c07a844d002e1aec013400d80020014496807b012e171c01e800d002e1aec02f400d801a001404b8003213a17e40378eb301624464050405f82a203f2006c07b00d6001404b85c700161ecc0638fb5002d002e006800b08b207445bb83b0807b24b400083ad014d007e3d9800480030004496803d012a017c03581d701a2019c00f40a780f603b202fc001125a00f404a800500d6075c06881290356017c76e4001800a171c002906f125a00f403d83010e62000c33c82e7012a049c00281d70322034428d80a702b61cf40758eb9000202a46728cd10272339a054c0a91c7e042472040a9827604fc72f40019b9e0c0413d82570002393c0548cde82b700f4180800500f603e20acd0d7092e0a2a053c0d11e6614b4075821d0942193401d80a681d71cf40754127800a44f4068813303ae046e0b7810d80d6000c0bc80df0b9e0454201842f0f821f0c740875f0a9e080a075c0eb19b233940868cd081d703ac71f81171c6903ae09f81111c9102a609f8e38800302a40758cc1196a000467540eb824e046c71f40a9998e049c711406d8e7a005a01ec92d015201b401e8121017f0564002403d812e01ec002803d223d02ee092815b138501b60548005125a01ac0eb80d1025206ac033806d0b8e1aec037406d925a02a403680050b1201ec88f406d83ae01ac06881290356017c001806d024902c603d80b0815301ec05480b181fa054400240a9800a171c7b886b30d7602a4068801703d21cf2054c00501ca16748dc406b80f601ac8c180b1060202a449681ed22f60ec40908eac8153000c03d80a9000a02c4035821123060c047b887b7017606b400480eb02f102c60ae892d015202fc035918300f608443db80bb000602c4597415da76201aa058ca8b06ca0e4c584406b9e7e01ac05840a18e02007421480a081d720dc1b28a7c816302fc3db80b10655030e00286bb0b8d02a63db80bf01522694002817f04d902a600280c3135102860ae8a3a80d700142e386b314b9001e1f3828d0d021c2420091f50f821f0c73e87a506b21e743899125014201ac30d8557009a08ec3d487910f261b0c3ac80eb000e02a418981770542085c33485d082ff01ec398417980f62cc20b6cca502da328a0a5c14b1b3d05d613886328297371409f8caa8287052c0a141738b1200120b8cf7306e618120b6c139193905a664f810d1939059e6848d13027234420b1d0511e1d05861d6802482bb287c3728a48823f0b045b540fb81320092049c2bb00f7024c0f3807b01f6032600180c881270bf452389a906060574002872b087210d421b82fd05d6077c65d85890126047c0918795216e167c123415d80f603ec00280030b3e17142c480c9846e2a3a049c0c9000a43e40ef82fd05d6000c269909901260d020adc629099211b40abc9630249054677d805b057500b601684b0804b00940a7c0050872171a045c0a5004b022c0128a02829b11741414025829a0094002859f0db605ea012c14f004a053432c414f826205340e5810f070a00745ad814b029d043e0878da51b7604346cb4131839a00140a68131004a19640a181cd000a0534098814b8296047409c8dac829736540838d928287))) (q (q (ReplayFast.packedGroup 6 0x104c05685dd05e2018c0778565086e0b9427a850b007900463118005002219e4178906a8023002c008801b96b6024c00e4011801a034c21b814f03ae019c07785790aca158c031806b03b204a400080a9092e001499280470cfa07c40b5831d0072004481882bd00360b9403881fd1266493c013867f0049006e00281ad009e32cc011401180363b92006c623000a0132005c00d000a00fc002800d008a0ebc008800b012d0116006800500220112027c79500b1009e05c88d8804b1c0c2e780df01ae027407387f314fe349c27c8d1e801b03d40298025001a009c0bd4025829e0764012805300d900960eb8191009e019407984e9004a0972029c0272725013e2b180ee808f05d4029400b8c3e013477f85f92539001600280a51661001600a89a9005a002c0028a028067100c0a04005810a0014992870100660076027801c806700145ad4029818a059c014810702023432007cf810002005c0b38ba105b2222c060894e800b0014019807b02f6353c007844d1da602fc000893305a20ba422b4033800a030c00b800d8066043a002c00d000a01160ec846100de128401d8054800b01a406980850122001422a81950326011c010403388aa0012006c0b501f6064c9c980a50c9e00341d8402f82da00bc09d81091b2900be0b68dbb027e365a014cd0b023a346a003c0c30cb200a414380068053030c2e98659050a0a1c1da81d8804f02940088091000a11540328069013614c40c9802180ca016c034849f00f2111c29740118132001422a806500d2026c2358530800b00840028099011e02ac2269079038e0042012c1e5204900860028099050e050a002c005004200a431a8032800b00840028d9700d20194012802f03ba01142974025804a126c013402580ca01a401080250a5e14c470d8def1d92381c1288a46800b008400280290066126c6d084b71b4d011e3578096808b4e042fd800d014a3f6a014c0210286009e06986bb007d008603d80310042181c00f40218002009c6b080210002009c0128d7e8043020c00080271b4a011c04180650002009c01880250a3606b42f4825f005249ec8e081d300fa01a43f180211026011430992c2805300040138028808f000401380471a8600a60e38028808f000401380831c8e097c018802502663be493d8ed1101e00147218e490d4e0c92022ce091a7e377c77c87f500f9009e018805d0932027a011cca71b3235dc6de8dcd008e1bb2006c02308c20032011c00d0c46030c026400d810e01ec032806901a614bc00685f91a9e084c35d8fda801b0194034852f01a6021c022800d26c6111c001816100be1284013400d80ca01a429780d3027a0014045805f0046003404484a0811701ec03280690a5e1a0c3108087008a1bfc05386cb0116195c250802506960d241fa90ec81170eb417a81b4810f01940aa80690a62071c02a84a1000d01562fc801e808b064c014c06903290046043808b09d2019407486051d7e00a40088054807f0034026856f069d0036032804d008212b2002c0d3008a02f403d8005007e0032022c07b000a00fc0198142800b01142fe8005016e02ec03d80c71a96219a063d1c5016d011605b807b008a01ec0a68b4e800b02dc0698005017b1ad414c906b01320132002c07b0cfa02dc05d91c1008a01a40a1809101320014886825b029a28da05dc07b008a009407d8289028502de03d80b71dae4e4c05b807b0bfe3b5c0ec80d300d2019424b86b5109614ba05bc0d3002e003635a85f505324a743284005801a001205ac149000902ce0b1800481633cc400240ab8156001202ac055000901a603480048153039400240a785760012050c5e70009026e1a98004812f07a40024095923e0012049c5e30009022e2878004810f32640024085a2320012040cfef000901fe76e800480f73dc400240798b920012035c6db000901962ce800480c7167c002405f8e4e001202dc5c3000901462e08004809f2dac3728b0e806700cc002404d8cb2000c3284007800e328c6d181111b2901162ff84668087033c09a88d480831964001883c807b0a6c7e4903c80670ad49cf81e8805b000446c4009a0660012001c2870bf2000c326814a800719342fc800300121e146c940098bee17e42b38008803303845a7400b880605f2004c64b0e72002432582f100fd002600185f90bea193471c828719be04fc727400782d204fc08b8d908007192c32680030c9a033a001c13511aa000600c80050b3a001c13382ef00d601ec0018001166202cc0054007800a3bec069807b0e62016c0034001801200041ce8178800f03f41278179000e291c1808b66800f001c0018a8e800f001c000806b000a291c5878a0305ce2b0c05e8aeb0192402405b85ec803300645ad400780322d6c0228351000e1be404d867f00062a3c0038ac3001210c43e087a50e2201ac0598019051a0b1c164804d003a1ba430d80411065001e004806b0006042c01689d1138e001c502402d96d610c43e08e7d22922b0a004c019000206b4035807b00060e240bc802d05ce002408289b5141228ec20d831527061f046ac8a490df2026c1698ede805b00040bc839915d605e4016801916b6001403d80f9000a3dc41c488bb000600cc01e867900f100ce55f8033156900f61c488bb16ce02dc00185ed14fa00ce06780cb1b25) (ReplayFast.packedGroup 4 0x5cc499922b02ca004200ec0c30036018c00b801d00d6113200ec0011266020200dc001000a4ba405f401183460122007c00101b600dc057400d806e0bfa005c92d24522d3c0e289a8800f1384060876b1735000e0028003005a13845b340038016000c0008015000e00ac06e804b01660b7c1789043216e0072003c00b0006001c040807f0c860174821903901320072003c0ef0aca158c031806b01a610dc21a800b000600540a7800705ca03fc16a82cd01620f841329043001a003a003c00300ae03bc0058001002a018c03580110036026401a80050136001c00ec0d3058a291a00dd2e502f60a1c17880288023034c21a809b0016000c0008015029e00147c38211253e012c04780910062001c021800f021d0036044812b025a074a003d0430f5602c2001c00b002a000c00380ef01a6158c2b280f3002e01bc21c846503b2075c094803b06f205ac0d5812f0479001e031800b0006001c0068051087207640eb835b0ba60ed4017400d8016000c0798327005d001e037800380d20044000800d264a001c00d800305ca03bc03f84a1126601e200dc00d000e001403080ee8023003400580110035001e0028007009900460058005013601040468bc70942076401d801e801b002c0028623001a125c069801501360044380808d0dfa)) (q (ReplayFast.packedGroup 3 0x446c8b31000a24b4042801500260d44005800d08c2003a005c01300f601d465e839307fe0d44002801701c2002a00bd2971331004e1a88b5b010a047a007c0770041001e0398006801b193c004c0010186002434a8063000a004c00f8f6526de036c00b800d001e1342009c00905c600540008005125a006c03180090186029400e8095018a01ac67c801908c22d6c009853d006626648eb8a7c803f0b8c004401d8002002434a800500de133c0af80a2803708440044011935204dc5a74009814a00b40048ac30a1a2cc2004c011001226a2008c0110d66034a008c001000a006c031801d012e03bc03580b10102) (ReplayFast.packedGroup 2 0x200b400280ef02e6000c06e80c516f9000e0778009000a05cc07982f1000624b401689a90022001c523400981de2cc400484030802280c1088ac2801300b40b9817d135100165b380a51662001407781731351001600280a100120bd45b5840523ae2a3a002cb0f014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27944 : (runProg 6 (evenMask 217) (s27944,get4 s27944 0) p27944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h80 h88 h102 h103 h104 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s27944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z5308 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z7582,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,(R (R Z4782 u62 62) u126 126),Z166,Z166⟩,⟨Z1031,Z5493,Z1031,Z1031⟩,⟨Z1828,Z6676,Z1828,Z1828⟩,Z2796⟩,⟨⟨Z343,Z4973,Z343,Z343⟩,⟨(R u88 Z1246 88),Z5687,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2158,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2158,Z2158⟩,(R Z3048 u124 124)⟩,⟨⟨Z537,(R (R Z5136 u62 62) u126 126),Z537,Z537⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R (R Z5361 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1593 93),Z6396,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z7691,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z4816,Z191,Z191⟩,⟨(R Z1116 u24 24),Z5526,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2841⟩,⟨⟨(R u88 Z385 88),(R (R Z5039 u60 60) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5736 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2199,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2199,Z2199⟩,Z3260⟩,⟨⟨Z559,(R (R Z5181 u62 62) u126 126),Z559,Z559⟩,⟨Z1440,Z6062,Z1440,Z1440⟩,⟨(R u109 Z2411 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3533⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z970,(R (R Z5409 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1736 u33 33),(R Z6508 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2653 u60 60),Z7754,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u38 Z262 38),Z4858,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1160,Z5583,Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z6813,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z485,(R (R Z5070 u60 60) u124 124),Z485,Z485⟩,⟨Z1350,(R (R Z5784 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2249,(R Z7240 u104 104),Z2249,Z2249⟩,Z3326⟩,⟨⟨Z585,Z5211,Z585,Z585⟩,⟨(R u29 Z1474 29),(R Z6208 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5443,Z1005,Z1005⟩,⟨(R u103 Z1796 103),Z6584,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2719 113),(R Z7820 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4918 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1230 88),(R (R Z5640 u60 60) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u38 Z2046 38),(R (R Z6862 u64 64) u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2999⟩,⟨⟨Z505,Z5104,Z505,Z505⟩,⟨Z1383,(R (R Z5863 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5258,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z7494 u108 108),Z2522,Z2522⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3764,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z768,(R (R Z5324 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1565 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,Z7599,Z2574,Z2574⟩⟩,⟨⟨Z176,Z4789,Z176,Z176⟩,⟨Z1035,(R (R Z5501 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1832,(R Z6712 u64 64),Z1832,Z1832⟩,(R Z2813 u39 39)⟩,⟨⟨Z347,(R (R Z4988 u60 60) u124 124),Z347,Z347⟩,⟨(R u88 Z1250 88),(R (R Z5702 u60 60) u124 124),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2179,(R Z6993 u104 104),Z2179,Z2179⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z543,Z5144,Z543,Z543⟩,⟨Z1413,Z6006,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,(R (R Z5370 u60 60) u124 124),Z929,Z929⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6420 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2613 113),(R Z7707 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1121 u24 24),Z5535,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6791 u16 16) u80 80),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5051 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5740 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2214,(R (R Z7080 u16 16) u80 80),Z2214,Z2214⟩,Z3299⟩,⟨⟨Z563,(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),Z563,Z563⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R u109 Z2421 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z985 u81 81),(R (R Z5416 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z6524,Z1758,Z1758⟩,⟨Z2666,(R Z7777 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z275,(R (R Z4866 u62 62) u126 126),Z275,Z275⟩,⟨(R Z1172 u24 24),Z5588,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R Z6838 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z491,Z5075,Z491,Z491⟩,⟨Z1356,Z5842,Z1356,Z1356⟩,⟨Z2260,(R Z7272 u108 108),Z2260,Z2260⟩,Z3337⟩,⟨⟨Z594,(R (R Z5220 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1485 93),Z6228,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7477 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R (R Z5452 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u103 Z1808 103),(R (R Z6604 u104 104) u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2738⟩,⟨⟨Z314,(R (R Z4934 u60 60) u124 124),Z314,Z314⟩,⟨(R u88 Z1234 88),Z5649,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2110 109),(R Z6873 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3022 u60 60)⟩,⟨⟨Z509,(R (R Z5112 u60 60) u124 124),Z509,Z509⟩,⟨Z1391,(R (R Z5870 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2319 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3427⟩,⟨⟨(R Z693 u16 16),(R (R Z5266 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z7516,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R Z5337 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),Z6352,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),(R (R Z7611 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z4800,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R (R Z6764 u16 16) u80 80),Z1836,Z1836⟩,(R u103 Z2821 103)⟩,⟨⟨Z360,(R (R Z5000 u62 62) u126 126),Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R (R Z7009 u104 104) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3211⟩,⟨⟨Z547,(R (R Z5154 u60 60) u124 124),Z547,Z547⟩,⟨Z1418,Z6020,Z1418,Z1418⟩,⟨(R u45 Z2383 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),Z5378,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6432,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),Z7718,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4837,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1132 88),(R (R Z5549 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1917 109),(R Z6799 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u88 Z2873 88)⟩,⟨⟨Z455,(R (R Z5056 u62 62) u126 126),Z455,Z455⟩,⟨Z1337,(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),Z1337,Z1337⟩,⟨(R Z2237 u108 108),(R (R Z7191 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z568,Z5194,Z568,Z568⟩,⟨(R Z1461 u124 124),Z6136,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2435,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2435,Z2435⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z991,(R (R Z5428 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1762 u97 97),(R Z6540 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2675 u124 124),(R (R Z7799 u104 104) u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,(R (R Z4891 u60 60) u124 124),Z285,Z285⟩,⟨(R u88 Z1180 88),Z5602,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6843,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z497,(R (R Z5086 u62 62) u126 126),Z497,Z497⟩,⟨Z1360,(R (R Z5851 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3355⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5232 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z6256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3637⟩⟩,⟨⟨⟨Z148,Z4768,Z148,Z148⟩,⟨(R u88 Z1022 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1820,(R Z6636 u108 108),Z1820,Z1820⟩,Z2773⟩,⟨⟨(R u103 Z330 103),Z4952,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1238 88),Z5656,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2122 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3038⟩,⟨⟨Z515,Z5121,Z515,Z515⟩,⟨Z1395,Z5964,Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452⟩,⟨⟨Z715,Z5294,Z715,Z715⟩,⟨(R u93 Z1527 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R Z7524 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R Z906 u17 17),(R (R Z5350 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1583 93),Z6368,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),(R Z7626 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z187,(R (R Z4810 u60 60) u124 124),Z187,Z187⟩,⟨(R u93 Z1088 93),Z5520,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R (R Z6780 u16 16) u80 80),Z1848,Z1848⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5009 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5732,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),(R (R Z7015 u64 64) u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3242⟩,⟨⟨Z554,(R (R Z5175 u60 60) u124 124),Z554,Z554⟩,⟨Z1425,(R (R Z6042 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u17 17),(R (R Z5401 u62 62) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u88 Z1650 88),(R Z6448 u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2649 u60 60),(R Z7743 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u38 Z251 38),Z4848,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 Z1137 88),(R (R Z5574 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u38 Z1937 38),Z6807,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u88 Z2881 88)⟩,⟨⟨Z475,Z5061,Z475,Z475⟩,⟨Z1346,(R (R Z5776 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2241,(R (R Z7199 u16 16) u80 80),Z2241,Z2241⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z575,Z5207,Z575,Z575⟩,⟨(R Z1465 u124 124),Z6184,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4745,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,Z5439,Z998,Z998⟩,⟨(R (R Z1787 u33 33) u39 39),Z6564,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2679 u124 124),(R Z7809 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,(R (R Z5614 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u38 Z2042 38),Z6851,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z501,(R (R Z5099 u60 60) u124 124),Z501,Z501⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨(R u45 Z2306 45),Z7323,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3385⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5247,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z6276,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩⟩,⟨⟨⟨Z162,Z4772,Z162,Z162⟩,⟨(R u88 Z1027 88),(R (R Z5471 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1824,Z6660,Z1824,Z1824⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R u103 Z336 103),(R (R Z4963 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1242 88),(R (R Z5661 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2150,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2150,Z2150⟩,Z3044⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨Z1403,Z5976,Z1403,Z1403⟩,⟨Z2329,(R (R Z7421 u16 16) u80 80),Z2329,Z2329⟩,Z3460⟩,⟨⟨(R Z721 u80 80),(R (R Z5300 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2551 113),Z7552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z7583,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z167,Z4783,Z167,Z167⟩,⟨(R u88 Z1032 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1829,Z6680,Z1829,Z1829⟩,Z2802⟩,⟨⟨(R u103 Z344 103),(R (R Z4976 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1247 88),(R (R Z5690 u60 60) u124 124),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2159,(R Z6963 u104 104),Z2159,Z2159⟩,(R Z3049 u124 124)⟩,⟨⟨Z539,Z5137,Z539,Z539⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨(R u45 Z2336 45),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5362,Z924,Z924⟩,⟨(R u93 Z1594 93),Z6408,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),Z7692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,Z4819,Z192,Z192⟩,⟨(R Z1117 u24 24),(R (R Z5529 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1867 u104 104),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2843⟩,⟨⟨(R u88 Z391 88),Z5041,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,Z5737,Z1316,Z1316⟩,⟨Z2209,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2209,Z2209⟩,Z3261⟩,⟨⟨Z560,Z5182,Z560,Z560⟩,⟨Z1441,Z6068,Z1441,Z1441⟩,⟨(R u109 Z2412 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5412 u60 60) u124 124),Z979,Z979⟩,⟨Z1752,Z6512,Z1752,Z1752⟩,⟨(R Z2654 u60 60),(R (R Z7769 u104 104) u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u38 Z263 38),Z4861,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1167,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2016 103),(R Z6817 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u49 Z2908 49)⟩,⟨⟨Z486,(R (R Z5071 u62 62) u126 126),Z486,Z486⟩,⟨Z1353,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z1353,Z1353⟩,⟨Z2253,(R Z7258 u108 108),Z2253,Z2253⟩,Z3328⟩,⟨⟨(R Z588 u16 16),Z5212,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z6216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z5447,Z1009,Z1009⟩,⟨(R u103 Z1797 103),Z6588,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z300,(R (R Z4919 u62 62) u126 126),Z300,Z300⟩,⟨(R u88 Z1231 88),Z5642,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2048,(R Z6863 u108 108),Z2048,Z2048⟩,Z3011⟩,⟨⟨Z506,Z5105,Z506,Z506⟩,⟨Z1388,(R (R Z5864 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5262,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R Z6298 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z7495,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),(R (R Z5325 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R (R Z7605 u104 104) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z178,(R (R Z4796 u60 60) u124 124),Z178,Z178⟩,⟨Z1039,(R (R Z5503 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1833,(R (R Z6716 u16 16) u80 80),Z1833,Z1833⟩,(R u103 Z2816 103)⟩,⟨⟨Z353,(R (R Z4989 u62 62) u126 126),Z353,Z353⟩,⟨(R u88 Z1251 88),(R (R Z5703 u62 62) u126 126),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2180,(R Z6994 u108 108),Z2180,Z2180⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z544,(R (R Z5145 u60 60) u124 124),Z544,Z544⟩,⟨Z1414,Z6008,Z1414,Z1414⟩,⟨(R u109 Z2362 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),(R (R Z5371 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6424 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7708 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1122 88),Z5536,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1871,Z1871⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5052 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1325,(R (R Z5741 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2229,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2229,Z2229⟩,Z3300⟩,⟨⟨Z564,(R (R Z5191 u60 60) u124 124),Z564,Z564⟩,⟨Z1451,Z6092,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u81 81),(R (R Z5417 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6528,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2667,Z7782,Z2667,Z2667⟩⟩,⟨⟨Z276,Z4867,Z276,Z276⟩,⟨(R u88 Z1175 88),Z5594,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6840 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z492,Z5076,Z492,Z492⟩,⟨Z1357,(R (R Z5847 u60 60) u124 124),Z1357,Z1357⟩,⟨(R Z2266 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3339⟩,⟨⟨Z599,Z5221,Z599,Z599⟩,⟨(R u93 Z1486 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩⟩,⟨⟨⟨Z139,(R (R Z4765 u60 60) u124 124),Z139,Z139⟩,⟨Z1019,Z5453,Z1019,Z1019⟩,⟨(R u103 Z1809 103),(R Z6608 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u38 Z2750 38)⟩,⟨⟨(R Z322 u39 39),(R (R Z4935 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1235 88),(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z2115 109),Z6875,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z510,(R (R Z5113 u62 62) u126 126),Z510,Z510⟩,⟨Z1392,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨(R Z694 u16 16),Z5267,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z7517,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z5339,Z776,Z776⟩,⟨(R u93 Z1580 93),Z6360,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),(R Z7612 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z183,Z4802,Z183,Z183⟩,⟨(R u93 Z1077 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6766,Z1837,Z1837⟩,Z2822⟩,⟨⟨Z366,Z5005,Z366,Z366⟩,⟨(R Z1278 u17 17),(R (R Z5707 u62 62) u126 126),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2185 u108 108),(R Z7010 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z548,(R (R Z5155 u62 62) u126 126),Z548,Z548⟩,⟨Z1419,Z6024,Z1419,Z1419⟩,⟨(R u45 Z2385 45),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R (R Z5379 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6436,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2626,(R Z7722 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z4842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1133 88),Z5566,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u38 Z1925 38),Z6800,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u88 Z2875 88)⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1341,(R (R Z5751 u60 60) u124 124),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R (R Z7192 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z569,Z5197,Z569,Z569⟩,⟨(R Z1462 u124 124),(R Z6144 u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2440,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2440,Z2440⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,(R (R Z5429 u62 62) u126 126),Z992,Z992⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6544 u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2676 u124 124),(R (R Z7801 u104 104) u108 108),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z287,(R (R Z4895 u60 60) u124 124),Z287,Z287⟩,⟨(R u88 Z1181 88),Z5604,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6848 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2982⟩,⟨⟨Z498,Z5087,Z498,Z498⟩,⟨Z1368,(R (R Z5852 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5234,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z6260,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩⟩,⟨⟨⟨Z158,Z4769,Z158,Z158⟩,⟨Z1023,(R (R Z5462 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1821,(R Z6640 u108 108),Z1821,Z1821⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨Z331,Z4953,Z331,Z331⟩,⟨(R u88 Z1239 88),Z5657,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2128 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3041⟩,⟨⟨Z518,(R (R Z5124 u60 60) u124 124),Z518,Z518⟩,⟨Z1396,Z5968,Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3454⟩,⟨⟨(R Z718 u80 80),(R (R Z5295 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R Z7532 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u17 17),Z5352,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1590 93),(R Z6376 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z7688,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z188,(R (R Z4811 u62 62) u126 126),Z188,Z188⟩,⟨(R Z1091 u81 81),Z5521,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1854,(R (R Z6782 u16 16) u80 80),Z1854,Z1854⟩,(R u103 Z2833 103)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5010 u62 62) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5733,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z7016 u108 108),Z2189,Z2189⟩,Z3244⟩,⟨⟨Z555,(R (R Z5176 u62 62) u126 126),Z555,Z555⟩,⟨Z1427,(R (R Z6044 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u45 Z2398 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u17 17),(R (R Z5405 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1655 u80 80),Z6496,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2650 u60 60),(R (R Z7747 u64 64) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z255,Z4853,Z255,Z255⟩,⟨Z1140,(R (R Z5575 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u38 Z1940 38),Z6809,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u88 Z2884 88)⟩,⟨⟨Z478,Z5062,Z478,Z478⟩,⟨Z1347,(R (R Z5777 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2243,(R (R Z7200 u16 16) u80 80),Z2243,Z2243⟩,Z3318⟩,⟨⟨Z579,Z5208,Z579,Z579⟩,⟨(R u29 Z1468 29),Z6192,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4748 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R (R Z5440 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6572 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7811 u64 64) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4902 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1200,(R (R Z5615 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u38 Z2043 38),(R (R Z6856 u104 104) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z502,(R (R Z5100 u62 62) u126 126),Z502,Z502⟩,⟨Z1380,(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R Z7345 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3393⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5255 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z6280,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩⟩,⟨⟨⟨Z163,Z4773,Z163,Z163⟩,⟨(R u88 Z1028 88),Z5488,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1825,Z6664,Z1825,Z1825⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z340,(R (R Z4964 u62 62) u126 126),Z340,Z340⟩,⟨(R u88 Z1243 88),Z5662,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2151,(R (R Z6940 u16 16) u80 80),Z2151,Z2151⟩,Z3045⟩,⟨⟨Z533,Z5128,Z533,Z533⟩,⟨Z1406,Z5978,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨Z722,(R (R Z5301 u62 62) u126 126),Z722,Z722⟩,⟨(R Z1552 u126 126),(R (R Z6332 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2552 113),(R Z7556 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R (R Z5311 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R Z7587 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z4786,Z172,Z172⟩,⟨(R u88 Z1033 88),(R (R Z5497 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,Z6696,Z1830,Z1830⟩,(R Z2808 u39 39)⟩,⟨⟨(R u103 Z345 103),(R (R Z4977 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1248 88),Z5692,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2170,(R Z6984 u104 104),Z2170,Z2170⟩,(R Z3050 u124 124)⟩,⟨⟨Z541,Z5141,Z541,Z541⟩,⟨Z1411,(R Z6000 u104 104),Z1411,Z1411⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7438 u16 16) u80 80),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z5366,Z926,Z926⟩,⟨(R u93 Z1595 93),Z6412,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),(R (R Z7705 u104 104) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,(R (R Z4823 u60 60) u124 124),Z193,Z193⟩,⟨(R Z1118 u24 24),(R (R Z5530 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z6787 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2846⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5044 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,Z5738,Z1321,Z1321⟩,⟨Z2211,(R (R Z7077 u16 16) u80 80),Z2211,Z2211⟩,Z3263⟩,⟨⟨Z561,(R (R Z5187 u60 60) u124 124),Z561,Z561⟩,⟨Z1442,(R Z6070 u104 104),Z1442,Z1442⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u81 81),(R (R Z5413 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1753,Z6516,Z1753,Z1753⟩,⟨Z2660,(R Z7770 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z264,Z4864,Z264,Z264⟩,⟨(R Z1169 u24 24),(R (R Z5585 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2019 103),Z6833,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z488,Z5072,Z488,Z488⟩,⟨Z1354,(R (R Z5787 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2255,(R Z7267 u104 104),Z2255,Z2255⟩,Z3333⟩,⟨⟨(R Z591 u16 16),Z5218,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1483 29),Z6220,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4755,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1016 88),Z5448,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z1798 103),Z6592,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2731⟩,⟨⟨Z306,Z4920,Z306,Z306⟩,⟨(R u88 Z1232 88),(R (R Z5647 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2050,(R Z6864 u108 108),Z2050,Z2050⟩,Z3018⟩,⟨⟨Z507,Z5109,Z507,Z507⟩,⟨Z1389,(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),Z1389,Z1389⟩,⟨(R u109 Z2317 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5264,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z7496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z5329,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7606 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,(R (R Z4797 u62 62) u126 126),Z180,Z180⟩,⟨(R u29 Z1044 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z6733 u16 16) u80 80),Z1834,Z1834⟩,Z2818⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨(R u88 Z1252 88),Z5704,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2182,Z6995,Z2182,Z2182⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z545,(R (R Z5146 u62 62) u126 126),Z545,Z545⟩,⟨Z1415,Z6012,Z1415,Z1415⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7442 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u81 81),Z5376,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6426,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7711 u64 64) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1124 88),(R (R Z5539 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6793,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2868⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5742,Z1327,Z1327⟩,⟨Z2235,(R (R Z7151 u64 64) u104 104),Z2235,Z2235⟩,Z3310⟩,⟨⟨Z565,(R (R Z5192 u62 62) u126 126),Z565,Z565⟩,⟨Z1453,Z6096,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R (R Z7461 u16 16) u80 80) u104 104) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4734,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u81 81),Z5424,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6536,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2670,(R (R Z7797 u104 104) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z281,(R (R Z4886 u60 60) u124 124),Z281,Z281⟩,⟨(R u88 Z1177 88),(R (R Z5595 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6841 u108 108),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2942⟩,⟨⟨Z495,Z5078,Z495,Z495⟩,⟨Z1358,(R (R Z5848 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2267 u60 60),(R (R Z7298 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3351⟩,⟨⟨Z605,Z5224,Z605,Z605⟩,⟨(R u93 Z1487 93),Z6244,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3620⟩⟩,⟨⟨⟨Z141,(R (R Z4766 u62 62) u126 126),Z141,Z141⟩,⟨(R u88 Z1020 88),Z5457,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1815 u97 97),(R Z6612 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2756 u62 62)⟩,⟨⟨(R Z323 u39 39),Z4942,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1236 88),(R (R Z5651 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2116 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3024 u60 60)⟩,⟨⟨Z511,Z5114,Z511,Z511⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨(R Z695 u16 16),(R (R Z5274 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R Z7521 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z5348,Z894,Z894⟩,⟨(R u93 Z1581 93),Z6364,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z7618,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z184,Z4803,Z184,Z184⟩,⟨(R u93 Z1082 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6770,Z1838,Z1838⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5006,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5710,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),(R Z7013 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z550,Z5172,Z550,Z550⟩,⟨Z1421,(R Z6028 u64 64),Z1421,Z1421⟩,⟨(R u45 Z2386 45),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R (R Z5380 u62 62) u126 126),Z941,Z941⟩,⟨(R u88 Z1641 88),Z6440,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2628,Z7736,Z2628,Z2628⟩⟩,⟨⟨Z244,(R (R Z4846 u60 60) u124 124),Z244,Z244⟩,⟨(R u88 Z1134 88),(R (R Z5569 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u38 Z1931 38),Z6801,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2877⟩,⟨⟨Z471,Z5058,Z471,Z471⟩,⟨Z1343,(R (R Z5752 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2239 u108 108),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3314 u126 126)⟩,⟨⟨Z573,(R (R Z5205 u60 60) u124 124),Z573,Z573⟩,⟨(R Z1463 u124 124),Z6164,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2456 u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5431,Z993,Z993⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨Z2677,(R (R (R Z7802 u64 64) u104 104) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z290,(R (R Z4898 u60 60) u124 124),Z290,Z290⟩,⟨(R u88 Z1184 88),(R (R Z5605 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2029 103),(R Z6849 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2992⟩,⟨⟨Z499,Z5089,Z499,Z499⟩,⟨Z1369,(R (R Z5857 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3359⟩,⟨⟨(R Z615 u108 108),(R (R Z5245 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1491 93),(R Z6268 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨Z159,Z4770,Z159,Z159⟩,⟨Z1024,Z5466,Z1024,Z1024⟩,⟨Z1822,(R Z6644 u108 108),Z1822,Z1822⟩,(R Z2782 u126 126)⟩,⟨⟨(R u103 Z333 103),Z4959,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1240 88),Z5659,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2133 u97 97),(R (R Z6936 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3042⟩,⟨⟨Z519,(R (R Z5125 u62 62) u126 126),Z519,Z519⟩,⟨Z1400,(R (R Z5970 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩,⟨⟨(R Z719 u80 80),(R (R Z5296 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z7546 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z908 u17 17),Z5359,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R Z7689 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z189,Z4812,Z189,Z189⟩,⟨Z1095,Z5522,Z1095,Z1095⟩,⟨Z1860,(R (R Z6783 u16 16) u80 80),Z1860,Z1860⟩,Z2835⟩,⟨⟨Z380,(R (R Z5018 u60 60) u124 124),Z380,Z380⟩,⟨(R u93 Z1293 93),Z5734,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z7071 u16 16) u80 80),Z2197,Z2197⟩,Z3246⟩,⟨⟨Z556,Z5177,Z556,Z556⟩,⟨Z1430,Z6052,Z1430,Z1430⟩,⟨(R u109 Z2409 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u17 17),(R (R Z5406 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1712,Z6500,Z1712,Z1712⟩,⟨Z2651,(R Z7748 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4856 u60 60) u124 124),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1146,Z5576,Z1146,Z1146⟩,⟨(R u38 Z1943 38),(R Z6811 u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z2887 u104 104)⟩,⟨⟨Z482,Z5063,Z482,Z482⟩,⟨Z1348,(R (R Z5780 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2246,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2246,Z2246⟩,Z3319⟩,⟨⟨Z580,Z5209,Z580,Z580⟩,⟨(R u29 Z1470 29),Z6200,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4749 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R (R Z5441 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1789 u33 33),(R Z6576 u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2682 49),(R (R Z7817 u64 64) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4903 u62 62) u126 126),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1228 88),(R (R Z5635 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u38 Z2044 38),(R Z6857 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R Z2997 u126 126)⟩,⟨⟨Z503,Z5101,Z503,Z503⟩,⟨Z1381,(R (R Z5861 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5256 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6288,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z7490,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩,⟨⟨⟨Z164,Z4780,Z164,Z164⟩,⟨Z1029,(R (R Z5491 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1826,Z6668,Z1826,Z1826⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨(R u103 Z341 103),Z4965,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1244 88),Z5666,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2152,(R (R Z6941 u16 16) u80 80),Z2152,Z2152⟩,(R Z3046 u124 124)⟩,⟨⟨Z535,Z5131,Z535,Z535⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7434 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3463⟩,⟨⟨Z724,Z5302,Z724,Z724⟩,⟨Z1553,(R (R Z6334 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z7560 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z767,(R (R Z5312 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1564 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z7588,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z4787,Z175,Z175⟩,⟨(R u88 Z1034 88),Z5498,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,Z6704,Z1831,Z1831⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z346 103),Z4978,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1249 88),Z5694,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2171,(R Z6985 u108 108),Z2171,Z2171⟩,Z3051⟩,⟨⟨Z542,Z5142,Z542,Z542⟩,⟨Z1412,(R Z6004 u108 108),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z5367,Z927,Z927⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R Z7706 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,(R (R Z4824 u62 62) u126 126),Z194,Z194⟩,⟨(R Z1119 u24 24),Z5531,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6788 u16 16) u80 80),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2852⟩,⟨⟨(R u1 Z408 1),Z5046,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5739,Z1322,Z1322⟩,⟨Z2212,(R (R Z7079 u16 16) u80 80),Z2212,Z2212⟩,Z3298⟩,⟨⟨Z562,(R (R Z5188 u62 62) u126 126),Z562,Z562⟩,⟨Z1445,Z6080,Z1445,Z1445⟩,⟨(R u109 Z2420 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u81 81),(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1754,Z6520,Z1754,Z1754⟩,⟨Z2664,(R Z7776 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4865 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1170 u24 24),(R (R Z5586 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2021 103),Z6834,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z489,Z5073,Z489,Z489⟩,⟨Z1355,(R (R Z5840 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2257,(R (R Z7271 u64 64) u104 104),Z2257,Z2257⟩,Z3335⟩,⟨⟨Z593,(R (R Z5219 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1484 93),Z6224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z7474 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R (R Z5451 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1800,Z6596,Z1800,Z1800⟩,Z2734⟩,⟨⟨Z308,Z4922,Z308,Z308⟩,⟨(R u88 Z1233 88),(R (R Z5648 u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u45 Z2084 45),Z6869,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3021 u60 60)⟩,⟨⟨Z508,Z5111,Z508,Z508⟩,⟨Z1390,(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),Z1390,Z1390⟩,⟨(R u109 Z2318 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨Z671,(R (R Z5265 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R Z7500 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z5330,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),Z6350,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z7607 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z181,Z4798,Z181,Z181⟩,⟨(R u93 Z1070 93),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R (R Z6749 u16 16) u80 80),Z1835,Z1835⟩,(R u103 Z2819 103)⟩,⟨⟨Z357,(R (R Z4999 u60 60) u124 124),Z357,Z357⟩,⟨(R u88 Z1253 88),(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z2183 u108 108),(R Z7001 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z546,Z5147,Z546,Z546⟩,⟨Z1416,Z6016,Z1416,Z1416⟩,⟨Z2382,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),Z5377,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6428,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7712 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4835 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5541,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6795,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2871⟩,⟨⟨(R u65 Z447 65),(R (R Z5055 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z5747 u60 60) u124 124),Z1335,Z1335⟩,⟨(R Z2236 u108 108),(R (R Z7173 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z567,Z5193,Z567,Z567⟩,⟨Z1456,Z6120,Z1456,Z1456⟩,⟨(R u109 Z2424 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z5425,Z989,Z989⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6538 u104 104),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2673,(R (R Z7798 u104 104) u108 108),Z2673,Z2673⟩⟩,⟨⟨Z284,Z4888,Z284,Z284⟩,⟨(R u88 Z1179 88),Z5597,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6842,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2946⟩,⟨⟨Z496,(R (R Z5085 u60 60) u124 124),Z496,Z496⟩,⟨Z1359,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3352⟩,⟨⟨(R Z612 u80 80),Z5231,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z6252,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3633⟩⟩,⟨⟨⟨Z147,Z4767,Z147,Z147⟩,⟨(R u88 Z1021 88),Z5458,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1818,(R Z6632 u108 108),Z1818,Z1818⟩,Z2764⟩,⟨⟨Z328,(R (R Z4949 u60 60) u124 124),Z328,Z328⟩,⟨(R u88 Z1237 88),(R (R Z5652 u62 62) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2121 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3037⟩,⟨⟨Z512,Z5115,Z512,Z512⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩,⟨⟨Z696,(R (R Z5275 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1508 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z7522,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z901,(R (R Z5349 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1582 93),Z6366,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),(R Z7622 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,Z4806,Z185,Z185⟩,⟨(R u93 Z1083 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z6779 u16 16) u80 80),Z1847,Z1847⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5007,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,(R Z7014 u104 104),Z2187,Z2187⟩,(R Z3235 u64 64)⟩,⟨⟨Z551,Z5174,Z551,Z551⟩,⟨Z1424,Z6036,Z1424,Z1424⟩,⟨(R u45 Z2394 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u17 17),(R (R Z5400 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u88 Z1647 88),Z6444,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2647,(R Z7742 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z247,(R (R Z4847 u62 62) u126 126),Z247,Z247⟩,⟨(R u88 Z1135 88),Z5571,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u38 Z1936 38),(R Z6805 u64 64),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u88 Z2879 88)⟩,⟨⟨Z472,Z5059,Z472,Z472⟩,⟨Z1344,(R (R Z5771 u60 60) u124 124),Z1344,Z1344⟩,⟨(R Z2240 u108 108),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3315 u124 124)⟩,⟨⟨Z574,(R (R Z5206 u62 62) u126 126),Z574,Z574⟩,⟨(R Z1464 u124 124),(R (R Z6176 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2457 u16 16),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4744,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,Z5432,Z997,Z997⟩,⟨(R (R Z1786 u33 33) u39 39),Z6552,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2678 u124 124),(R (R Z7807 u64 64) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z294,(R (R Z4899 u62 62) u126 126),Z294,Z294⟩,⟨Z1190,(R (R Z5606 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u38 Z2041 38),Z6850,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z500,Z5090,Z500,Z500⟩,⟨Z1370,(R (R Z5858 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3382⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5246,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z6272,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩⟩,⟨⟨⟨Z160,Z4771,Z160,Z160⟩,⟨(R u88 Z1026 88),(R (R Z5470 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1823,(R Z6648 u108 108),Z1823,Z1823⟩,(R Z2783 u102 102)⟩,⟨⟨(R u103 Z335 103),Z4960,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1241 88),(R (R Z5660 u60 60) u124 124),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2136,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2136,Z2136⟩,Z3043⟩,⟨⟨Z522,Z5126,Z522,Z522⟩,⟨Z1402,Z5974,Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩,⟨⟨(R Z720 u80 80),Z5297,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R Z7548 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z5360 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1592 93),Z6392,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),(R Z7690 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z4815,Z190,Z190⟩,⟨Z1114,Z5525,Z1114,Z1114⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6784 u16 16) u80 80),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2840⟩,⟨⟨(R u88 Z382 88),(R (R Z5019 u62 62) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1304 u81 81),(R (R Z5735 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2198,(R (R Z7072 u16 16) u80 80),Z2198,Z2198⟩,Z3258⟩,⟨⟨Z557,(R (R Z5180 u60 60) u124 124),Z557,Z557⟩,⟨(R Z1437 u60 60),Z6060,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3531⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨Z967,Z5407,Z967,Z967⟩,⟨(R u38 Z1723 38),(R Z6504 u104 104),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2652 u60 60),(R Z7749 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z261,(R (R Z4857 u62 62) u126 126),Z261,Z261⟩,⟨Z1148,(R (R Z5581 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u38 Z1948 38),Z6812,(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2893⟩,⟨⟨Z483,Z5069,Z483,Z483⟩,⟨Z1349,(R (R Z5783 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2247,Z7218,Z2247,Z2247⟩,Z3320⟩,⟨⟨Z581,Z5210,Z581,Z581⟩,⟨(R u29 Z1472 29),(R Z6204 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z5442,Z1004,Z1004⟩,⟨(R (R Z1791 u33 33) u39 39),Z6580,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2708 113),(R Z7818 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4907,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1229 88),Z5639,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u38 Z2045 38),(R Z6858 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z504,Z5103,Z504,Z504⟩,⟨Z1382,(R (R Z5862 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3397⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5257,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7492,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3649⟩⟩,⟨⟨⟨Z165,(R (R Z4781 u60 60) u124 124),Z165,Z165⟩,⟨Z1030,(R (R Z5492 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1827,(R Z6672 u64 64),Z1827,Z1827⟩,Z2787⟩,⟨⟨(R u103 Z342 103),Z4968,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1245 88),(R (R Z5669 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2156,(R (R Z6944 u16 16) u80 80),Z2156,Z2156⟩,(R Z3047 u124 124)⟩,⟨⟨Z536,(R (R Z5135 u60 60) u124 124),Z536,Z536⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u45 Z2333 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩,⟨⟨(R Z745 u16 16),(R (R Z5307 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R Z7580 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27944 ok27944)
