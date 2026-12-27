import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s13352 : Store4 := (node (node (node (node (node (lf 155655) (lf 8707854109071898132620) (lf 14093884496544365527102) (lf 1130534361507938372)) (node (lf 1843357) (lf 1810525) (lf 3195235) (lf 8560027918612425900046)) (node (lf 12282388627) (lf 16443613413) (lf 112162400469046) (lf 1107975676206186532)) (node (lf 9298023808193998979228) (lf 17248936169) (lf 139649520484396) (lf 1099008059235991640))) (node (node (lf 11476787339) (lf 6510223437) (lf 3514795) (lf 138004547862616)) (node (lf 15503581351) (lf 14832803997) (lf 3506557) (lf 891802890870751252)) (node (lf 31339772796951) (lf 15638257863) (lf 139652204838996) (lf 891820484265033796)) (node (lf 12819226783) (lf 9224480056519836713138) (lf 9298113881832055013440) (lf 12819226783))) (node (node (lf 3154370575) (lf 134705007206597) (lf 3195173) (lf 76971719704588)) (node (lf 1053937981860438154) (lf 17114587351) (lf 94568603549726) (lf 936857579513495574)) (node (lf 1564861) (lf 9224444023324234301610) (lf 100066027552796) (lf 1153049061109858372)) (node (lf 5436399685) (lf 69826975031351) (lf 138005219033108) (lf 5436399685))) (node (node (lf 1286299) (lf 53332287348821) (lf 3375425) (lf 8560226075896518934540)) (node (lf 7449468971) (lf 1892581) (lf 139649520484396) (lf 90165859516452)) (node (lf 8389140541) (lf 139104127590605) (lf 9372080982320913285148) (lf 9003056051943247773766)) (node (lf 59928820162629) (lf 1040507) (lf 1130512369261789222) (lf 59928820162629)))) (node (node (node (lf 1409392645) (lf 7449747527) (lf 9445881521099733975230) (lf 138001997561926)) (node (lf 1315106070263595045) (lf 6510321693) (lf 3285391) (lf 7305793436785970806798)) (node (lf 1482805) (lf 16443547813) (lf 139650191573046) (lf 9076689888258703278118)) (node (lf 8523358271) (lf 15906709713) (lf 105564793733166) (lf 140753998102616))) (node (node (lf 42334217805837) (lf 7718215763) (lf 3277079) (lf 1130533264412213352)) (node (lf 1368229) (lf 6510338135) (lf 3506559) (lf 108857557303316)) (node (lf 65424633159703) (lf 16040911015) (lf 2080894) (lf 1153030369411907652)) (node (lf 1441187619047702584) (lf 139104664576181) (lf 139652339056726) (lf 1441187619047702584))) (node (node (lf 11678236815) (lf 134155184283844) (lf 3211559) (lf 7674728317161321299980)) (node (lf 7315234829) (lf 1843297) (lf 112160789856286) (lf 1107999865461932054)) (node (lf 2056381) (lf 16980484331) (lf 105563585773596) (lf 936857580050448454)) (node (lf 7047094343) (lf 135805995245751) (lf 16845045782) (lf 7047094343))) (node (node (lf 10478164998020038606868) (lf 778333) (lf 3457357) (lf 1107962482066653196)) (node (lf 855780147877691534) (lf 1990887) (lf 1425454) (lf 7674737337554715590692)) (node (lf 4094009373) (lf 9298226494919463764140) (lf 9297978755151535980574) (lf 9076897071433748742214)) (node (lf 100344827939109294114947084) (lf 2056427) (lf 140754334040102) (lf 100344827939109294114947084)))) (node (node (node (lf 1543626759) (lf 7449665551) (lf 17249067233) (lf 1130537660177088582)) (node (lf 15369347237) (lf 8389369933) (lf 3342711) (lf 891790797451083790)) (node (lf 64325255864341) (lf 7047274567) (lf 138551351017536) (lf 936856480001851448)) (node (lf 4228243487) (lf 140753462165712) (lf 7822284278442500816950) (lf 4228243487))) (node (node (lf 112711552835723) (lf 14295916691) (lf 3391773) (lf 1130537662727225452)) (node (lf 15570616484) (lf 8523604055) (lf 98966515908636) (lf 90165859352598)) (node (lf 104465887019174) (lf 9076870068535266164902) (lf 7895918118056491204636) (lf 9002947964452679057476)) (node (lf 14228750533) (lf 139104664330421) (lf 16844505108) (lf 14228750533))) (node (node (lf 46732801187861) (lf 65426915254295) (lf 3178801) (lf 9076680866765797359628)) (node (lf 846771849111306380) (lf 1585320401457315920) (lf 139648580960286) (lf 17180590102)) (node (lf 1466539) (lf 139104127639725) (lf 112160655638556) (lf 9076734941847163109446)) (node (lf 7047159877) (lf 135805189939383) (lf 17181925398) (lf 7047159877))) (node (node (lf 1302559) (lf 1810635) (lf 3391835) (lf 9076861010750892507148)) (node (lf 1071961176664227982) (lf 7315726437) (lf 105565196386356) (lf 8781541981979301953572)) (node (lf 12953559213) (lf 16040943791) (lf 9298113863140357341214) (lf 1098992666073038928)) (node (lf 130306155323589) (lf 141304224719085) (lf 138004279394360) (lf 130306155323589)))) (node (node (node (lf 1138699) (lf 1712209) (lf 1157564759124213952) (lf 138002668650576)) (node (lf 1368103) (lf 15101305037) (lf 3375485) (lf 8560226076996030562318)) (node (lf 134153036538034) (lf 7986798631) (lf 138552156323916) (lf 1044949469739221048)) (node (lf 17114341567) (lf 16443662547) (lf 117659958689846) (lf 17114341567))) (node (node (lf 112161729912970) (lf 1089988771796639890) (lf 3408159) (lf 639588118806249484)) (node (lf 15772000427) (lf 8523603999) (lf 116558702215196) (lf 108856349229078)) (node (lf 135252682399910) (lf 1908965) (lf 94568469331996) (lf 1098986069003272260)) (node (lf 15436792007) (lf 1135041812513849524) (lf 138001997414420) (lf 15436792007))) (node (node (lf 10256777044238822162438) (lf 135254830145746) (lf 3178809) (lf 8707754992490189996044)) (node (lf 8707709974640019669132) (lf 17248821457) (lf 112161729380396) (lf 7305658340891777351716)) (node (lf 9224227824150015983770) (lf 15906676909) (lf 9371900838335818137628) (lf 1071965570348023878)) (node (lf 15772262603) (lf 1112522164304265398) (lf 1130531060825522212) (lf 15772262603))) (node (node (lf 1302685) (lf 1728715) (lf 3408225) (lf 78071231332366)) (node (lf 3691421747) (lf 7315693605) (lf 1474612) (lf 8560226089090658467876)) (node (lf 16980091061) (lf 140203773452463) (lf 9372080983420424912926) (lf 9076861048134287851600)) (node (lf 130305886822541) (lf 9445872513900345000124) (lf 1130512371275055172) (lf 130305886822541))))) (node (node (node (node (lf 1161938600137375748) (lf 8707854107422429315212) (lf 141304358953199) (lf 1130537660042870852)) (node (lf 1843393) (lf 6510321749) (lf 3211625) (lf 747675607227482126)) (node (lf 16308953267) (lf 15906676933) (lf 116560447045686) (lf 9076861023945032040484)) (node (lf 4362592311) (lf 16040927441) (lf 7896026214343152943150) (lf 1108015258624950360))) (node (node (lf 13624270987) (lf 15101206733) (lf 3547567) (lf 138005084799064)) (node (lf 15503646887) (lf 16980353229) (lf 3359103) (lf 936838887815544852)) (node (lf 31339772698647) (lf 15638257831) (lf 1753174) (lf 8560181070686570725444)) (node (lf 17114325167) (lf 2007157) (lf 139650862661696) (lf 17114325167))) (node (node (lf 96217938911371) (lf 120960574963908) (lf 3227941) (lf 7305649320498383061004)) (node (lf 3020251149) (lf 14967038111) (lf 95668115193886) (lf 1044943972181000214)) (node (lf 1548467) (lf 1941613) (lf 9297978754052024352796) (lf 9003074065242245660740)) (node (lf 5973270597) (lf 13798700558169410289718) (lf 137999849668630) (lf 5973270597))) (node (node (lf 1302683) (lf 5973401685) (lf 3408193) (lf 8707800028486463782924)) (node (lf 3154436111) (lf 1925349) (lf 100067235512366) (lf 7305793448880598712356)) (node (lf 4094074925) (lf 139104127590573) (lf 94568603549726) (lf 9076843028238220197958)) (node (lf 44535388872717) (lf 2072827) (lf 137999850078246) (lf 44535388872717)))) (node (node (node (lf 2483134469) (lf 5436399631) (lf 9445881521099197104318) (lf 1130531063107223622)) (node (lf 1315106069726666756) (lf 6241820749) (lf 3482023) (lf 882783598196326414)) (node (lf 31339638579221) (lf 15369543845) (lf 112163071557696) (lf 1107976775717814310)) (node (lf 4228309039) (lf 17248886993) (lf 7896026217641687826484) (lf 9076861061328427384936))) (node (node (lf 9887797121270128132100) (lf 5704933395) (lf 3293463) (lf 1130534363923857512)) (node (lf 15637733541) (lf 794719) (lf 86871887822876) (lf 1108015258624950292)) (node (lf 93694038668630720082395158) (lf 16577781959) (lf 139654889193596) (lf 936856480538820676)) (node (lf 140750441922748) (lf 134706483601589) (lf 1130531059214909452) (lf 140750441922748))) (node (node (lf 1543675923) (lf 1761367) (lf 3260711) (lf 882782498684698636)) (node (lf 59926403915789) (lf 12986944728738600517712) (lf 116558836432926) (lf 140751447654422)) (node (lf 1564851) (lf 15906726093) (lf 9298023790048298139676) (lf 8560226107782356140102)) (node (lf 7047159879) (lf 140204310323415) (lf 138004279394326) (lf 7047159879))) (node (node (lf 10478164998020038606860) (lf 104576584825608356753915930) (lf 3359055) (lf 140746884317196)) (node (lf 1071961176664260774) (lf 1990891) (lf 138550143057966) (lf 891802892078989348)) (node (lf 8389107757) (lf 1957999) (lf 105563719991326) (lf 1153055658313941062)) (node (lf 114912724082829) (lf 2072701) (lf 138001863180344) (lf 114912724082829)))) (node (node (node (lf 2617368583) (lf 12322848423588385046542) (lf 17249067201) (lf 1130538759688732742)) (node (lf 15369412773) (lf 6241755165) (lf 3449251) (lf 8560181040999756775438)) (node (lf 64324987297813) (lf 7047274535) (lf 139650862661696) (lf 108857557303352)) (node (lf 8523341871) (lf 140753327947984) (lf 105565330604086) (lf 8523341871))) (node (node (lf 112711552966797) (lf 16309215443) (lf 3473693) (lf 140754334613612)) (node (lf 1400875) (lf 6376054815) (lf 100066027552796) (lf 1107975676205760534)) (node (lf 1107989974220161190) (lf 1908841) (lf 86871887822876) (lf 9076734940747651481668)) (node (lf 15302492357) (lf 134705544077493) (lf 137999715434516) (lf 15302492357))) (node (node (lf 10182981059645083369476) (lf 65426781003847) (lf 3211569) (lf 7674737324360576057356)) (node (lf 1062952877763674276) (lf 1585320401323098192) (lf 95669054717996) (lf 1108013059601661974)) (node (lf 1466523) (lf 130307900154029) (lf 9298077833243826683932) (lf 1153035867104346182)) (node (lf 7047159889) (lf 1144050111280365782) (lf 137999715598372) (lf 7047159889))) (node (node (lf 10551960982613777399830) (lf 1827027) (lf 3473755) (lf 747675606019391502)) (node (lf 8781505959233624260750) (lf 7852597349) (lf 112162266251316) (lf 9002902910864219226148)) (node (lf 16980123837) (lf 17114718439) (lf 117658348077086) (lf 1107999865461997648)) (node (lf 114912724033677) (lf 139104664527037) (lf 138005084799032) (lf 114912724033677)))) (node (node (node (lf 1006739467) (lf 663629) (lf 3260675) (lf 1130537660848177232)) (node (lf 1324114368627269638) (lf 16980386013) (lf 3391869) (lf 1044913185855569934)) (node (lf 134152566751396) (lf 6912794663) (lf 139651667968076) (lf 135247849783352)) (node (lf 12819292335) (lf 16443662515) (lf 139650191573046) (lf 12819292335))) (node (node (lf 112161730035853) (lf 1744981) (lf 3440927) (lf 8559928838321111941132)) (node (lf 11745452171) (lf 15101321431) (lf 1277980) (lf 5906038806)) (node (lf 35737953558581) (lf 7449976939) (lf 9297933718055750565916) (lf 140750642413636)) (node (lf 1753287) (lf 1103514964915290292) (lf 16845045780) (lf 1753287))) (node (node (lf 10256777044239291965446) (lf 135254360342726) (lf 3359035) (lf 9076689873965052117004)) (node (lf 1062952877763625100) (lf 1153045214564942032) (lf 116559775957036) (lf 7674593222366639472676)) (node (lf 4362575925) (lf 16980484301) (lf 117658213859356) (lf 1098987168514900038)) (node (lf 13758980235) (lf 1144050110474928310) (lf 1130537657895387172) (lf 13758980235))) (node (node (lf 1581215) (lf 2056403) (lf 3490145) (lf 1107963581577740302)) (node (lf 12282405043) (lf 15906709733) (lf 138550545711156) (lf 9076734923155465437220)) (node (lf 12684992669) (lf 1144045712696983726) (lf 100067101294636) (lf 1099005860212703320)) (node (lf 8707854109071898132676) (lf 9445872513899808129212) (lf 138001863344196) (lf 8707854109071898132676))))) (node (node (node (node (lf 1204363) (lf 8707854109071898083468) (lf 9445881521099734106334) (lf 140754334285892)) (node (lf 123158188507292) (lf 6510321741) (lf 3342697) (lf 9076545759876487626766)) (node (lf 16308920467) (lf 15906676901) (lf 1490998) (lf 7674728331454972461094)) (node (lf 4362592303) (lf 17248936145) (lf 8264961095818015064110) (lf 1108019656671527000))) (node (node (lf 7453250302387237781643) (lf 15034097868) (lf 3244301) (lf 138005219033176)) (node (lf 127005875364007) (lf 14832738461) (lf 3383707) (lf 936856480001851412)) (node (lf 65424767508519) (lf 16577847527) (lf 1835104) (lf 8707755023276515573828)) (node (lf 17114325151) (lf 68727329169461) (lf 139652204838996) (lf 17114325151))) (node (node (lf 10604372106) (lf 134155184283858) (lf 3260709) (lf 738667310608580620)) (node (lf 3020201997) (lf 17114587295) (lf 98966650126366) (lf 1098987168514752534)) (node (lf 1548459) (lf 68726792233005) (lf 9371765730346996776988) (lf 9076861041537218084932)) (node (lf 7047012421) (lf 140204310421719) (lf 16844783638) (lf 7047012421))) (node (node (lf 1269907) (lf 6510288983) (lf 3506497) (lf 1044912086343942156)) (node (lf 7449468967) (lf 1990885) (lf 105564793733166) (lf 882795692824231972)) (node (lf 4094074909) (lf 130307497500845) (lf 98966650126366) (lf 1153049061244076102)) (node (lf 59928820162573) (lf 2089211) (lf 1130531060959739942) (lf 59928820162573)))) (node (node (node (lf 2483200005) (lf 7449747471) (lf 9408965512754617893054) (lf 1130533262130511942)) (node (lf 1315106070263537668) (lf 8389369941) (lf 3211639) (lf 8560172033800502018062)) (node (lf 31339638464533) (lf 1892455) (lf 116561118134336) (lf 140748629147686)) (node (lf 4228309023) (lf 140753462198504) (lf 139650057355316) (lf 1153055660595642472))) (node (node (lf 95118293049483) (lf 14430150867) (lf 3326231) (lf 1130538761970434152)) (node (lf 1908903) (lf 8523620447) (lf 94568469331996) (lf 891802890870751254)) (node (lf 135801968418983) (lf 16577781927) (lf 6715326497336932417564) (lf 8560226106682844512324)) (node (lf 5704884293) (lf 139104664461525) (lf 140754333827084) (lf 5704884293))) (node (node (lf 115460667555987) (lf 65426915254343) (lf 3309863) (lf 8560172032700990390284)) (node (lf 130303739125925) (lf 1585320401457348696) (lf 1294366) (lf 127550328864790)) (node (lf 1564843) (lf 15906726061) (lf 9371810766343270563868) (lf 8707800060372300988486)) (node (lf 5973352517) (lf 140204310323383) (lf 138004682096662) (lf 5973352517))) (node (node (lf 85837127663780156267462668) (lf 1827037) (lf 3457359) (lf 8781695091172493295628)) (node (lf 1071952929991475342) (lf 133056612319460) (lf 139649654702126) (lf 8560181053094384680996)) (node (lf 8389107741) (lf 8523735087) (lf 9371810767442782191646) (lf 1044949469739286608)) (node (lf 130305886871749) (lf 14020088513050675216444) (lf 138001997414456) (lf 130305886871749)))) (node (node (node (lf 2617434119) (lf 12322920488879407054862) (lf 17249050849) (lf 140754334302278)) (node (lf 125906229502117) (lf 8389369885) (lf 3187075) (lf 9076689875064563744782)) (node (lf 103366241173668) (lf 7986864231) (lf 116561923440716) (lf 1107994367903711288)) (node (lf 8523341855) (lf 7986913395) (lf 116560447045686) (lf 8523341855))) (node (node (lf 94568470126730) (lf 14430134419) (lf 3490077) (lf 1130537662861443182)) (node (lf 11745468587) (lf 1040479) (lf 105563585773596) (lf 91265370996758)) (node (lf 135252682399922) (lf 197919140266084) (lf 9297870667660967264284) (lf 1044942872669519940)) (node (lf 15302557893) (lf 1135041812513980628) (lf 137999849668628) (lf 15302557893))) (node (node (lf 47832447049751) (lf 65426780905495) (lf 3244337) (lf 891789697939456012)) (node (lf 1062944631225090188) (lf 17248821471) (lf 98967589650476) (lf 1108015258624950294)) (node (lf 2056371) (lf 16980484325) (lf 116558702215196) (lf 1044943972181147718)) (node (lf 1663051) (lf 1144050111280365750) (lf 1130512369127571492) (lf 1663051))) (node (node (lf 10551960982613777399822) (lf 1827019) (lf 3318163) (lf 78069083848718)) (node (lf 4362461229) (lf 7047258149) (lf 116560312827956) (lf 9076689887159191650340)) (node (lf 12685058221) (lf 16040911023) (lf 9298122870339612098590) (lf 140751447720016)) (node (lf 130306960629957) (lf 9445872513900345131228) (lf 138005219033144) (lf 130306960629957)))) (node (node (node (lf 9597722763) (lf 6510223437) (lf 3416479) (lf 140754334384208)) (node (lf 1324114369164140550) (lf 14832804045) (lf 3416479) (lf 1071934784022446094)) (node (lf 134153036538020) (lf 16040927463) (lf 1736788) (lf 1108015258624950328)) (node (lf 12819292319) (lf 16577880275) (lf 9372080996614564446262) (lf 12819292319))) (node (node (lf 1171471) (lf 48933972254741) (lf 3473695) (lf 891789696731103244)) (node (lf 15772016811) (lf 17114603743) (lf 138548935098396) (lf 135247849521174)) (node (lf 171527639580724) (lf 16040960235) (lf 7084369465202851627036) (lf 8707908145663846449220)) (node (lf 1884359) (lf 1135041811574325428) (lf 138004279394324) (lf 1884359))) (node (node (lf 237595) (lf 135254830145734) (lf 3391803) (lf 1153030365653811212)) (node (lf 1433647) (lf 876647) (lf 1409068) (lf 891802890870915108)) (node (lf 4362575917) (lf 16980484269) (lf 138548935098396) (lf 1107994367903858758)) (node (lf 15772246155) (lf 9372058511608756486326) (lf 140754334023716) (lf 15772246155))) (node (node (lf 1843359) (lf 1728667) (lf 3514795) (lf 7305649321597894688782)) (node (lf 12148170899) (lf 16443580645) (lf 139650057355316) (lf 1044925280483475492)) (node (lf 16980091053) (lf 16040960233) (lf 9298023798844391161900) (lf 1108013059601662040)) (node (lf 8117504253868195217548) (lf 9335178535360133824700) (lf 1130531062973005892) (lf 8117504253868195217548))))) (node (node (node (node (lf 1196170) (lf 7449747531) (lf 9445881521099734106302) (lf 1130517868967493702)) (node (lf 1315079681447600132) (lf 8389402717) (lf 3195245) (lf 1107963581578018830)) (node (lf 1089971177462849682) (lf 16443547845) (lf 138550679928886) (lf 891803991590617126)) (node (lf 4362592287) (lf 17248919785) (lf 100067235512366) (lf 140753863868504))) (node (node (lf 1155085) (lf 1728595) (lf 3277077) (lf 17181925464)) (node (lf 126456052433063) (lf 16980353181) (lf 3408255) (lf 1098986069003108372)) (node (lf 65424767508503) (lf 16040911047) (lf 2064508) (lf 9002902928456405270596)) (node (lf 1581121) (lf 139104664576213) (lf 9372081013107238862932) (lf 1581121))) (node (node (lf 11678113930) (lf 134154714497220) (lf 3162407) (lf 7305793435686459179020)) (node (lf 7315234853) (lf 1144037465621446814) (lf 105563719991326) (lf 114355115524118)) (node (lf 1548443) (lf 13429720636300764741676) (lf 7822284264148849655836) (lf 1153055658179723332)) (node (lf 5973352519) (lf 140204310421687) (lf 138001997414422) (lf 5973352519))) (node (node (lf 1269899) (lf 6510288981) (lf 3522881) (lf 1062926485121859596)) (node (lf 96218744414351) (lf 1925351) (lf 112161863598126) (lf 8560172045895129923620)) (node (lf 8389107765) (lf 139104127393965) (lf 100066161770526) (lf 9076861042636729712710)) (node (lf 59928551661581) (lf 2056435) (lf 1130538757541249062) (lf 59928551661581)))) (node (node (node (lf 4630683653) (lf 7449698319) (lf 17249067261) (lf 1130534361642156102)) (node (lf 12148121765) (lf 6241820701) (lf 3252619) (lf 7674737325460087685134)) (node (lf 64325255864357) (lf 7449944167) (lf 1572928) (lf 9076861025044543668262)) (node (lf 8523341879) (lf 130857723298000) (lf 9372080995515052818484) (lf 8523341879))) (node (node (lf 112710479093899) (lf 16309199059) (lf 3375389) (lf 140754334580840)) (node (lf 1908901) (lf 6510338079) (lf 95667980976156) (lf 936838887815544854)) (node (lf 135802505322663) (lf 15503777959) (lf 7822131141761518780444) (lf 8707800059272789360708)) (node (lf 125908377247941) (lf 139104664461493) (lf 1130531059349127182) (lf 125908377247941))) (node (node (lf 46731190509573) (lf 48934106488855) (lf 3326247) (lf 8781532961585907662860)) (node (lf 130303739076749) (lf 1585320401457348688) (lf 138549069316126) (lf 134148203937814)) (node (lf 2056383) (lf 139104127639757) (lf 7822338307344378200092) (lf 9002947965552190685254)) (node (lf 7047094341) (lf 140204310192311) (lf 138005219033110) (lf 7047094341))) (node (node (lf 990895282651873420) (lf 1810643) (lf 3359067) (lf 1153049057351761932)) (node (lf 1071961176664260750) (lf 1876069) (lf 100067638165556) (lf 8707755005684329529380)) (node (lf 12953559221) (lf 17114718443) (lf 116558836432926) (lf 1062963868517204048)) (node (lf 112713566560397) (lf 14020088513050138345532) (lf 16845045816) (lf 112713566560397)))) (node (node (node (lf 4765048839) (lf 12322920488879407022094) (lf 17249050817) (lf 114357464399952)) (node (lf 125356406571173) (lf 15101305045) (lf 3219847) (lf 936826793724870670)) (node (lf 1098981675319574692) (lf 7449927719) (lf 1671244) (lf 114355115524152)) (node (lf 12953575599) (lf 16577896691) (lf 9298113876334496874550) (lf 12953575599))) (node (node (lf 112160656171146) (lf 16309182611) (lf 3359007) (lf 7231763265011608305676)) (node (lf 11611234443) (lf 778271) (lf 112160655638556) (lf 1107976775717404694)) (node (lf 135252212596902) (lf 1908967) (lf 9371657643955939688476) (lf 1062957271447437380)) (node (lf 712775) (lf 1135041812513980596) (lf 16844783636) (lf 712775))) (node (node (lf 10256777044239291965458) (lf 122060220809414) (lf 3424567) (lf 8560181039900245147660)) (node (lf 1062952877763674252) (lf 15101305041) (lf 105564659515436) (lf 1108019656671526934)) (node (lf 2056363) (lf 15906676941) (lf 9298113862040845713436) (lf 1062958370959065158)) (node (lf 630859) (lf 1144050111280234678) (lf 137999715860516) (lf 630859))) (node (node (lf 999903581552459918) (lf 2056415) (lf 3375457) (lf 891790796242731022)) (node (lf 20401471532) (lf 7852630117) (lf 123157382692916) (lf 936838888352776228)) (node (lf 12685058205) (lf 17114718383) (lf 138549069316126) (lf 9003056057440805912656)) (node (lf 121509793800333) (lf 9445872513900345131196) (lf 17181925432) (lf 121509793800333)))) (node (node (node (lf 11476770955) (lf 794705) (lf 3482023) (lf 138004279394392)) (node (lf 12282355879) (lf 16980353237) (lf 3473789) (lf 1107963581578280974)) (node (lf 1499191) (lf 16577798375) (lf 138552693194836) (lf 7674737355146901635140)) (node (lf 17114325175) (lf 16577880243) (lf 116561118134336) (lf 17114325175))) (node (node (lf 2080497671) (lf 134704470319301) (lf 3490079) (lf 936825693675896844)) (node (lf 15771984011) (lf 15101321375) (lf 139648446742556) (lf 936856480001851414)) (node (lf 94905178124558540946620442) (lf 16040943819) (lf 7822239228152575868956) (lf 9003056050843736145988)) (node (lf 15436792007) (lf 2023543) (lf 138005084798996) (lf 15436792007))) (node (node (lf 253979) (lf 1108007568553951430) (lf 3350935) (lf 936825694213242892)) (node (lf 3154468903) (lf 1594336947366314084) (lf 138550008840236) (lf 936838887815708708)) (node (lf 4362575901) (lf 15906480301) (lf 139648446742556) (lf 140750776631366)) (node (lf 1679437) (lf 1024123) (lf 137999849816102) (lf 1679437))) (node (node (lf 1581213) (lf 9224371956932425629850) (lf 3539297) (lf 738668410120208398)) (node (lf 16308936883) (lf 15638241477) (lf 105565330604086) (lf 1062939679261392932)) (node (lf 16980091037) (lf 17248936173) (lf 112161729380396) (lf 140753058463832)) (node (lf 8707800064226900869260) (lf 14093884496544902398014) (lf 1130533261996294212) (lf 8707800064226900869260))))))
set_option maxRecDepth 524288 in
private def p13352 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2c0da4447888e03da246c2eb05c60eea135c1e908d209aa12ec31704b911160ec8340884f03ec0cd8134847709b412c420582ea1eca043c0870ece081418681bc840b021c3b3848d0daa081438786ab08521c72102c0870f961d9a043c0870ce21e0c0e5878b038e070c3bc874503e70bfc0f940878daa1e0c10280270e06035400580c50d421d1438e87030d56012c08684d5010e046c2228307084e06d411d8052840b1aac38e80a9015e1c3c3c58313040a10a424687668d4307440e186a10f1508f60a680d6801f003c025800304791a863e48766840b0c6c38e86d5063a1aaa0ffc1ff04e20812340c5230a4a11d6130851c86430c841278474846f08dc1cf804c8cff11dc166467d81f6045227bc0bd05d911f623e86ac893b0a6c1fa448b852e090a23dc2ff036511d612a870086431ac412686b2863b093c214424981b611d406d82490cfa06fc23d424981b606ec19082ff036a06cc14e80ad01b61274124831d0236091427b8273045e0b6c22f8680863b0c8418e868084931274245820b0dd61a8436c86f508fa092227bc21f041613dc35081110de511f612782510de911d623a81bf08fa1b940e786fc8cfb19f40e3867e8dbb0b1403b431d863a0e5c1e9836f09090476025811c8d03082c10686f0894b01bc042449d8dba071c370448b8d62071c356402583b6009223ec1d3039a1b9a23dc67f03a61a02061c0c3021604fa190c3210dd6072437e447588ea1bac0e086e488eb07340e386e28007109c001432183a6071c37641bf864206fa08ec01702390c6600b831888e70f7c3f1447187c61fb2034c05d00d101d602f807480d70174035406d80ba01b2039c05f00e50ffe1f083fe87db0f7c1f643ef87be0fba200c3e1080111be23e847a885711d42154469891611a220dc49d083504fe24e813e88bb129422e426b88e609aa22ec46f04d5106e238826a827f117409f40038836000a2dfc3e70b7d032e17c80ca8def018c3f543fb87c60fea36fc2b70fcd0136032804c87430f9c1d0440587ca1012204c3e50811102e1f2840a80df0184037434187d20d021fcc3e307f10fde1f183f687eb0f8c1fa407780c601da1fec3e307f91b6e0b6879e8d5f0f943f4445b85461eba0f9c1f3036510b60a8814d0265036e22d87cb0859035606a814501b5123612581ba88b71abc36d8015085a116c18986df0dee1234125825102721bea3d3c3270379120618184808df3066c3d346e983b6080222fc3250df110b6374845b03961bda1e1c3c308be10b23eec07101091be620183d28d470c043ff445b8df21f2422d4429802a10a224bc29d0489121e15687dc85bf0c5416f444f892e121a09ec125027a123a08ec12904aa0474227445b8dd21bdc36f845b0db61abc18d8017049e123621486a288b702b437c433b894a116c09f42df86760f0c16f848c847b012c11e800f00a512461cb83d28633048c2274249802a0c642144247848e09bc124448183f206ca0fbc1f703de09fa097c12d025e056222fc45f09210b7e24b848105bd123e18c848e8fff0e5c1f883b48ffb10c421c47fb817a056204ec31902520272227c31b0139026e071809a8897112c22747f984ea07ea12ec0e50135096e12d827304b912261168258890b0e5c18382ec8897117c242833482730cac0df4137826e052c09c44298096048c04e811d80b2112c2448428823704740a1811a8fef0b0c12c43bd854209121dcc3bd05ca0ee23fac30b012d1fce00e80348fe30e5c1db4493872e0c1c1db43db833604c2065c00b0196022a01cc01d00710f5e1f283e3083103661eb82e907b5029e19680a6816f011c05b801d01b1115e24984568fdf007401b45bf845e0e8224dc01d0089125605b8006891f049404e445981f6056222ac32905d9111e2478454884b17cc08685be883b126c20e8479059902361f3808c87331094221408d873209fa006c10d05ea0034046413d827a111c24a84588fdb0ec41fc47eb858601da3f4c2c5034a102a3f3c05f0322010403a47e5875a0e9c17647e382d60d141f747e188f611f423243fb85460fea3efc3e307f20fec1cb830105d91f7616784010483128c23b423f847e090413f47db859202123ecc00500891f5e08181588fab0a74100440d87ca10323e9c44109051f4618581b28883125c22047c9864206f2012c067004910de3e484368f9f0dac07747cd883e10f23e5c32f03791f2625284768f8f0a7412147c5865e029a212c48f084911ae252846a884f122421347c3872e0ed23e0c29903f91eee14d81790adb0f8c1fd421786d6085a236c43108f1107e20f846c8a6f1eec2b6807f0a6d1eee03d87ba8f7f0a8c10147bd82e21eca3ddc0790a99101e1f284068f7302d40754365816a0d9404880d28f6f108425047b5804e0d0c3d940f382a203ca3d9c0b501ad1ec60a280ea8f5f0f8c0be836707f91e7e1ef879e8f431e840d447ad88c610c624e84308f57023c0ba80d08f530e8c12247a781f61e9605a817502b11e8e02e829500d11e863cc84628f3f0a541f6479d860e06d2233c495088d108e21184668f3708b41224799893a126a3cbc4610f2b129421b4793895210fe23e843e894712942514791804e035a3c7c17501a510d625184a508c11086210843485a71374014851685a3017c157818700e509a6169826905a1) (q (ReplayFast.packedGroup 6 0x59403442b582be15f2032c1930569016e032805a8ddb0ab437682cc917305ac1f647b782d201aa2bec1690af9134615682af09a11e463db82908db31b6438081510f2122de19782ec916b091412183b3036502fe05f8340916709e41388244913f227c25446ed8dda11da458c2ad0e0522be0ba87ef01ad22b615383fc8afb05b42be48ab82ee216a2dfc0ff0b7d22a61ae887c914f057c03548a5846a03f228ac28505061452331c0c7018a198a2d0c2ff036915ce14382830b41138627084ed01ea144a2a7c289050a0a0c2a7456f8ade09842b945a98b5209842d248a382f21fac1fe4241855a09021ebc06108320f5c153827e9143088428b444785c2111a08bc3b3022d154e1438289050a154a2dfc3ab0b7d1f3e14382850a31155e14382890506155a263c2af0f9e01ca1dac3070769130626084c681fb03f402644d989ce03d426c489f88de0b3a44ec2670a390ba617482e10769130e3cc82908983130407a84c291370abc0c38437859e10dc03a47e3855e061c3f1489382320e5c425c8751095203e14f87e507f11fd60b684310f321c04407802711250ffe15083fe860b0c1404b41fb8fea025c18281fa873b0e7413f4107873e041a019c17b0065226616184888d57066c355412b82c20fba06fc0df0255225e0be8158912b024406a4005800a011a0d5c1710355224e1a180d491230f3c244471d8286035a253c19702e2129a099c1030265041604f819b0f71016e1f3810502b1015e3ca84a30e39000602d800100ad223e1df825a911b0a3c3db828c90731b6c41c4135820204d2445c14510f503c607880b09113067437b4885910a1a82443c0eb110b054435846db82da1b6a441c1010d6120ce43d87b28d571e5425186ab02a21c72253c0b5052a129c21c871c851f0594147805100d11ed623187a3830606a214ac16d052a10c43cc87a28e3b065438e418d831a20ca3d1c7010f6a0fba36dc4310f321e8c08886da876f0bf41db40b381660cea440c197035521fe207885090fb05e41d8829f07f9209e0ca88269023065440842eb86d600f407642e785d60b9c1ec487b893603ba43cc0a101d91fee1f487fa90ef03ec359483f87ce20fa355c4a30d5521d608a8309023120be04d811b01fe20ba439c2a306b60ff2438c29d03f521be19583d490bf066442f40c181820562436c35d102d206e0478175103521ae40f86af064a1f7a341c16d0f4519ce34181270ce521a6042886782ea00ca42ec19510b9219607d813090c70c7c1ea4857856606540c7805510ad217605a80e90f7200f41b5885d102121860cb885f882606aa42ec7930e8920b61ac882c90b70a84037485982c20fb240dc11506ba206a40ec35f01a9039e0cd8063103a056407386dc86f3068c1bc80eb065a20ea359c09f10390fee1ad83fa856b0ad435948578f2601ca355c6ab0561080e13782790405215607e86e690a71b74042485186ee1aba38ec7450e3a2042427c35f0fdd210e4138838806700cc421484d811e02c21dec22d07791e9603280fd0f49212e1da81189093010c003484781fe0e82422c7a501fe0bb2421c2a500dd210627b8158907f03fc0ac483d85ca0b841ec439d873a0bb2060c021018120ee16281a5081902e605c84448f43060c3d04839884606a241bc17b00661eca41ac08f10360452419c055056601ca418c27903f520be04982ec905b05d404a8817816a034a400c37106ea0bb2243c3e1090d1ec60cb87b08f3f067c3cf43ff845a090a04dc1770231004e009809a857305a440042b185720ffa0c7c18f05611c060b68816851b0a343804801852620021ffc19507fd1b663cc86d90db520ae0bc83b102311ac604f83da85630ac435848298532088c16d482785721e542518073024e0ffa412c2ad0599208e41082ed07ce03fc3d2482181420dd43dc400985520a2416640038036002400147b18f6206aa120c2cd04820ffa350c19b0d41207e16281a5081120760ce8130903705440a1808f01a52066077801d000d205e14a806a8cf3093433c481583460ddc20346dd834a1b720fac1ed03ea09fa409c3011011204615c80748f2f1e5c0d4480f852a0fba169c2d30975014e0d380848007000c029439984b206ea0f8c30303e100ae1cc802a901b11042418334901700a42694809867a11520f8c1f10365111e17383688887111c2214807855e1f8a402c1870351200e0328067000d11c614f817908e12006014806a86af0d2c1ab82ec8fff0284198433f87d20cfc13f47ed86aa0d2417647eb87520ebc17647e985d20b841dd47e784f209d412c47e380ea1f3e21b82cc88e70a9c23940f18612025a076c0f1029a03b23e6c09f026d1ebe208878b86ee1e2a3cfc3cf026910b621680ea8f17068c2054783846a01323bcc1730ad91d9e13782588e8b065415c84008e3b00f43e7447382fe15b2148c29108e51c3e1ac834d05d91c0e0c483fe8e03059c1d283ec8dcb05f437246fd811e045237dc30303691bce13c82008dcb0a6c37246f1860e06ca376c4a308011b9e118804c8dcb105436a46e382da0a541a183ee8dc308b412b46d98746046236ac35d0ad908563e6821483d315b41a181e88d670db420046b187820ffa036c163051600a4028806c8d5b0cac0de449f868a11cc014849f08d207a2355c3bf02691a8604f80e88ce3) (ReplayFast.packedGroup 6 0x5404e401b82f20eea005c1e50036002a1f4c091102d0ede24780c7088507de03082c1045a07dc1ff42fd82fe22b217dc2fd05f60fd21d0c2c1112109c6207827082a7068c0a94353854622ea05cc35301710e66416882281cf0f9407343698582055c204410382060e821a7c17f0693103c1fd42ff8c620b320afc3e3112d022e0d181588057057c17f400b801600ac045433d82fa21b219dc40f06ba11ca199c26500110c8e3b382da86330af418c4321857a1eba18ec13b063705843d083ec863310444144317850e2162175c81105d61d12188c28705990c3e1568400861b0a9c2f040e189460cec070840085ff04ec3fa87b484d7017c15b826a85e70c8423e86ea84d7075c1354131828204c2138c34904e2102c13682750ada05141a04271828205342b682710681090e1e5811282a70ddc20640cf819e05bc0a986fc819f090c0cb87a5016a05bc41f82f3019e1e3c04a88011031033e0cb816f05e6033c08d80b5107e0c0417a807b09350bd6077880901d10bce05a87aa84ef0874264425f909203ba121c16f02ab0554072811480e71e5c03940cb819610ba10ac0bd069d083617e87c284130aa400c415787960f14176414f8512209209ec367106d04e61568283083a0a3208ec15f0b3221ba089c2c1080904363cc87a907d9032e3ca86de8133085436f408990260cf41d3836880330a0c16640038d06000c3804017802e1a741058758802f08241068690801f0a1c15687ac801b032c00781130132003c065800d0746039417980170bae00643e586090622203430481c901ca175c18c8088802f00341d180e505e6072c0e987cb0baa005c30381f10c1a0e14307830f0272120c22088c2801b00342f783990be6074412f83070bd5003608681cb03a6074408e800d027a053c12f86210851053e18383010bfd04f630d83170c0504760e881cb023a097c09e83070f4e18d209ec7a70c0104761f483e708521844307830708a9003608681cb01ca0c3c3e585d50b7204e43e9800c821b188c08681138f9610a2086c0e50bae0bd41f483e7060e0bb42dd830d101a0032068c13b0f45032e00780e5066602c200ec3b90926090a00bc0190396005a00cc5ef021e188a00bc611021e17b2007c00f01ca0f9c0a48277029e0f8c0aa827b022a02b409880cb04b206fc00b83b70031005e13d827704b203940aa8149022a007406880170c1217242f1811d0c4903462e285df0bea04742f64017829e055409880d10b8e170c2e780170279034606885e70c260c6c18e40d1824e09442c5401d8b6e16d42d885c1002a04f200cc0e50032174c2ed81110b650066212810f022616da007c0e502920554086811501ca17640ab814902aa09ec2e5804d000e003c2d580d1018a1352007c0190c3e16f407285d9003a16bc008800f0bfa0bfc2408629018e1352086c0e50bb217c408685bc863303942eb80c70c3210a217fc0e502ae052406884810da9097618f83d281970f9c1f28862813302642f487cb0c4e18541f483e70396070c317860506460bfc17640998c4e17dc2e880990c2a0c642248441019502660a78155013204c412e809901ca09dc13d8259037e02c2065c0e50bba071c0e581c30c3a18bc30281f303e216b40658632916f0b841e9466782a2051408a41e78cce079c32f81e10c95079e0f281e70e55199e3b7866703c61cda447c15b027623123c9c0650f261b7a3f0c289104a1f8443747038946223c381436d86da1bb2437c15f068d067e0cf840a8f5b10741f746d582ae1b523c8c2c904491b5607280d28d9f05a4064806a8c8303940ab814901a517960d185e48c631f840d4462d843a0b3a315c16f10bd182e0be835d07ed17ee0be86d48bf30a7c20b835d0ef117961bb80ee88e3105c23845e182fe01ba2e6c2550d9d16663d6806884830624120458588f21e6414645838576095a247c2f9118d121614d82bb05b5112e33482550c810fc6062866687bb0b0413f437b8f220ae21a3c18903510b7613c88708027004c16e8346866b0c041f887f08653090c378824486270cac24242f186520dea12fc3e907ce22da12ec3e707ca21ba09cc2f106690396054813904be1ab40aa814f0262055c1f3827707ca09ec189825708520f7418581b3064a03ac1cc825d0bc2171c3078609024603940e985830c0e088c132858484bb072c0e485e30c32112c12e43998bde072c2f6425d802e0c6412e85cc84bf04e4054839904ee09ec12f831302aa053c0988429091e18242f685e10b8e184c09182510b310e6613b827b0731123e0e581c90bc617bc3128619002e123c225c2f1089510a621481c5039617ea214c60903a217e218bc1f10c6104e605780a90bca17c42e581390c160c6c30f831d0b7904e605780a90bca17c42e587a70c560c5c30f85bd0852092c12881390c592326192837a86270c4418985e08c4318340f886068c3318840f886188cbb088c1c283830076197433748c7818e022a335c66b038a072c325466b8c8e074432a465d8f4e088c01d83850cd6072c32e4645818e19123cdc3070f35231641287e10f45230e0638088913f0ab444f870291830aec370427384e60b6a3fcc2990ff20b6a3cdc2970f3522fe07d8118917b0a2425d444582e6105c1fd44078346101a1a7c34f088922ee1b083ad07f9085602082148afb))) (q (ReplayFast.packedGroup 6 0x50e264832d01d904c60a181308203040437344d1881e09c440f86af064a16620edc20103b6001a1b0c3610885132e0a5815101fe0bd2264c271102a1e2c13687de84ef103c2648276898b0a5c12244ab82ea16ba086c16d02190ae60b885ac8197032c15c44298526229a193c19b07cd033619387cb01d9012e06686668007012c001408b80c205ec045421d881e182c138881f0d5e0c943f54095843a02520eec0bb085102f604f817f0d4203b421580bd03b912560a881450231116626b82b90969115e0c7852c889b08941c84441844e1172215c37510f110a60cd845880e3103c0384419858216d2204c80b095d0ff615583fc83ef0f940fb43fd850a18b21fbc3590b8504ce0cd81328413098410442b182fa0ac21aec0010a4501ce0c3807286030ab438140898602022215ac17d06ba0ff213bc40f04e205e413b87eb04de0fdc1aa87ed02ae211a13bc1790fd60fe20eec80f0fca0dfc17e40958322025205fc21d0a1500c60ee80be804b0ad40354001800205c40188881000200c413b807b081202d40cb887b093605c40cb802484ef000420b87cf0062104c03d84d1032e02d403f852904ee0b3c23b8057099909de2148277094e12ea198c33109950d963cc83648063000403d8031000205c442f43dd808213a21eac6df09d10d9637184568663131414784aa85ef0bdc12d405b86720bb2012c0b506ca200402d802486270f941ee430982a2013424a42f784660f52161c28705121572110c0a30661040e119810282bf1f2c3568136823f09bc13685c50475040e1e481028173001437b40b78f8a029c12d409580820d42000c0010a1d01c6160878a80cb09bc4184031899a1704294400180ca0b24042800102be005645282c300ed00061108095059201941848001077e22f444e83128003088404a82c900ca057c184808500e2092c3f3825b113a1f2c018870d0f121b4409480010856113400a40318832116c1d7835f016e011c0da80310f7d02de4528024812b0b24032815f0442021424182f7023e05d405b86af06de02540ab40b785ee047c0ba80b9012b025405b42218592019404282c3044208b412b86ad0911100e0ba883484431e44110889d11421dd2189c2410a5108861648065010a22f444e83130832100c1df82410a42146c11081ad03621caa201c35d04b61e9c3e4838e862722740328483023e06c43f781e70a2d044e0ab81128173100c05c4309853a08b4042806305860c2411687f70f8e125c189844088870a8c45140b98172055a0afc21f00ca0b243ee84cd09f2019425d844302be2274134847908620a3c28e4443917a0aac167847908860f3e11685c6867f0b041e7415f80c60d7414f817d0bf60ff4207815f067d163e14482830aa9057e0be81a102be0ac43f786f68b1b163c2d3828f0ac1157e2c6855f0b49171e16187f70b8b1ab412b455185120a142a845c386720e3a2dbc51d0acb0a3c25d455f851e157a246c8590a0d058623c847f0846058218dc31b0a4111262b2851c888710c43cc8567097a147c14784fa886f2234293439b896a0a3c278431b897e13f4446852a847b050411e4025804a00c4003406580ca00cc221406580ca0c6c22482ab06760e54246889d05990c6e032807902f60c6c43385150736227421b44e58dbe139218dc06506760e5418d408b87ca02d4045448d8b6e11e218dc5050a1e147427c831b0a4d10de28784cd06d313a402087e286a30abc21b42f784b61e9c41d42df86a2123417e412b811e1e3a08fc1a5069a0d640ab836906fe20ea032c5290066110c44e80330a2a143c09580790b86047c28282df09d2145441284770946019208fc825023e0bdc27c815b0b79170e40d812a8b831e4c27445bd831211dc421847e825700cc22180330f9e092c44e807909a20b3423b847908fe1e6421184cd0a52128c3a2850f0256149a11dc26f047516de3cc85270acf13e4146851c8acb149c1d284f888870ffc37883bc804b00940034395850e0a0c28f4077834201da19fc3e3058608b444c8441074e09fc19583d50fca22240ee804686130cfc05c4025892a0092068c15b01a10bde2b2888f0acd0b7e0bd8061016a066c1f3835d067a0bf418483ba85630d743d9412b89460ac418b812b08860e5417b882705bd0f2e1ae82fc863704ec1d2831a873702d416081a306ee054c1e283cb0b6d04ce04f813282bf116c19e8309016a018c0d0815f10420e6c40080b905d916ee1b1835105d905860b086db100916e60b2806a8b6f1c3c41945b588261e2a102c377034602d443d820488af10c436c43e787ce1f5a12fc1a100c60d7c0ba80b5105a20fc32088010f4a097a21dc2d90e7504be05a81a100c60f94162815306ee0de40ac87b9073e04bc1ec413f852a11e206fc439087604fc22b80de8b67200407745b181f61ac22d7c0b503361be442e883f0c82029438745ad882e22022d5c40f0bf5166614f87e507e909c61b782708b1708b41628258805f00bc00344d58dba008c424804689930dcc121448f87c607dc18643cf879e054a241c1a50ded11f60ec82ec88e70aec244444981f61e7a221c1611009110616186e080ef212403b4429843a1462212c101000d10760cd840d813e221a204c35f0f791006128824d0d710fb601e889a81e7052c079409d8d721af412686ba802b) (q (ReplayFast.packedGroup 6 0x1412072c01109f102ce00880b30862118c07280e981a21422072c01109f902ce14784fc813712b407a84ae81270efc3e640858a9a063c29e4039831e10d4068401589ee0d02008c0110212005413b4011821200540088265010a00e400a84e901260a1c26f80f50a21021608480150022099403f88bd012501be07a8538807300e400a8053810a13a201cc4710212005410e806f0982042400a821d00a600e4037c01509d201bc042c3cd0a1d01be0848085034e01bc2038556810b026c0428109002a0874260409b8212005410e808500a600e2042c109002a00441258459010a005427480930506026c07a850c8137110c049c015032213a2042c07f010a11142a74085821201be00a84e90022014c03f824b07b20642029c109002a08742668109002a13a4008828904960b243408190807301fc299401586f200e40298523002a01bc143852680df0abc021c265059900560428187002a014c291804300de05dc01c82af08ee11e43ca8799031a01d401e842b0166179406c85bf01d2052c04d83a3062e141a042c38b0029014e02180e5002b00541648053002a0b2404280390286148c1d98093050e0a242b085b110ae150a049c3b3032e05bc01c81430a46048426e82af00860b3c10c81170932149c45c816b07460fbc08d8119092a0d0c04980ff10020e3c05580ea822f1e5408b85b1031a166a0a1c0150592021401c82c3008608b426e8143028a126445c83a30236091c24b87d0828b0ecc02181170a51050e01c85268243137423b84790f2a1e640908523031a16c42c9803900860ecc08b81430072010c0b783b3022e14ac45c83a3117e1422090c47709ba00e40218015059202141d981170242050e143852a8243010c11684790f3211dc01c83b3022e14ac14888b90746125c28d4117832e05bc251879500ae0bac05080b281cb0a8411681f7116901be0bb806f01ca19f2059c1170756125201cc04302f222ac1d883db105612540a580ff06ca00e42d940718ad215e40c7857480df05dc44181dd000d010e1bc816900e205dc00a82c900fe010c140806f0a2a0e540bb834906b60fec43982a307520e140f582c7042a0f5c45182390fb210aa021c16900e2148c0bb801505c6048405982a5008601bc0d18377069221ec0a8849511260e8c213814304c216520a1c2af059a11e43cc848c816701c422c80b300861374038852305c604840c382af059a051423c85010986141a059c16902ee0054059804380e205a429182e302420abc0bb82ab059a11dc251804308da1422090c18700aa116426340b3861a126c0a1407180e20a0c28e4071913a16c426e82e302ba061c15782cd0fc6131c17f803d00e2141423b818700be048422a85270bca0f7c05940718b620574038850508ab16f429444438506136a203c07f0ae507de4528177054a07da1edc09302350b8e1c581688557005429185b105c505a60bc816882870ddc2078143080d05a626e801507b614cc22a889d0aae05a4155844288ab0f6c00a857687b712ec44e8557055e0b3423c8799086205a41ed852688870b3423c84310f320f6e36783ee828b03ec403803d084e17940a2889287b311f42ad43b382de21820bcc179002a16b43ed438b80fe143a1bcc015099901ce02a807285c716a42b7826110ae165211bc8570a09077603381dc8087066c07d842707b6029445f867d10ea0e5c07288031081005603c82e300f60b24429887f002a0b8c021836910ee20f44248443046e1f0c1ec849506f10da6162815285c701e443b82e285eb165c0c785a685c70b8c0d08369002a036417a88550b7e046c22a80930716001a1b4c1a106d20ecc1d584550716110e42a8006871702ec2d9436985c6005417ac2ab0a46155c1c542e382f20b8c07d83db014a0da2171c0150a46036415482e305ea16621c5c4590b010bd60d0887d0b7e20ac1aa845502a20bd2171c1790aaa21cc171835b05460ea4400838b042a06ec3ff84428b3311642a78581859a11dc251852908db063c282445985921a021b0c4590a150b8e17082e306c1115642a8848875f1dd4365824f0ea50dc613786f281d310ac0bb811701d203bc1b88455076620ba1b6c6c704aa1d2208bc151022e13da151c17906b621cc15183af0752200410a838f066e228a034c169051201a21b4c1a100c61fec3f5811885ef0bdc12b401189d209dc008862b0f2614a213bc21d09990046291827709d2004404ac28501290046287801106ba13620c8c1910082201a001c16d055e201c26382cd08da000a13bc21d00021302008c0110a4507de017806e8023143c00884e903ee0d742c041f789d20044287827703ee0d741b48041043e226a1b4c28705120db20fbc27703ee22741ca836884ef0d7413b85818f2603d42c045638f26168a2aec1910082087c1a841f783ee22aa008c21d09d215ac1ae80f50ac5000e008800300d115560bc83fa860b0c14058453b88f2082208bc093022d087610e84d780f6143a23ec2610aa90f061e0850486cb05e41b2436d81ea14ea1b2c3b110e5087627484f906ca0f340008079117a061410e88a9059214a4340836c86cb01e42938365079b03d426e436582ea0d7425d836508f20cca1e3c41306ee1ec21b1c3cd078e0d5c0ff87d5035e11f20acc18102b10bf61b183ad05f9132614f83a70569) (ReplayFast.packedGroup 6 0x12fc03bc077051d02e603d805e816701e402fc4cd00be13a204fc5f90009017e3c9804280ab000c14482830ab1010e29480038006010c008817500020154097821c80ab010c008805f02ea0f94164805503460ddc102882d016a1ee41a6887b10062114196815304da129202ac0430022017c164886900a9010e27c80038006010c01985230a3a01dc2db408b8a92167c002828f06ba01de218853a808701e40214003800a000c14f85aa80870014001833b00be1f6a019c001000900761cd850c8007001429381670002148c04d80330006010c0bd807901160aa428e84cd10b6007401684250a09010e0bd8079016a068c02f80010a46026c2cf885b06ee21ea001c09f0066149c00280010a46026c25d851d0006133416280190112060c282810100ed006615480188007026c0014033806601e404f8527000a000429182a9050e12ec27481850112010a019c005016600cc02a40b3813e149c00280010a46026c26680030975027e02f850e812b0d74002405f882606640d5800480ab133427480950a2d00860c6805500be056c09d80f90041000e0c3828904ca0ccc0b08002813311e423f80890862108c14780d10b2d01fe085807e8113059423c883908fd00961568289004901fe0c983e101c101d614e81da80e7066c2164053856e0262010c18b01bd001626e807300ea0a241578053000a01fc010821f0aba0b3c27483c708ee106404f87950a460634282402186f60abc28b8529053a008203fc527000a014c00882c902e6105c222829f07f21de41d387ed066e03c4044844c80eb001403f84ba80b3198c06d4021843e0082029c4dd0a3a001403f80530022016427c828d094210842b2406d8f92096a02cc4fb086e12f2029c00500fe039400284450a2e12ec036843108f20ff201fc537027214d201ec53708ae14c2017c02f01921912017c3f10dfd009602b867e800b143c039802f050a0014012846508de0ff2012c02511420fb2017c517000b143c26e800500a6004401e802f0582123c1de822d07fe124c12c402f80e600bc2918265043e09a201ec00500e6014c008802f007a0d3c1ca852709f214742b383a509320c743ca8505067e0f5201ec459055e0b341a78394805f061c157847708fe1e542118075007a0092002c073000a0a1c157802f00b2087c167402f855e148c01f801984ca0c42002c07300a6001400c802f08c2149c186849b004b004427c80d1004900be2948187055e1e54251830100ea0c3c01e836b0f96149c1ea830d01e61e0c017405982ba11dc22a8795094603d429483010f96057c17584e2804b141444280b2803301cc2918053004a006201fc0b908ed0096294803f087e12a42368025016500fe157818700ea00f442b852707aa02f4282401980e602fc125803f055e147444e8018807f057423b84550a52147415781870f2a01d4251830f041e22c418a805f07c200fc168828308ba08ac11483c300b102fe29180bf017303d405c40bf88ee082428e40b9894614a423686ab09d1026e2c2820880e7001426640698282222a029c0050fb5011e2a1828d0a7d00963a2836b083900860ca83e10512017424382cf06a211dc23c820f0882043200ec13b00e5001603d8079003a01a40d283e50136018c008800509060e8411680b90b16135408380470626008414f8158800b00740028025016602fa012c523000a014c00e82a90aa60b3c23c84310976145c1b083cd08120092029c069058a0f9404d8063053e09c420784d10d5e207c43583f306aa0dcc459839c803b01e404d83cf00d20ddc16281530136001400e801103020694029883d01ce054409680ea80a71fc40d98246803b21fc034400580f6026c03c83cf00d206941f2809b00c6004408e818100a60864090801d0dba001406087f306c50076008809b00d20474029812104320a7416288510286124c19a82dd00390486029821900d2026c14e881f10760da41bf86dd000a1fcc0ed40538242014a060c2e7020e0302090c0690242004408e88bd0a460aa404d829d058a214425d82cf08f210c401280270286007424983350405050e14e8245046201da090c8bd00d2148c154809b053a0b141f28063103e20ec1b9836f06fe0e1425d805d04ca06e430b82cb0e921dcc23c82530836075413f8871045e06bc176411d80d2026c1ad84d080d3026c03483cf0a4501a603c8068822f1524061c0390a8101a626e821f00d1024e28880390a0d01a608b807b117a0aa400882cf08ee11e423f84a30862108c0c780930976017403487b70a1e058c1f0818901860d1a049c8bd043a13c42778093113d045e03d88bd002213f410f851305520b3c23b811708d6142407a819d09da1acc04f888502a200f40db821701d5045e23b847f0946108c0c780d10a2503fe3648773049e1d4204dc0790a3a01ec287809b01670f34274409b8976026c05980e5051e10c423180d1067e141204dc0110a46082423c8431013601ec1cd409b8a46082423c843101fe0874147809a81ff148c10484790f3210c4059801101fe0a3c27c40ff89620a3443f84bc8167147426b84bb00ba0a0c059821d051e10bc21884a308f2082429180ff07c20ab40c488b1059e0c3c1df87f7044e081c22e40ff834e1382059c4bb016614a4141826701260902059c28301660394028811d0276)))) (q (q (ReplayFast.packedGroup 6 0x71c34940b383a6072c34740a58d2e1a440e4869a813f027c3458691038a1a6a04fc09f0d120744349409f8386072c346409d8c6e18e40e8863a8023192433081d10cbd003e0078010806b02ec05a8034802310743e680110d61026e328865b038619a203bc05f0b0500b604e802d0e26095438d402d849e00b2039c07300ed020e04180008133145c26e83450a4d02563a681c30e5d01ce03985cd0f09024e137823b0d5a160a048c6530cbe093c31f408b8cb6094431e4085810a06c2044c08901161cc40e187708117071c0e0873881131d6c39381cd0e9d021614b832880ff1cfc0e6877a80f7016401781c700c501ce127824d0dad0096012807280f305240aa404780f2011c33d81230d0d011e092804680f319cc342401b8ada006c1fa4025804a1b3412a877c80ef1da43ad86c504b609442914013818e0be407180f708a611442278467002501ce361875504a21d8a038c3dd0999018e0318643018e1962031c0c501921bba030c70f0479017e137827280bb0aec191405383ae014a02dc1b30f3606c202bc0270479015620a8484808f04a433a4043819a06f201fc2e5116d00f619b805a807315ac2b1858880671c1c38582550d6900b62008714804b093412786d2803b0d6444a40198256213c3d5400387c2000a008c39f06ea0f4a007c37703461032004c081000300042924005878214a2001c28b04d50006001806300ba06840008011016a097c0168175107e20b440080ef115e0d341cc40038002004402e80cf00e5000627c80030002017400280330086149c253807b0999000e019800100860254293803d0031000603c80010086143c04a80390a0900060008095000a017423a829f056a132408283ad10010006007801d00ba000c0028095000202d401f800908ee128c0238055032e009402b807080ab025401f800908ee128c023818f08f2015436d87e109fd015604a8093008f00fc04a800908ee128c3ca80050002000c02380250b3a06340384047807e0254004847f0846000c0748512807f0254154805d000a02d4016803f00aa065c0238287059a11dc2518057031e01ec2964055807e0254154802d00aa0a1c16684770946063c25940558a9600e42a1403f812a0aa401680030a8a158414382cd08ee11fc3ca8423031a034429b402580ba0d740b8813f0011007601f805d0336003c0028095016a05c403d801d001211e414a8055004a133a02ac0030a55007602e807b012a0aa4016801d008e0a1c16684770d5614ca023c02d097900fe021800f00660254004803d8a1e06240448526806700b425d400f801e027c01e803f00ba001404a8033012a00b408b4033851200ca01fc00502fa003c02e803f08b60d4c1d38801020900fe002803d01220624016805d0aa2017a01ec01d00ba001414480950067002423c84310b72009c158401d805a000c25f400f805a0174001801d0aae00f401982ad059a11dc23c847f094610c4211803f02ca02542dc828f031e009c17a8005001e1b6c1a1886f0f7a164201fc02d003a155c01982ad059a11e43cc8477094600f4023818f012900f6016801d0aae00cc15682cd08f210c401e828f00ba001402a807f007d015602e8005016a00b42ab82ad059a11e40cd8171004a0a5403d8570807f00b4045403d80660074016855700ba001403f802d0aae0ab4166847700ba00f42a386ab00f614ba01ec02d00ba000c09c854b0d5601ec01f4033803a00b4001831a803b007402a8033012a00b402e803d00ee0a24030814e80ef00e4016805d0a7e0a0c104806188f210c404d403d80ba00f41448077001211dc23c84a30862063c2dc8591004e0184002403d810a00f423b4085805a08242228546807b017400280b5049600b400184a3010a065c02b807b007900ce04a805500660014016858f00ba01fe0c4805f80be1bb2019c02d00ba00741258033011501ce01687da80ab0254016805505520b3423c84310006157a019c1730006001422d83670fd20fa4248813307750076016805d0066153c039852305520b3423b8479094610c43cc807f031e001400e81890dda0dac0828099008d007602e8073005a153c019852305520b3423c843100fe001405a84770946063c3cc8003003a065c0528171008e015c14a807180f601c200ec02d00390296218807f005a0174355807b066101fe0168003017e1632039c02d0a9e017403f82ad059a11e421880950122062412086ed077e0dac039809b800a0ac401385b9018501ce02e8073014a066c002813502fa02d440183e70b76206406b4091800a017415c850e80ff00b405e809480f3001415c805c80c30d9c3de405f86d60412016c02d012a0174002807900c2010c26684f910ae12ac282402d80be001403c8095099a05ec02188570a0a01fc42d8101005a001a03fc51d0136149a02fc05f07c6018402e8005012a04f4021807f08ee024445484f8812311d428a882480ff0174251846d0df213e202fc09500be010c02e800500f20bf41e583a71002041411b84cc80bf025402181090a3a082423b84a302fe0a9c030805d000a0ad416f80b5067a1fa42368091064e0bb202ec4e9017202cc287805f043a010c002835d117a0ab425d805d04ca209202ec05d02b6064c23b847908fe10c4211857d00fe06a205fc00307d60c6a05ec0030a42) (q (ReplayFast.packedGroup 6 0x6dc03087488053086c28b401f838e0734008851703ca02541c38728802300440374017804602b401583810002148c00f81b700fa126c0768029002e1d22015c023015a024c06380df019603441be849b0a46007c07681b70ebe00a60e680710d1d008e04981ff03fa0e1c13a80c6803f148c00f8029070e07fc03e849b00461cac105868a80531cec011c1c7049e1afa00fc01f0e520e1c03280ee803f1c84030852280371adc1278708802b0bb440080148033035401740118022074c03f40118022071c0e687228023020439640038046007c3b281d10ebd0006000801b01a2038c06480e5000606d41708046800700e400080d100ca01ac12b40018022030c00d80d100060ce419b8389070606f400082f7000e00c4089400380060044061805b0036002403e801901ae00ec068804101c200a41c6878b060a0284029401980060044061805b00ba0ee422487870e8e07443c64003802200240018018803f07140e1877e8033016c02e80c301e6007c00c40238e52039c0e587408033100c16980e10719000e28b88a5000e01e400880bf00b6017400d800900fa03441a18389003200ec1698029099a0b4c01d82190042000c021809c8007019c011827f044e1474001852880530124038809c80330d64025808f02ea00644268115099602da00fc0af0236083403640118072016c02e80090a2e004402a801f03ce00ec20183b908921ce40f08780803f015428b803900ba073400f83b908921d0c01486a6803f00e403b84030076007a008c03900ba006c00480110e221a9435f872f0a3a12ec282804f0246049c38287330152029c06d80dd076d00a628e84bb0132014420184f8803f07340e9873d03ca1932008c009035a12e40ef81b10072007c01d84db00b200a40578010803f006c2818009007200ac06a801f006d00ae057808f09ea00ac09d80830a1900ae38c81d10e2d007e00f8009097200e407b80d309ea05c40be850d0056147a040c1c30e9501fe03781cb03a21c7a03bc7c900fe033403b407f8036034412d831f05ed01ae06886ad04b1017611680ee8073034401c811f018d00e601c80d100360334023c1bd05ed00e607c805500fa020c068801b010212243f3805d04b603341c3832f05d201ac224884d088e03ac24d842b007201c4023857b01ea161a035c06b00fe074c0e78738810303e402a832b063e0cb4078808104f20ba4044844900fa213422380eb093610ac038809e81f31bec072c0810d5a039207bc03b003e1e3a037c06f0e561c840e4873480df01bc3a481c50ed901be0e081cf0ea9000603780008083010400040c181820002079c7bb000101de03b800081e3160c0004085810a0002077c48b000103ae3e0800081d31314000405f80be000202dc05b0001015602a800080bb017400040e788760002072c4730001038e18c800081c3197400040df8ff2000206bc6e50001034615d8000819f0a5c00040cd88220002065c2bf000101f603e80008193088c00040c785b60002061c2d9000102fe16b800081770b54000409385320002005c65b05de0c2c18186f500c6002c043406f846a160a035c7770e6207443b8402f805e079c2bf401b8002006c16c806a8037024c00d810300020aec037815f04b60f44414805b017611243c3876b03861d1a05dc7ed093901ae035800100ba1ab403b409382be0206460800080d7057c00d8103000223042c1806f046a001c20a803d00d611243a7877103961dda035c06b01020724224877a81031c4c354875b022213e2035c1d3038e11243b0403d87020e1c018803c8037000415d801b08e61ab4370401b8036000420a801b00020b6415d800d07720ba40de806b0b06096c0a3817504f208cc35180bb012a019404c401b80020aec04982db02be096c46083c90186020417d83890035020615d88290186057c460808103621b9401d8041017d030e15d815f04ae09f413d827904b60f24460808101260b6c10680bb077203ec425822302ea00ec16980bf8cd619ba037c8bf02360504054886480d703ec035867d05b202a409b8055112501ae15d815f0dc10186131851c80af035426e40538f960bda021c03b044a197402982d90085014e05680ec8087010c1c681f100a619ac32b40538422193c0e2866c80831b9416940218042009e190800080430004040808300020af411184110432014c1b5840b080a067c0a0814d004201bc37284e900ae139425a8511087210f4149816d0862107c0358041004e148c12183c500c1015e2748001057a1044029836b033e141400082bd082210140cf840b0282088c041814d004201bc10c80bf0a46090c1e2870f0dbe10e421884bb00ae10a205fc18d017b10f420f8041856601040eb80be80df020c000822308220864061806f095e1024269829303ae229c05e843309d611a414d81e8818713943fe836080df01bc06584dc8043142c27384b70a021b7c21c843109b2142c372851907be1c04013801d01ae1eac1a684f302ae0084291405389d2000410c822300a6145a051c35701460c12060c2990dd102560608095039a071c39240c18ede1cdc0e08756817f06dc10940bd8526127a05dc23f076902e607f836d04a2093436040b5816a02e412882550d2102e633c8676816b1a5434f824f0cf502ce32981cb0cc1029605280b30d32) (ReplayFast.packedGroup 4 0xb4a00cc07b00ad005e00a80110002148c00980af08f61684071804d05e6031440e84dc802b004c00b80af015a005200bc02b0166071c0e98656802b00440008523002602c423d85a101c6024402680150896195200ac1c7011500460008013037600440578015007200c40e381cd0c8d00560098011004600042918009002a0b4c06a8387075d00560088023003e006428b838703c61cea009c0010012012c009801100fa126c2918015007606cc3e8808505ca0c1c124811b00be0fdc22f801700e50056009804b0022010403e8029093612040f78011035e200c052807d005a01c400a839301760232016c0a501d208bc038801588560052014c0010096004c00885230f3a06d40d8867105ca0b8407183d3003701cc179811b002f00b408784f88027012c00985a1002e004c02580010052148a009c009002600dc23d80ef00be08bc01e40138002038c00d804d0025006e02581f9002d004e000804b00fa126c07181df015a04dc29180b5000a021c05782490026006c019404d8092097201ac0ed00d200d405580d2809700040dd4049845e0e5c074404781aa018c26e4043910a2324021402b8056197a021c88505e204da020c0cf012606c201cc65f0c96070432a40318ca6070c324402f86121c74026402b8caa072433240298052))) (q (ReplayFast.packedGroup 3 0x148c00b8015003a002c00380010a46002c40180b901760e3c01281c903a61d7400680e306060d2c37d81f5045e0bb411080048017009405c81c903a61d7a003c013002a0074049807d01c6005c00880010a460dfc1b880c10402011400381d9004a02e405a804301fa00bc0e480050016025c00c401d802200540718001007e06d400a80170026038c00080d9020201d41af834b002207b40d780931006003400e80a903f603ec02482ed064a0e4400f81310231007e05d823e803b005400b80e30002007408d8491065a02c200ec015002e004c071800101b2040403a835f0092028a00ac011002a002400981b3003a) (q (ReplayFast.packedGroup 2 0xf52002c00300fa001c1c1838900120324005800505a6035411e80ab0f71001600380c9000200240018389070606fc03e800b004e003c06c80050135002e01d849b0069000e00081bb0002148c003800b0186000a005c00b0002001c06487d103660c1c01f801a801701f400380210999001e02580110002) (ReplayFast.packedGroup 1 0x8523000e000c064800507121f440f98001037e06dc023400580fa001c0648219000a13a428b84cd017a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13352 : (runProg 6 (evenMask 217) (s13352,get4 s13352 0) p13352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h68 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u68 Z596 68) 76) 80)
  have u74 := (R u80 (R u76 (R u68 Z602 68) 76) 80)
  have u92 := (R u80 (R u76 (R u68 Z608 68) 76) 80)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u36 := (R (R (R (R (R Z4865 u8 8) u60 60) u72 72) u100 100) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s13352 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1974,(R Z3235 u64 64),Z6556⟩,⟨(R u80 (R u76 Z816 76) 80),Z2329,Z3767,Z7089⟩,⟨(R u93 Z1292 93),(R u113 Z2553 113),(R (R Z4840 u8 8) u72 72),(R Z7550 u108 108)⟩,⟨Z1552,(R u120 Z2871 120),(R (R Z5507 u60 60) u124 124),(R Z7824 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),(R u36 Z2041 36),Z3337,(R Z6636 u108 108)⟩,⟨(R u84 Z969 84),(R u109 Z2362 109),Z3878,(R Z7206 u74 74)⟩,⟨Z1363,(R u113 Z2604 113),(R (R Z4888 u8 8) u72 72),(R Z7734 u108 108)⟩,⟨(R u93 Z1593 93),Z2942,Z5736,(R u93 Z1593 93)⟩⟩,⟨⟨(R u39 Z320 39),Z2179,Z3489,(R (R Z6925 u75 75) u108 108)⟩,⟨(R Z1091 u81 81),(R u109 Z2420 109),(R (R Z4769 u8 8) u72 72),(R Z7362 u75 75)⟩,⟨(R u93 Z1484 93),Z2731,(R (R Z5135 u60 60) u124 124),(R Z7758 u64 64)⟩,⟨(R u36 Z1819 36),Z3018,(R Z6228 u74 74),(R u36 Z1819 36)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z2243,Z3614,Z7010⟩,⟨(R u24 Z1152 24),(R u113 Z2506 113),(R (R Z4812 u8 8) u72 72),(R (R Z7515 u92 92) u108 108)⟩,⟨(R u29 Z1504 29),Z2777,Z5192,Z7784⟩,⟨Z1936,(R u45 (R u29 Z3121 29) 45),Z6416,Z1936⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u39 Z1983 39),Z3260,(R Z6576 u108 108)⟩,⟨(R (R Z905 u17 17) u20 20),(R u45 Z2333 45),Z3823,Z7128⟩,⟨Z1307,(R u113 Z2557 113),(R (R Z4848 u8 8) u72 72),Z7603⟩,⟨(R u29 Z1557 29),(R u120 Z2878 120),(R (R Z5539 u60 60) u124 124),(R (R Z7832 u64 64) u108 108)⟩⟩,⟨⟨Z267,(R u45 Z2089 45),Z3427,Z6656⟩,⟨(R u84 (R u68 Z1018 68) 84),(R u45 Z2383 45),Z3885,(R (R Z7258 u74 74) u108 108)⟩,⟨Z1380,(R u113 Z2614 113),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R Z7740 u64 64)⟩,⟨(R (R Z1629 u16 16) u64 64),Z2979,(R (R Z5861 u60 60) u124 124),(R (R Z1629 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),(R (R Z2188 u74 74) u108 108),Z3500,Z6993⟩,⟨(R u24 Z1111 24),Z2435,(R (R Z4775 u8 8) u72 72),(R Z7375 u75 75)⟩,⟨(R u93 Z1488 93),(R u120 Z2762 120),(R (R Z5145 u60 60) u124 124),(R Z7769 u108 108)⟩,⟨(R u36 Z1824 36),Z3041,(R (R Z6268 u75 75) u108 108),(R u36 Z1824 36)⟩⟩,⟨⟨(R Z694 u16 16),(R u45 Z2297 45),Z3675,(R Z7020 u108 108)⟩,⟨(R Z1195 u88 88),(R u113 Z2512 113),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z7531⟩,⟨(R u29 Z1508 29),Z2785,Z5256,Z7794⟩,⟨Z1948,(R u109 (R u93 Z3151 93) 109),(R Z6448 u64 64),Z1948⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z1996 39),(R u120 Z3298 120),Z6592⟩,⟨(R u84 Z922 84),(R u45 Z2337 45),Z3857,(R Z7138 u108 108)⟩,⟨Z1323,(R u49 Z2578 49),(R (R Z4857 u8 8) u72 72),(R Z7689 u92 92)⟩,⟨(R u29 Z1567 29),(R u120 (R Z2891 u88 88) 120),Z5656,(R u29 Z1567 29)⟩⟩,⟨⟨Z283,(R u109 Z2116 109),Z3452,Z6680⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R u45 Z2394 45),(R (R Z4755 u8 8) u72 72),(R (R Z7313 u75 75) u108 108)⟩,⟨(R (R Z1407 u75 75) u92 92),Z2626,Z5067,Z7745⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z2991,(R (R Z6172 u74 74) u75 75),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩,⟨⟨Z478,Z2199,Z3545,Z6999⟩,⟨(R Z1142 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z4783 u8 8) u72 72),(R (R (R Z7382 u64 64) u75 75) u108 108)⟩,⟨(R u93 Z1493 93),Z2769,(R (R Z5162 u60 60) u124 124),Z7774⟩,⟨(R u36 Z1832 36),Z3045,(R (R Z6292 u64 64) u75 75),(R u36 Z1832 36)⟩⟩,⟨⟨Z724,(R u109 Z2315 109),Z3735,Z7029⟩,⟨(R Z1199 u88 88),(R u49 Z2523 49),(R (R Z4827 u8 8) u72 72),Z7535⟩,⟨(R u93 Z1528 93),(R u120 Z2817 120),Z5296,(R Z7800 u108 108)⟩,⟨Z1962,Z3195,(R Z6512 u92 92),Z1962⟩⟩⟩,⟨⟨⟨Z194,Z2030,(R Z3313 u124 124),(R Z6604 u108 108)⟩,⟨Z936,(R u109 Z2357 109),Z3873,Z7146⟩,⟨(R (R Z1356 u74 74) u92 92),(R u49 Z2590 49),(R (R Z4874 u8 8) u72 72),(R Z7706 u92 92)⟩,⟨(R u93 Z1583 93),(R u113 Z2927 113),(R (R Z5695 u60 60) u124 124),(R u93 Z1583 93)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z2133 u97 97),Z3462,(R Z6894 u108 108)⟩,⟨(R u93 Z1077 93),(R u45 Z2398 45),(R (R Z4761 u8 8) u72 72),(R (R Z7344 u75 75) u92 92)⟩,⟨(R (R Z1411 u75 75) u92 92),(R u120 (R u84 Z2667 84) 120),(R (R Z5099 u60 60) u124 124),(R Z7751 u108 108)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z2995 u124 124),(R Z6200 u74 74),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z2238 u75 75) u108 108),Z3581,Z7004⟩,⟨Z1146,(R u80 Z2481 80),(R (R Z4804 u8 8) u72 72),Z7492⟩,⟨(R u93 Z1499 93),(R u120 Z2773 120),Z5177,(R Z7778 u108 108)⟩,⟨(R u109 Z1905 109),(R Z3049 u124 124),Z6380,(R u109 Z1905 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R u109 Z2322 109),Z3759,(R (R Z7061 u75 75) u108 108)⟩,⟨(R u29 Z1255 29),(R u49 Z2529 49),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z7540⟩,⟨(R u93 Z1533 93),Z2831,Z5312,Z7810⟩,⟨Z1969,Z3207,Z6536,Z1969⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1975,Z3242,Z6560⟩,⟨(R u80 (R u76 Z822 76) 80),(R u45 Z2330 45),Z3794,(R Z7096 u92 92)⟩,⟨(R u93 Z1293 93),(R u113 Z2554 113),(R (R Z4842 u8 8) u72 72),Z7559⟩,⟨(R u29 Z1554 29),(R u120 Z2872 120),Z5526,(R Z7825 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),(R u120 Z2070 120),Z3339,(R Z6644 u108 108)⟩,⟨(R u84 Z971 84),(R u109 Z2363 109),Z3880,(R Z7207 u74 74)⟩,⟨Z1368,(R u113 Z2605 113),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z7735⟩,⟨(R u93 Z1594 93),Z2946,(R (R Z5751 u60 60) u124 124),(R u93 Z1594 93)⟩⟩,⟨⟨Z340,(R (R Z2184 u74 74) u108 108),Z3491,Z6950⟩,⟨(R u24 Z1098 24),(R u109 Z2421 109),(R (R Z4770 u8 8) u72 72),(R Z7364 u75 75)⟩,⟨(R u93 Z1485 93),Z2734,Z5136,Z7760⟩,⟨(R u36 Z1820 36),(R Z3023 u60 60),(R Z6244 u75 75),(R u36 Z1820 36)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R u36 Z2244 36),Z3615,Z7011⟩,⟨(R u24 Z1154 24),(R u113 Z2507 113),(R (R Z4814 u8 8) u72 72),Z7522⟩,⟨(R u29 Z1505 29),Z2778,(R (R Z5219 u60 60) u124 124),Z7785⟩,⟨Z1937,(R u109 (R u93 Z3141 93) 109),(R Z6424 u108 108),Z1937⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u39 Z1984 39),Z3261,Z6580⟩,⟨(R (R Z906 u17 17) u20 20),(R u45 Z2334 45),Z3830,(R Z7130 u108 108)⟩,⟨Z1310,(R u113 Z2558 113),(R (R Z4850 u8 8) u72 72),(R Z7616 u108 108)⟩,⟨(R u29 Z1564 29),(R u120 Z2883 120),Z5592,Z7835⟩⟩,⟨⟨(R Z270 u8 8),(R u45 Z2090 45),Z3428,Z6660⟩,⟨(R u84 Z1019 84),(R u45 (R u39 Z2384 39) 45),(R (R Z4751 u8 8) u72 72),(R Z7285 u74 74)⟩,⟨Z1381,(R u113 Z2615 113),(R (R Z4903 u8 8) u72 72),(R Z7741 u108 108)⟩,⟨(R (R Z1654 u88 88) u92 92),Z2982,Z6080,(R (R Z1654 u88 88) u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z2189,Z3503,(R Z6994 u108 108)⟩,⟨Z1114,(R Z2456 u64 64),(R (R Z4777 u8 8) u72 72),(R (R Z7376 u64 64) u75 75)⟩,⟨(R u93 Z1489 93),(R u120 Z2763 120),Z5146,Z7770⟩,⟨(R u36 Z1826 36),Z3042,(R Z6272 u75 75),(R u36 Z1826 36)⟩⟩,⟨⟨(R Z695 u16 16),(R u45 Z2312 45),Z3680,(R (R Z7021 u64 64) u108 108)⟩,⟨(R Z1196 u88 88),(R u113 Z2515 113),(R (R Z4824 u8 8) u72 72),(R Z7532 u108 108)⟩,⟨(R u29 Z1509 29),Z2787,(R (R Z5265 u60 60) u124 124),(R Z7795 u64 64)⟩,⟨Z1954,Z3158,(R Z6496 u92 92),Z1954⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u39 Z1999 39),(R u120 Z3299 120),Z6596⟩,⟨(R u84 Z924 84),(R u45 Z2338 45),Z3861,Z7139⟩,⟨Z1327,(R u49 Z2579 49),(R (R Z4858 u8 8) u72 72),(R (R Z7698 u92 92) u108 108)⟩,⟨(R u29 Z1568 29),(R u120 (R Z2892 u88 88) 120),(R (R Z5660 u60 60) u124 124),(R u29 Z1568 29)⟩⟩,⟨⟨Z293,(R u109 Z2121 109),Z3455,(R Z6688 u64 64)⟩,⟨Z1042,(R u45 Z2395 45),(R (R Z4756 u8 8) u72 72),(R Z7318 u75 75)⟩,⟨(R Z1408 u92 92),Z2628,(R (R Z5070 u60 60) u124 124),Z7746⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z2992,(R Z6180 u74 74),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R Z483 u12 12),Z2203,Z3546,Z7001⟩,⟨(R Z1143 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z4799 u8 8) u72 72),(R Z7386 u75 75)⟩,⟨(R u93 Z1494 93),Z2770,Z5163,(R Z7775 u64 64)⟩,⟨(R u36 Z1835 36),(R Z3046 u124 124),(R Z6360 u92 92),(R u36 Z1835 36)⟩⟩,⟨⟨(R Z747 u16 16),(R u109 Z2318 109),Z3738,(R Z7055 u75 75)⟩,⟨Z1200,(R u49 Z2524 49),(R (R Z4829 u8 8) u72 72),Z7536⟩,⟨(R u93 Z1530 93),(R u120 Z2818 120),(R (R Z5300 u60 60) u124 124),(R Z7801 u108 108)⟩,⟨Z1963,Z3202,(R Z6524 u92 92),Z1963⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u39 (R u36 Z2031 36) 39),Z3323,Z6620⟩,⟨(R (R Z959 u17 17) u20 20),(R u109 Z2358 109),Z3874,(R Z7152 u108 108)⟩,⟨(R (R Z1357 u74 74) u92 92),(R u49 Z2591 49),(R (R Z4875 u8 8) u72 72),(R (R Z7716 u92 92) u108 108)⟩,⟨(R u93 Z1590 93),(R u113 Z2928 113),(R (R Z5706 u60 60) u124 124),(R u93 Z1590 93)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z2136,Z3463,Z6895⟩,⟨(R u93 Z1082 93),(R u109 Z2409 109),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R (R (R Z7346 u75 75) u92 92) u108 108)⟩,⟨Z1414,(R u49 Z2682 49),Z5100,(R (R Z7753 u64 64) u108 108)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2996 u124 124),(R (R Z6208 u74 74) u108 108),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z2239 u75 75) u108 108),Z3589,Z7007⟩,⟨(R Z1147 u88 88),(R Z2482 u108 108),(R (R Z4806 u8 8) u72 72),Z7493⟩,⟨(R u29 Z1501 29),(R u120 Z2774 120),(R (R Z5180 u60 60) u124 124),(R Z7779 u108 108)⟩,⟨(R u109 Z1906 109),(R Z3050 u124 124),Z6392,(R u109 Z1906 109)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R u109 Z2323 109),Z3762,(R Z7066 u75 75)⟩,⟨(R u93 Z1281 93),(R u113 Z2549 113),(R (R Z4836 u8 8) u72 72),Z7544⟩,⟨(R u93 Z1534 93),(R Z2839 u103 103),(R (R Z5451 u60 60) u124 124),(R Z7820 u108 108)⟩,⟨Z1971,Z3208,(R Z6544 u108 108),Z1971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1976,Z3258,(R Z6568 u64 64)⟩,⟨(R u80 (R Z827 u72 72) 80),(R u45 Z2331 45),Z3800,Z7105⟩,⟨(R u93 Z1299 93),(R u113 Z2555 113),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z7589⟩,⟨(R u29 Z1555 29),(R u120 Z2874 120),Z5527,(R Z7830 u108 108)⟩⟩,⟨⟨Z244,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3375,(R Z6648 u108 108)⟩,⟨Z980,(R u109 Z2364 109),Z3881,(R Z7249 u74 74)⟩,⟨Z1369,(R u113 Z2612 113),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z7736⟩,⟨(R u93 Z1595 93),Z2965,(R (R Z5851 u60 60) u124 124),(R u93 Z1595 93)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),(R (R Z2185 u74 74) u108 108),Z3493,(R Z6952 u108 108)⟩,⟨(R u24 Z1107 24),(R u109 Z2424 109),(R (R Z4771 u8 8) u72 72),(R Z7367 u75 75)⟩,⟨(R u93 Z1486 93),Z2754,Z5137,Z7761⟩,⟨(R u36 Z1821 36),Z3037,(R (R Z6252 u75 75) u92 92),(R u36 Z1821 36)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R u36 Z2247 36),Z3618,(R Z7016 u108 108)⟩,⟨(R u24 Z1155 24),(R u113 Z2508 113),(R (R Z4815 u8 8) u72 72),(R Z7524 u108 108)⟩,⟨(R u29 Z1506 29),Z2779,(R (R Z5244 u60 60) u124 124),(R Z7786 u64 64)⟩,⟨Z1940,(R u109 (R u93 Z3147 93) 109),Z6428,Z1940⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u39 Z1987 39),Z3263,Z6584⟩,⟨(R (R Z907 u17 17) u20 20),(R u45 Z2335 45),Z3852,Z7131⟩,⟨Z1321,Z2575,(R (R Z4852 u8 8) u72 72),(R (R Z7617 u64 64) u108 108)⟩,⟨(R u29 Z1565 29),(R u120 (R Z2888 u88 88) 120),(R (R Z5651 u60 60) u124 124),(R Z7841 u64 64)⟩⟩,⟨⟨Z281,(R u109 Z2110 109),Z3430,Z6668⟩,⟨(R u84 (R u68 Z1025 68) 84),(R u45 Z2385 45),(R (R Z4753 u8 8) u72 72),(R Z7311 u75 75)⟩,⟨Z1401,(R u113 Z2616 113),Z5061,Z7742⟩,⟨(R u36 Z1723 36),Z2989,(R Z6100 u64 64),(R u36 Z1723 36)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z2197,Z3505,Z6995⟩,⟨Z1128,(R (R Z2458 u16 16) u64 64),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R (R Z7377 u75 75) u108 108)⟩,⟨(R u93 Z1490 93),(R u120 Z2764 120),Z5147,Z7771⟩,⟨(R u36 Z1829 36),Z3043,(R Z6280 u75 75),(R u36 Z1829 36)⟩⟩,⟨⟨Z696,(R u109 Z2313 109),Z3684,Z7023⟩,⟨(R Z1197 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4825 u8 8) u72 72),Z7533⟩,⟨(R u29 Z1510 29),(R u39 Z2807 39),Z5267,(R Z7797 u108 108)⟩,⟨Z1956,(R Z3181 u64 64),(R Z6500 u92 92),Z1956⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u39 Z2001 39),(R u120 Z3304 120),(R Z6600 u64 64)⟩,⟨Z927,(R u45 Z2339 45),Z3866,Z7143⟩,⟨(R (R Z1354 u74 74) u92 92),(R u49 Z2586 49),(R (R Z4869 u8 8) u72 72),(R Z7703 u92 92)⟩,⟨(R u29 Z1569 29),(R u49 Z2895 49),(R (R Z5690 u60 60) u124 124),(R u29 Z1569 29)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u109 Z2122 109),Z3456,Z6692⟩,⟨(R u93 Z1070 93),(R u45 (R u39 Z2396 39) 45),(R (R Z4757 u8 8) u72 72),(R (R Z7325 u75 75) u108 108)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R (R Z2650 u20 20) u56 56) u60 60),Z5071,(R Z7748 u108 108)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z2993 u124 124),(R Z6184 u74 74),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩⟩,⟨⟨Z531,Z2209,Z3547,(R Z7002 u108 108)⟩,⟨(R Z1144 u88 88),(R u80 Z2471 80),(R (R Z4800 u8 8) u72 72),(R Z7390 u75 75)⟩,⟨(R u93 Z1495 93),(R u120 Z2771 120),(R (R Z5175 u60 60) u124 124),(R Z7776 u108 108)⟩,⟨Z1871,(R Z3047 u124 124),Z6368,Z1871⟩⟩,⟨⟨(R Z748 u16 16),(R u109 Z2319 109),Z3756,(R (R Z7057 u75 75) u92 92)⟩,⟨(R u24 Z1203 24),(R u49 Z2526 49),(R (R Z4831 u8 8) u72 72),Z7537⟩,⟨(R u93 Z1531 93),(R u120 Z2820 120),Z5301,(R (R Z7802 u64 64) u108 108)⟩,⟨Z1967,Z3205,(R Z6528 u92 92),Z1967⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u39 Z2032 39),Z3331,(R Z6628 u64 64)⟩,⟨(R (R Z960 u17 17) u20 20),(R u109 Z2360 109),Z3875,(R Z7154 u108 108)⟩,⟨(R (R Z1359 u74 74) u92 92),(R u113 Z2602 113),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R Z7725 u92 92)⟩,⟨(R u93 Z1591 93),(R u113 Z2933 113),Z5707,(R u93 Z1591 93)⟩⟩,⟨⟨Z300,Z2151,Z3464,(R Z6923 u75 75)⟩,⟨(R u93 Z1083 93),(R u109 Z2411 109),(R (R Z4766 u8 8) u72 72),(R (R Z7351 u75 75) u92 92)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R u113 Z2708 113),Z5127,Z7754⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2998 u124 124),(R Z6212 u74 74),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z2240 u75 75) u108 108),Z3591,(R Z7008 u64 64)⟩,⟨Z1148,(R u49 Z2495 49),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z7513 u92 92)⟩,⟨(R u29 Z1502 29),(R u120 Z2775 120),(R (R Z5190 u60 60) u124 124),(R Z7780 u108 108)⟩,⟨(R u109 Z1917 109),Z3051,(R Z6400 u64 64),(R u109 Z1917 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R u109 Z2324 109),Z3763,Z7086⟩,⟨(R u93 Z1286 93),(R u113 Z2550 113),(R (R Z4837 u8 8) u72 72),(R Z7546 u108 108)⟩,⟨(R u93 Z1535 93),(R u120 Z2867 120),Z5462,(R Z7821 u108 108)⟩,⟨Z1972,Z3209,Z6548,Z1972⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R u39 Z1980 39),Z3259,Z6572⟩,⟨(R (R Z904 u17 17) u20 20),(R u45 Z2332 45),Z3811,(R Z7126 u92 92)⟩,⟨(R Z1304 u81 81),(R u113 Z2556 113),(R (R Z4847 u8 8) u72 72),(R Z7598 u108 108)⟩,⟨(R u29 Z1556 29),(R u120 Z2877 120),(R (R Z5529 u60 60) u124 124),(R (R Z7831 u64 64) u108 108)⟩⟩,⟨⟨Z247,Z2083,Z3417,(R (R Z6652 u64 64) u108 108)⟩,⟨(R (R Z988 u67 67) u81 81),(R u109 Z2365 109),Z3882,(R Z7254 u74 74)⟩,⟨Z1370,(R u113 Z2613 113),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z7738⟩,⟨Z1606,Z2978,Z5852,Z1606⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),(R (R Z2186 u74 74) u108 108),Z3498,Z6992⟩,⟨(R u24 Z1108 24),(R Z2433 u103 103),(R (R Z4773 u8 8) u72 72),(R (R Z7370 u75 75) u108 108)⟩,⟨(R u93 Z1487 93),(R Z2757 u56 56),Z5141,(R Z7767 u64 64)⟩,⟨(R u36 Z1823 36),Z3038,(R Z6260 u75 75),(R u36 Z1823 36)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R u36 Z2253 36),Z3619,(R Z7017 u108 108)⟩,⟨Z1186,(R u113 Z2511 113),(R (R Z4817 u8 8) u72 72),Z7525⟩,⟨(R u29 Z1507 29),Z2780,(R (R Z5255 u60 60) u124 124),Z7789⟩,⟨Z1943,(R u109 (R u93 Z3150 93) 109),Z6444,Z1943⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u39 Z1993 39),(R u120 Z3292 120),Z6588⟩,⟨(R u84 Z920 84),(R u45 Z2336 45),Z3854,Z7137⟩,⟨Z1322,(R u49 Z2576 49),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z7625⟩,⟨(R u29 Z1566 29),(R u120 (R Z2889 u88 88) 120),Z5652,(R u29 Z1566 29)⟩⟩,⟨⟨Z282,(R u109 Z2115 109),Z3451,(R Z6672 u64 64)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R u45 Z2386 45),(R (R Z4754 u8 8) u72 72),(R Z7312 u75 75)⟩,⟨Z1404,(R u113 Z2617 113),Z5066,Z7743⟩,⟨Z1755,Z2990,Z6148,Z1755⟩⟩,⟨⟨Z477,Z2198,Z3506,Z6997⟩,⟨Z1140,(R (R Z2459 u16 16) u64 64),(R (R Z4782 u8 8) u72 72),(R (R Z7380 u75 75) u108 108)⟩,⟨(R u93 Z1492 93),Z2768,Z5158,Z7773⟩,⟨(R u36 Z1830 36),Z3044,(R Z6288 u75 75),(R u36 Z1830 36)⟩⟩,⟨⟨(R Z722 u74 74),(R u109 Z2314 109),Z3733,(R Z7026 u64 64)⟩,⟨(R Z1198 u88 88),Z2522,(R (R Z4826 u8 8) u72 72),Z7534⟩,⟨(R u93 Z1527 93),(R u120 Z2815 120),(R (R Z5295 u60 60) u124 124),(R Z7798 u108 108)⟩,⟨Z1957,(R Z3182 u64 64),(R (R Z6508 u92 92) u108 108),Z1957⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u39 Z2002 39),(R u120 Z3305 120),(R Z6603 u108 108)⟩,⟨(R (R Z934 u66 66) u81 81),(R u109 Z2356 109),Z3868,(R Z7145 u108 108)⟩,⟨(R Z1355 u92 92),(R u49 Z2588 49),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R (R Z7705 u92 92) u108 108)⟩,⟨(R u93 Z1581 93),(R u113 Z2921 113),Z5691,(R u93 Z1581 93)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u109 Z2128 109),Z3460,Z6891⟩,⟨(R u93 Z1076 93),(R u45 (R u39 Z2397 39) 45),(R (R Z4759 u8 8) u72 72),(R Z7330 u75 75)⟩,⟨(R (R Z1410 u75 75) u92 92),(R u120 (R u84 Z2661 84) 120),Z5072,(R Z7749 u108 108)⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z2994 u124 124),(R (R Z6192 u74 74) u92 92),(R u39 (R u36 Z1770 36) 39)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z2237 u75 75) u108 108),Z3575,Z7003⟩,⟨(R Z1145 u88 88),(R u80 Z2476 80),(R (R Z4802 u8 8) u72 72),(R Z7395 u75 75)⟩,⟨(R u93 Z1497 93),(R u120 Z2772 120),Z5176,(R Z7777 u108 108)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z3048 u124 124),(R Z6376 u108 108),(R u45 (R u39 Z1873 39) 45)⟩⟩,⟨⟨(R Z776 u75 75),(R u109 Z2320 109),Z3758,(R Z7059 u75 75)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R u49 Z2527 49),(R (R Z4833 u8 8) u72 72),(R Z7539 u108 108)⟩,⟨(R u93 Z1532 93),(R u120 Z2822 120),(R (R Z5310 u60 60) u124 124),Z7805⟩,⟨Z1968,Z3206,(R (R Z6532 u64 64) u92 92),Z1968⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u39 (R u36 Z2035 36) 39),Z3335,(R Z6632 u108 108)⟩,⟨(R u84 Z967 84),(R u109 Z2361 109),Z3877,(R Z7156 u108 108)⟩,⟨Z1360,(R u113 Z2603 113),(R (R Z4887 u8 8) u72 72),Z7733⟩,⟨(R u93 Z1592 93),(R u113 Z2934 113),(R (R Z5735 u60 60) u124 124),(R u93 Z1592 93)⟩⟩,⟨⟨(R u39 Z318 39),Z2170,Z3465,(R Z6924 u75 75)⟩,⟨(R u93 Z1088 93),(R u109 Z2412 109),(R (R Z4767 u8 8) u72 72),(R Z7354 u75 75)⟩,⟨(R u29 Z1483 29),(R u113 Z2719 113),Z5131,Z7756⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z2999,(R Z6224 u74 74),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z2241 u75 75),Z3613,(R Z7009 u108 108)⟩,⟨(R u24 Z1149 24),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4811 u8 8) u72 72),(R Z7514 u92 92)⟩,⟨(R u29 Z1503 29),(R u120 Z2776 120),(R (R Z5191 u60 60) u124 124),(R (R Z7781 u64 64) u108 108)⟩,⟨Z1924,(R u45 (R u29 Z3115 29) 45),(R Z6408 u92 92),Z1924⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R u109 Z2328 109),Z3764,(R Z7088 u108 108)⟩,⟨(R u93 Z1287 93),(R u113 Z2551 113),(R (R Z4838 u8 8) u72 72),(R Z7547 u108 108)⟩,⟨(R u93 Z1536 93),(R u120 Z2868 120),(R (R Z5478 u60 60) u124 124),(R (R Z7822 u64 64) u108 108)⟩,⟨Z1973,(R Z3234 u64 64),Z6552,Z1973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13352 ok13352)
